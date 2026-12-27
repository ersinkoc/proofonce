//! `proofonce diff [commit]`

use crate::same_command::{Notes, function_json, function_text};
use crate::{USAGE, cache_file, json};
use proofonce::changed::{Before, Changed, Name, Project, Source};
use proofonce::same::{self, Compared, Outcome, Version};
use proofonce::smt::Smt;
use proofonce::types::{Files, real, shown};
use serde_json::json as object;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// So many files and names are printed; JSON has all.
const SHOWN: usize = 8;

pub fn main(args: &[String]) -> ExitCode {
    let (mut commits, mut json, mut strict, mut cache) = (vec![], false, false, cache_file());
    for a in args {
        match a.as_str() {
            "--json" => json = true,
            "--strict" => strict = true,
            "--no-cache" => cache = None,
            _ if !a.starts_with('-') => commits.push(a.as_str()),
            _ => return usage(),
        }
    }
    let commit = match commits[..] {
        [] => "HEAD",
        [one] => one,
        _ => return usage(),
    };
    let mut smt = Smt::new(cache);
    let found = look(commit).map(|l| (l.sha, compare(l.project, &l.root, l.removed, l.unread, &mut smt)));
    if let Err(e) = smt.save() {
        eprintln!("warning: could not write the cache: {e}");
    }
    match found {
        Ok((sha, all)) => {
            let code = all.code(strict);
            match json {
                true => as_json(commit, &sha, &all, code),
                false => as_text(commit, &sha, &all),
            }
            ExitCode::from(code)
        }
        Err(why) => {
            match json {
                true => println!("{:#}", object!({ "schema": json::SCHEMA, "exit_code": 2, "error": { "message": why } })),
                false => println!("! {why}"),
            }
            ExitCode::from(2)
        }
    }
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}

fn git(dir: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let out = Command::new("git").arg("-C").arg(dir).args(args).output().map_err(|e| format!("cannot run git: {e}"))?;
    match out.status.success() {
        true => Ok(out.stdout),
        false => Err(String::from_utf8_lossy(&out.stderr).trim().to_string()),
    }
}

/// Paths with a zero after each.
fn paths(out: Vec<u8>) -> Vec<String> {
    String::from_utf8_lossy(&out).split('\0').filter(|p| !p.is_empty()).map(String::from).collect()
}

/// TypeScript that is run. Files that only declare do nothing.
fn looked_at(path: &str) -> bool {
    let name = path.rsplit('/').next().unwrap_or(path);
    let code = [".ts", ".tsx", ".mts", ".cts"].iter().any(|e| name.ends_with(e));
    code && ![".d.ts", ".d.mts", ".d.cts"].iter().any(|e| name.ends_with(e))
        && !path.split('/').any(|dir| dir == "node_modules")
}

fn is_test(path: &str) -> bool {
    let name = path.rsplit('/').next().unwrap_or(path);
    [".test.", ".spec."].iter().any(|t| name.contains(t)) || path.split('/').any(|dir| dir == "__tests__")
}

/// Line ends mean the same in the language, also inside of templates.
fn lines(text: Vec<u8>) -> Option<String> {
    String::from_utf8(text).ok().map(|t| t.replace("\r\n", "\n"))
}

struct Look {
    sha: String,
    root: PathBuf,
    project: Project,
    /// Files that are not there any more, also under no other name.
    removed: Vec<String>,
    /// Files that cannot be compared, and why.
    unread: Vec<(String, String)>,
}

fn look(commit: &str) -> Result<Look, String> {
    let here = Path::new(".");
    let text = |out: Vec<u8>| String::from_utf8_lossy(&out).trim_end_matches(['\r', '\n']).to_string();
    let root = PathBuf::from(text(git(here, &["rev-parse", "--show-toplevel"])?));
    let sha = git(here, &["rev-parse", "--verify", "--quiet", "--end-of-options", &format!("{commit}^{{commit}}")]).map(text).map_err(|_| format!("git knows no commit `{commit}`"))?;
    let mut before: HashMap<String, Option<String>> = HashMap::new();
    let (mut removed, mut unread) = (vec![], vec![]);
    let status = paths(git(&root, &["diff", "--name-status", "-z", "-M", "--no-relative", "--no-ext-diff", &sha, "--"])?);
    let mut status = status.into_iter();
    while let (Some(kind), Some(path)) = (status.next(), status.next()) {
        match kind.chars().next() {
            Some('R' | 'C') => {
                let now = status.next().ok_or("git says something unexpected")?;
                before.insert(now, Some(path));
            }
            Some('A') => _ = before.insert(path, None),
            Some('D') => removed.extend(Some(path).filter(|p| looked_at(p))),
            _ => _ = before.insert(path.clone(), Some(path)),
        }
    }
    let known = paths(git(&root, &["ls-files", "-z"])?);
    let new = paths(git(&root, &["ls-files", "-z", "--others", "--exclude-standard"])?);
    before.extend(new.iter().map(|p| (p.clone(), None)));
    let mut all: Vec<String> = known.into_iter().chain(new).filter(|p| looked_at(p)).collect();
    all.sort();
    all.dedup();
    let mut files = vec![];
    for path in all {
        let text = match std::fs::read(root.join(&path)) {
            Ok(text) => lines(text).ok_or("it is not written in UTF-8".to_string()),
            // Removed, but git still knows it.
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => Err(format!("cannot read the file: {e}")),
        };
        let text = match text {
            Ok(text) => text,
            Err(why) => {
                unread.push((path, why));
                continue;
            }
        };
        let before = match before.get(&path) {
            None => Before::Same,
            Some(None) => Before::New,
            Some(Some(old)) => match git(&root, &["show", &format!("{sha}:{old}")]).and_then(|t| lines(t).ok_or("it was not written in UTF-8".into())) {
                Ok(text) => Before::Was(root.join(old), text),
                Err(why) => {
                    unread.push((path, why));
                    continue;
                }
            },
        };
        files.push(Source { test: is_test(&path), path: root.join(path), text, before });
    }
    let gone: Vec<PathBuf> = removed.iter().map(|p| root.join(p)).collect();
    removed.retain(|p| !is_test(p));
    Ok(Look { sha, root, project: Project::new(files, &gone), removed, unread })
}

/// What came out for one file.
struct File {
    path: String,
    /// Where it was, if that was somewhere else.
    was: Option<String>,
    changed: Changed,
    error: Option<String>,
    compared: Vec<Compared>,
    /// Changed functions that could not be looked at, and why.
    not: Vec<(String, String)>,
}

struct All {
    files: Vec<File>,
    removed: Vec<String>,
    /// Functions that use something that changed, and were not compared.
    users: BTreeMap<String, Vec<String>>,
}

impl All {
    fn outcomes(&self) -> impl Iterator<Item = &Outcome> {
        self.files.iter().flat_map(|f| &f.compared).flat_map(|c| &c.functions).map(|f| &f.outcome)
    }

    fn code(&self, strict: bool) -> u8 {
        let different = self.outcomes().any(|o| matches!(o, Outcome::Different { .. }));
        let functions = || self.files.iter().flat_map(|f| &f.compared).flat_map(|c| &c.functions);
        let unclear = !self.users.is_empty()
            || !self.removed.is_empty()
            || functions().any(|f| matches!(f.outcome, Outcome::Open(_) | Outcome::Refused(_)) || f.gaps)
            || self.files.iter().any(|f| f.error.is_some() || !f.not.is_empty() || f.changed.outside || !f.changed.others.is_empty() || !f.changed.gone.is_empty());
        (different || (strict && unclear)) as u8
    }
}

/// Compares these functions of one file, with all other files as they were and as they are.
fn versions(p: &Project, i: usize, root: &Path, wanted: &HashSet<String>, smt: &mut Smt) -> Result<Compared, String> {
    if p.unsure(i) {
        return Err("an import may lead to another file than before".into());
    }
    let f = &p.files[i];
    let (path, old) = match &f.before {
        Before::Was(path, text) => (path, text),
        _ => (&f.path, &f.text),
    };
    let texts = |old: bool| {
        p.files.iter().filter_map(move |f| match &f.before {
            Before::Was(_, text) => Some((real(&f.path), if old { text.clone() } else { f.text.clone() })),
            _ => None,
        })
    };
    let before = Version { path, text: old, files: Files::around(path).replacing(texts(true)) };
    let now = Version { path: &f.path, text: &f.text, files: Files::around(&f.path).replacing(texts(false)) };
    same::some(before, now, &|name| wanted.contains(name), smt).map_err(|(newer, diags)| {
        let why = diags.first().map_or("it cannot be read", |d| d.msg.as_str());
        format!("{}: {why}", if newer { "now" } else { "before" })
    })
    .map(|mut c| {
        // Reasons name files; the way to the project is known.
        let long = shown(root) + "/";
        for f in &mut c.functions {
            if let Outcome::Refused(why) = &mut f.outcome {
                *why = why.replace(&long, "");
            }
        }
        c
    })
}

fn compare(p: Project, root: &Path, removed: Vec<String>, unread: Vec<(String, String)>, smt: &mut Smt) -> All {
    let name = |path: &Path| shown(path.strip_prefix(root).unwrap_or(path));
    let mut files: BTreeMap<usize, File> = BTreeMap::new();
    let unread: Vec<_> = unread.into_iter().map(|(path, why)| File { path, was: None, changed: Changed::default(), error: Some(why), compared: vec![], not: vec![] }).collect();
    // What may do something else now, and what certainly does not.
    let (mut roots, mut settled): (Vec<Name>, HashSet<Name>) = (vec![], HashSet::new());
    let empty = |i: usize| File { path: name(&p.files[i].path), was: None, changed: Changed::default(), error: None, compared: vec![], not: vec![] };
    let mut take = |i: usize, wanted: &HashSet<String>, file: &mut File, settled: &mut HashSet<Name>, all: bool| {
        let c = match versions(&p, i, root, wanted, smt) {
            Ok(c) => c,
            Err(why) => return wanted.iter().map(|n| (n.clone(), why.clone())).collect(),
        };
        let mut not: Vec<_> = wanted.iter().filter(|n| !c.functions.iter().any(|f| f.name == **n)).map(|n| (n.clone(), "it is not a function that can be verified".to_string())).collect();
        let mut c = c;
        c.functions.retain(|f| {
            let same = matches!(f.outcome, Outcome::Same | Outcome::Unchanged);
            // Nothing is known about inputs that were left out, such as a division by zero.
            if same && !f.gaps {
                settled.insert((i, f.name.clone()));
            }
            if let (Outcome::Refused(why), false) = (&f.outcome, all) {
                not.push((f.name.clone(), why.clone()));
            }
            all || !(same || matches!(f.outcome, Outcome::Refused(_)))
        });
        if !c.functions.is_empty() {
            file.compared.push(c);
        }
        not
    };
    for i in 0..p.files.len() {
        if p.swapped.contains(&i) {
            roots.extend(p.names(i));
        }
        let Before::Was(old, _) = &p.files[i].before else { continue };
        if p.files[i].test {
            // Nobody asks about it, but something else may use it.
            let changed = p.changed(i).unwrap_or_default();
            roots.extend(changed.names().map(|n| (i, n)));
            continue;
        }
        let mut file = empty(i);
        file.was = (*old != p.files[i].path).then(|| name(old));
        match p.changed(i) {
            Err(newer) => file.error = Some(format!("{} it has a syntax error", if newer { "now" } else { "before," })),
            Ok(changed) => {
                let wanted: HashSet<String> = changed.functions.iter().cloned().collect();
                if !wanted.is_empty() {
                    file.not = take(i, &wanted, &mut file, &mut settled, true);
                    file.not.sort_by_key(|n| changed.functions.iter().position(|f| *f == n.0));
                }
                roots.extend(changed.names().map(|n| (i, n)).filter(|n| !settled.contains(n)));
                file.changed = changed;
            }
        }
        files.insert(i, file);
    }
    // Functions that did not change themselves, but use something that did.
    let direct: HashSet<Name> = roots.iter().cloned().collect();
    let stop = settled.clone();
    let mut by_file: BTreeMap<usize, HashSet<String>> = BTreeMap::new();
    for (i, name) in p.users(&roots, &stop) {
        if !p.files[i].test && !direct.contains(&(i, name.clone())) {
            by_file.entry(i).or_default().insert(name);
        }
    }
    let mut refused: HashSet<Name> = HashSet::new();
    for (i, wanted) in &by_file {
        let file = files.entry(*i).or_insert_with(|| empty(*i));
        let mut here = std::mem::replace(file, empty(*i));
        refused.extend(take(*i, wanted, &mut here, &mut settled, false).into_iter().map(|n| (*i, n.0)));
        *file = here;
    }
    // Whatever only uses functions that turned out to be the same is not concerned.
    let mut users: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for n in p.users(&roots, &settled).into_iter().filter(|n| refused.contains(n)) {
        users.entry(name(&p.files[n.0].path)).or_default().push(n.1);
    }
    let shown = |f: &File| f.error.is_some() || !f.compared.is_empty() || !f.not.is_empty() || f.changed != Changed::default();
    All { files: files.into_values().filter(shown).chain(unread).collect(), removed, users }
}

fn some(names: &[String]) -> String {
    match names.len() > SHOWN {
        true => format!("{} and {} more", names[..SHOWN].join(", "), names.len() - SHOWN),
        false => names.join(", "),
    }
}

fn as_text(commit: &str, sha: &str, all: &All) {
    let since = if sha.starts_with(commit) { sha[..10].to_string() } else { format!("{commit} ({})", &sha[..10]) };
    if all.files.is_empty() && all.users.is_empty() && all.removed.is_empty() {
        println!("no TypeScript function changed since {since}");
        return;
    }
    println!("since {since}");
    let mut notes = Notes::default();
    for f in &all.files {
        match &f.was {
            Some(was) => println!("\n{} (was {was})", f.path),
            None => println!("\n{}", f.path),
        }
        if let Some(why) = &f.error {
            println!("  ! {why}");
        }
        for c in &f.compared {
            for x in &c.functions {
                function_text(c, x);
                notes.see(x);
            }
        }
        // One reason for the whole file is said once.
        let mut reasons: Vec<(&str, Vec<String>)> = vec![];
        for (name, why) in &f.not {
            match reasons.iter_mut().find(|r| r.0 == why) {
                Some(r) => r.1.push(name.clone()),
                None => reasons.push((why, vec![name.clone()])),
            }
        }
        for (why, names) in reasons {
            println!("  - {}: not compared; {why}", some(&names));
        }
        for (names, what) in [(&f.changed.others, "changed as well"), (&f.changed.gone, "removed"), (&f.changed.added, "new")] {
            if !names.is_empty() {
                println!("  - {what}: {}", some(names));
            }
        }
        if f.changed.outside {
            println!("  - code outside of functions changed");
        }
    }
    if !all.removed.is_empty() {
        println!("\nremoved files: {}", some(&all.removed));
    }
    if !all.users.is_empty() {
        println!("\nthese use something that changed, and were not compared:");
        for (path, names) in all.users.iter().take(SHOWN) {
            println!("  {path}: {}", some(names));
        }
        if all.users.len() > SHOWN {
            println!("  and more in {} other files", all.users.len() - SHOWN);
        }
    }
    let count = |f: fn(&Outcome) -> bool| all.outcomes().filter(|o| f(o)).count();
    let not = count(|o| matches!(o, Outcome::Refused(_))) + all.files.iter().map(|f| f.not.len()).sum::<usize>();
    let counts = [
        (count(|o| matches!(o, Outcome::Different { .. })), "not the same"),
        (count(|o| matches!(o, Outcome::Same | Outcome::Unchanged)), "the same"),
        (count(|o| matches!(o, Outcome::Open(_))), "not certain"),
        (not, "not compared"),
    ];
    let counts: Vec<_> = counts.iter().filter(|c| c.0 > 0).map(|c| format!("{} {}", c.0, c.1)).collect();
    if !counts.is_empty() {
        println!("\nfunctions: {}", counts.join(", "));
    }
    notes.print();
}

fn as_json(commit: &str, sha: &str, all: &All, code: u8) {
    let files: Vec<_> = all.files.iter().map(|f| {
        let mut functions: Vec<_> = f.compared.iter().flat_map(|c| c.functions.iter().map(|x| function_json(c, x))).collect();
        functions.extend(f.not.iter().map(|(name, why)| object!({ "name": name, "status": "not_compared", "reason": why })));
        let mut out = object!({
            "path": f.path,
            "functions": functions,
            "changed_as_well": f.changed.others,
            "removed": f.changed.gone,
            "new": f.changed.added,
            "code_outside_of_functions_changed": f.changed.outside,
        });
        if let Some(was) = &f.was {
            out["was"] = was.as_str().into();
        }
        if let Some(why) = &f.error {
            out["error"] = why.as_str().into();
        }
        out
    }).collect();
    let users: Vec<_> = all.users.iter().map(|(path, names)| object!({ "path": path, "functions": names })).collect();
    let all = object!({
        "schema": json::SCHEMA,
        "version": env!("CARGO_PKG_VERSION"),
        "exit_code": code,
        "since": { "commit": commit, "id": sha },
        "files": files,
        "removed_files": all.removed,
        "not_compared_but_use_what_changed": users,
    });
    println!("{all:#}");
}
