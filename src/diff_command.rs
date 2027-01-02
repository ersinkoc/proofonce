//! `proofonce diff [commit]`

use crate::same_command::{Notes, function_json, function_text};
use crate::{USAGE, cache_file, json};
use proofonce::changed::{Before, Changed, Name, Project, Source};
use proofonce::same::{self, Compared, Outcome, Version};
use proofonce::smt::Smt;
use proofonce::trial::{self, Example, Trial, harmless};
use proofonce::types::{Files, real, shown};
use serde_json::json as object;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// More functions are not run.
const TRIED: usize = 1000;
/// So many files and names are printed; JSON has all.
const SHOWN: usize = 8;

pub fn main(args: &[String]) -> ExitCode {
    let (mut commits, mut json, mut strict, mut run, mut cache) = (vec![], false, false, true, cache_file());
    for a in args {
        match a.as_str() {
            "--json" => json = true,
            "--strict" => strict = true,
            "--no-cache" => cache = None,
            "--no-run" => run = false,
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
    let found = look(commit).map(|l| (l.sha.clone(), compare(l, run, &mut smt)));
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
    /// Names that come from a file in another language that changed.
    foreign: Vec<Name>,
}

fn look(commit: &str) -> Result<Look, String> {
    let here = Path::new(".");
    let text = |out: Vec<u8>| String::from_utf8_lossy(&out).trim_end_matches(['\r', '\n']).to_string();
    let root = PathBuf::from(text(git(here, &["rev-parse", "--show-toplevel"])?));
    let sha = git(here, &["rev-parse", "--verify", "--quiet", "--end-of-options", &format!("{commit}^{{commit}}")]).map(text).map_err(|_| format!("git knows no commit `{commit}`"))?;
    let mut before: HashMap<String, Option<String>> = HashMap::new();
    let (mut removed, mut unread) = (vec![], vec![]);
    let status = paths(git(&root, &["diff", "--name-status", "-z", "-M", "--no-relative", "--no-ext-diff", &sha, "--"])?);
    let mut foreign: Vec<PathBuf> = vec![];
    let mut see = |path: &str| {
        if [".js", ".jsx", ".mjs", ".cjs", ".json"].iter().any(|e| path.ends_with(e)) {
            foreign.push(root.join(path));
        }
    };
    let mut status = status.into_iter();
    while let (Some(kind), Some(path)) = (status.next(), status.next()) {
        see(&path);
        match kind.chars().next() {
            Some('R' | 'C') => {
                let now = status.next().ok_or("git says something unexpected")?;
                see(&now);
                before.insert(now, Some(path));
            }
            Some('A') => _ = before.insert(path, None),
            Some('D') => removed.extend(Some(path).filter(|p| looked_at(p))),
            _ => _ = before.insert(path.clone(), Some(path)),
        }
    }
    let known = paths(git(&root, &["ls-files", "-z"])?);
    let new = paths(git(&root, &["ls-files", "-z", "--others", "--exclude-standard"])?);
    // Git may have been told to forget a file that is still there.
    before.extend(new.iter().map(|p| (p.clone(), removed.contains(p).then(|| p.clone()))));
    removed.retain(|p| !new.contains(p));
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
    let project = Project::new(files, &gone);
    let foreign = project.taken_from(&foreign);
    Ok(Look { sha, root, project, removed, unread, foreign })
}

/// What came out for one file.
struct File {
    path: String,
    /// Where it was, if that was somewhere else.
    was: Option<String>,
    changed: Changed,
    error: Option<String>,
    compared: Vec<Compared>,
    /// Functions that cannot be compared for all inputs, and why.
    not: Vec<(String, String)>,
    /// What came out when functions were run.
    trials: HashMap<String, Trial>,
}

/// What is known about one function.
enum Found<'f> {
    Same(&'f Compared, &'f same::Function),
    /// By a proof or by the interpreter.
    Different(&'f Compared, &'f same::Function),
    /// By running it, how often, and in how many runs.
    Seen(&'f Trial),
    Uncertain(&'f Compared, &'f same::Function),
    /// No difference when it was run.
    Alike(&'f Trial),
    /// The class does something else now, but it is not known which part of it makes that.
    Unclaimed(&'f str, &'f Example),
    Nothing(&'f str),
}

impl File {
    /// All functions in the order of the file, and what was found out about them.
    fn found(&self) -> Vec<(&str, Found<'_>)> {
        let compared = self.compared.iter().flat_map(|c| c.functions.iter().map(move |f| {
            let found = match (&f.outcome, self.trials.get(&f.name)) {
                (Outcome::Different { .. }, _) => Found::Different(c, f),
                (_, Some(t @ Trial::Different { .. })) => Found::Seen(t),
                (Outcome::Same | Outcome::Unchanged, _) => Found::Same(c, f),
                _ => Found::Uncertain(c, f),
            };
            (f.name.as_str(), found)
        }));
        let not = self.not.iter().map(|(name, why)| {
            let found = match self.trials.get(name) {
                Some(t @ Trial::Different { .. }) => Found::Seen(t),
                Some(t @ Trial::Alike { .. }) => Found::Alike(t),
                Some(Trial::Unclaimed { why, example }) => Found::Unclaimed(why, example),
                Some(Trial::Not(why)) => Found::Nothing(why),
                None => Found::Nothing(why),
            };
            (name.as_str(), found)
        });
        let mut all: Vec<_> = compared.chain(not).collect();
        all.sort_by_key(|f| self.changed.functions.iter().position(|n| n == f.0).unwrap_or(usize::MAX));
        all
    }
}

struct All {
    files: Vec<File>,
    removed: Vec<String>,
    /// Functions that use something that changed, and were not compared.
    users: BTreeMap<String, Vec<String>>,
}

impl All {
    fn code(&self, strict: bool) -> u8 {
        let found: Vec<_> = self.files.iter().flat_map(|f| f.found()).collect();
        let different = found.iter().any(|f| matches!(f.1, Found::Different(..) | Found::Seen(_) | Found::Unclaimed(..)) || matches!(f.1, Found::Nothing(why) if trial::is_seen(why)));
        let unclear = !self.users.is_empty()
            || !self.removed.is_empty()
            || found.iter().any(|f| match &f.1 {
                Found::Same(_, f) => f.gaps,
                _ => true,
            })
            || self.files.iter().any(|f| f.error.is_some() || f.changed.outside || !f.changed.others.is_empty() || !f.changed.gone.is_empty());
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

fn compare(l: Look, run: bool, smt: &mut Smt) -> All {
    let Look { root, project: p, removed, unread, foreign, .. } = l;
    let root = root.as_path();
    let name = |path: &Path| shown(path.strip_prefix(root).unwrap_or(path));
    let empty = |path: String| File { path, was: None, changed: Changed::default(), error: None, compared: vec![], not: vec![], trials: HashMap::new() };
    let mut files: BTreeMap<usize, File> = BTreeMap::new();
    let unread: Vec<_> = unread.into_iter().map(|(path, why)| File { error: Some(why), ..empty(path) }).collect();
    // What may do something else now.
    let mut roots: Vec<Name> = foreign;
    let mut wanted: BTreeMap<usize, Vec<String>> = BTreeMap::new();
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
        let mut file = empty(name(&p.files[i].path));
        file.was = (*old != p.files[i].path).then(|| name(old));
        match p.changed(i) {
            Err(newer) => file.error = Some(format!("{} it has a syntax error", if newer { "now" } else { "before," })),
            Ok(changed) => {
                wanted.insert(i, changed.functions.clone());
                roots.extend(changed.names().map(|n| (i, n)));
                file.changed = changed;
            }
        }
        files.insert(i, file);
    }
    look_at(&p, root, &wanted, &mut files, run, smt);
    // What certainly does the same.
    let settled = |files: &BTreeMap<usize, File>| -> HashSet<Name> {
        // Nothing is known about inputs that were left out, such as a division by zero.
        let same = |f: &(&str, Found)| matches!(&f.1, Found::Same(_, f) if !f.gaps);
        files.iter().flat_map(|(i, f)| f.found().into_iter().filter(same).map(|f| (*i, f.0.to_string()))).collect()
    };
    let known = settled(&files);
    roots.retain(|n| !known.contains(n));
    // Functions that did not change themselves, but use something that did.
    let direct: HashSet<Name> = roots.iter().cloned().collect();
    let mut wanted: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for n in p.users(&roots, &known).into_iter().filter(|n| !p.files[n.0].test && !direct.contains(n)) {
        wanted.entry(n.0).or_default().push(n.1);
    }
    let mut found: BTreeMap<usize, File> = wanted.keys().map(|i| (*i, empty(name(&p.files[*i].path)))).collect();
    look_at(&p, root, &wanted, &mut found, run, smt);
    let touched: HashSet<Name> = p.all_users(&roots, &known).into_iter().chain(direct.iter().cloned()).collect();
    without_changed_parts(&p, &touched, &direct, &mut files, &mut found);
    // Whatever only uses functions that turned out to be the same is not concerned.
    let known = known.into_iter().chain(settled(&found)).collect();
    let concerned = p.users(&roots, &known);
    let mut users: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (i, mut more) in found {
        let mut keep: Vec<String> = vec![];
        for (name, f) in more.found() {
            match f {
                Found::Nothing(_) | Found::Unclaimed(..) if concerned.contains(&(i, name.to_string())) => users.entry(more.path.clone()).or_default().push(name.into()),
                Found::Same(_, f) if f.gaps => keep.push(name.into()),
                Found::Same(..) | Found::Nothing(_) | Found::Unclaimed(..) => {}
                _ => keep.push(name.into()),
            }
        }
        if keep.is_empty() {
            continue;
        }
        let file = files.entry(i).or_insert_with(|| empty(more.path.clone()));
        for mut c in more.compared {
            c.functions.retain(|f| keep.contains(&f.name));
            file.compared.push(c);
        }
        file.not.extend(more.not.into_iter().filter(|n| keep.contains(&n.0)));
        file.trials.extend(more.trials.drain());
    }
    let shown = |f: &File| f.error.is_some() || !f.compared.is_empty() || !f.not.is_empty() || f.changed != Changed::default();
    All { files: files.into_values().filter(shown).chain(unread).collect(), removed, users }
}

/// Components in the result of a function were not run, and neither were the methods of an
/// object. If one of them may do something else now, so may the function.
fn without_changed_parts(p: &Project, touched: &HashSet<Name>, roots: &HashSet<Name>, files: &mut BTreeMap<usize, File>, found: &mut BTreeMap<usize, File>) {
    loop {
        let (mut fine, mut other, mut open) = (HashSet::new(), HashSet::new(), vec![]);
        for (i, f) in files.iter().chain(found.iter()) {
            for (name, f) in f.found() {
                match f {
                    Found::Same(_, f) if !f.gaps => _ = fine.insert((*i, name.to_string())),
                    Found::Alike(Trial::Alike { draws, .. }) => {
                        fine.insert((*i, name.to_string()));
                        open.push(((*i, name.to_string()), draws.clone()));
                    }
                    Found::Different(..) | Found::Seen(_) => _ = other.insert((*i, name.to_string())),
                    _ => {}
                }
            }
        }
        let kept = p.kept(touched, roots, &fine, &other);
        let odd: Vec<_> = open.into_iter().filter_map(|(n, draws)| Some((n, draws.into_iter().find(|(d, part)| touched.contains(d) && (*part || !fine.contains(d) && !kept.contains(d)))?.0))).collect();
        if odd.is_empty() {
            return;
        }
        for ((i, name), part) in odd {
            let part = if part.1 == "default" { "the default export of another file".into() } else { format!("`{}`", part.1) };
            let why = format!("it uses {part}, which may do something else now");
            for f in [files.get_mut(&i), found.get_mut(&i)].into_iter().flatten() {
                if let Some(t @ Trial::Alike { .. }) = f.trials.get_mut(&name) {
                    *t = Trial::Not(why.clone());
                }
            }
        }
    }
}

/// Proves what can be proved about these functions, and runs the others.
fn look_at(p: &Project, root: &Path, wanted: &BTreeMap<usize, Vec<String>>, files: &mut BTreeMap<usize, File>, run: bool, smt: &mut Smt) {
    for (i, names) in wanted.iter().filter(|w| !w.1.is_empty()) {
        let file = files.get_mut(i).expect("it is there");
        // Nothing is proved about parts of classes, as in `Cart.add`.
        let (parts, names): (Vec<&String>, Vec<&String>) = names.iter().partition(|n| n.contains('.'));
        file.not.extend(parts.into_iter().map(|n| (n.clone(), "it is part of a class, which is only compared in trial runs".into())));
        if names.is_empty() {
            continue;
        }
        match versions(p, *i, root, &names.iter().map(|n| n.to_string()).collect(), smt) {
            Ok(mut c) => {
                for n in &names {
                    match c.functions.iter().find(|f| f.name == **n).map(|f| &f.outcome) {
                        Some(Outcome::Refused(why)) => file.not.push((n.to_string(), why.clone())),
                        Some(_) => {}
                        None => file.not.push((n.to_string(), "it is not a function that can be verified".into())),
                    }
                }
                c.functions.retain(|f| !matches!(f.outcome, Outcome::Refused(_)));
                file.compared.push(c);
            }
            Err(why) => file.not.extend(names.iter().map(|n| (n.to_string(), why.clone()))),
        }
    }
    if !run {
        return;
    }
    // Also those that are only the same for whole numbers, or for most inputs.
    let open = |f: &same::Function| match f.outcome {
        Outcome::Same | Outcome::Unchanged => f.whole || f.gaps,
        Outcome::Open(_) => true,
        _ => false,
    };
    let mut all: Vec<Name> = vec![];
    for i in wanted.keys() {
        let f = &files[i];
        all.extend(f.not.iter().map(|n| n.0.clone()).chain(f.compared.iter().flat_map(|c| &c.functions).filter(|f| open(f)).map(|f| f.name.clone())).map(|n| (*i, n)));
    }
    let rest = all.split_off(all.len().min(TRIED));
    for ((i, name), trial) in all.iter().zip(trial::run(p, &all)) {
        files.get_mut(i).expect("it is there").trials.insert(name.clone(), trial);
    }
    for (i, name) in rest {
        files.get_mut(&i).expect("it is there").trials.insert(name, Trial::Not("too many others are looked at".into()));
    }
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
            Some(was) => println!("\n{} (was {})", harmless(&f.path), harmless(was)),
            None => println!("\n{}", harmless(&f.path)),
        }
        if let Some(why) = &f.error {
            println!("  ! {why}");
        }
        // One reason for several functions is said once.
        let mut reasons: Vec<(&str, Vec<String>)> = vec![];
        unclaimed_text(f);
        for (name, found) in f.found() {
            match found {
                Found::Same(c, x) | Found::Different(c, x) | Found::Uncertain(c, x) => {
                    function_text(c, x);
                    notes.see(x);
                }
                Found::Seen(t) | Found::Alike(t) => trial_text(name, t),
                Found::Nothing(why) | Found::Unclaimed(why, _) => match reasons.iter_mut().find(|r| r.0 == why) {
                    Some(r) => r.1.push(name.into()),
                    None => reasons.push((why, vec![name.into()])),
                },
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
            println!("  - code that is run when the file is loaded changed");
        }
    }
    if !all.removed.is_empty() {
        println!("\nremoved files: {}", harmless(&some(&all.removed)));
    }
    if !all.users.is_empty() {
        println!("\nthese use something that changed, and were not compared:");
        for (path, names) in all.users.iter().take(SHOWN) {
            println!("  {}: {}", harmless(path), some(names));
        }
        if all.users.len() > SHOWN {
            println!("  and more in {} other files", all.users.len() - SHOWN);
        }
    }
    let found: Vec<_> = all.files.iter().flat_map(|f| f.found()).collect();
    let count = |f: fn(&Found) -> bool| found.iter().filter(|x| f(&x.1)).count();
    let counts = [
        (count(|f| matches!(f, Found::Different(..) | Found::Seen(_))), "not the same"),
        (count(|f| matches!(f, Found::Same(..))), "proved to be the same"),
        (count(|f| matches!(f, Found::Alike(_) | Found::Uncertain(..))), "without a difference, but not proved"),
        (count(|f| matches!(f, Found::Nothing(_) | Found::Unclaimed(..))), "not compared"),
    ];
    let counts: Vec<_> = counts.iter().filter(|c| c.0 > 0).map(|c| format!("{} {}", c.0, c.1)).collect();
    if !counts.is_empty() {
        println!("\nfunctions: {}", counts.join(", "));
    }
    notes.print("fractions were only tried");
}

/// What a class does now, if that is different and none of its parts is said to make it.
fn unclaimed_text(f: &File) {
    let class = |name: &str| name.split_once('.').map_or(name, |n| n.0).to_string();
    let found = f.found();
    let said: HashSet<String> = found.iter().filter(|x| matches!(x.1, Found::Seen(_))).map(|x| class(x.0)).collect();
    let mut all: Vec<(String, Vec<String>, &Example)> = vec![];
    for (name, x) in &found {
        let (Found::Unclaimed(_, example), name_of) = (x, class(name)) else { continue };
        let size = |e: &Example| e.input.len() + e.before.len() + e.now.len();
        match all.iter_mut().find(|a| a.0 == name_of) {
            Some(a) => {
                a.1.push(name.to_string());
                if size(example) < size(a.2) {
                    a.2 = example;
                }
            }
            None => all.push((name_of, vec![name.to_string()], example)),
        }
    }
    for (class, names, Example { input, before, now }) in all.iter().filter(|a| !said.contains(&a.0)) {
        println!("  ✗ {class}: not the same");
        let (before, now) = differing(before, now);
        println!("      {}  ->  before: {before}, now: {now}", short(input));
        println!("      which of its changes makes that is not known; it was seen with {}", some(names));
    }
}

/// Names from outside that a function calls and that were only written down.
fn not_called(all: &[String]) -> String {
    match all {
        [] => String::new(),
        all => format!("; {} only written down, not called", all.iter().map(|n| format!("`{}`", proofonce::trial::harmless(n))).collect::<Vec<_>>().join(", ")),
    }
}

fn trial_text(name: &str, t: &Trial) {
    match t {
        Trial::Different { input, before, now, differ, runs, outside } => {
            println!("  ✗ {name}: not the same");
            let input = if input.is_empty() { "every call" } else { input };
            let (before, now) = differing(before, now);
            println!("      {}  ->  before: {before}, now: {now}", short(input));
            println!("      seen in {differ} of {runs} trial runs{}", not_called(outside));
        }
        Trial::Alike { runs, threw, constant, outside, from, left, .. } => {
            let more = match (threw * 2 > *runs, constant) {
                (true, _) => format!("; it threw in {threw} of them"),
                (_, true) => "; it did the same in all of them".into(),
                _ => String::new(),
            };
            println!("  ~ {name}: no difference in {runs} trial runs, which is no proof{more}{}", not_called(outside));
            let all = |names: &[String]| names.iter().map(|n| format!("`{}`", proofonce::trial::harmless(n))).collect::<Vec<_>>().join(", ");
            if !from.is_empty() {
                println!("      the class does something else now, but that is explained by {}", all(from));
            }
            if !left.is_empty() {
                println!("      calls of {} were left out: they cannot be run here", all(left));
            }
        }
        Trial::Unclaimed { .. } | Trial::Not(_) => {}
    }
}

/// Of long results the part where they are not the same.
fn differing(before: &str, now: &str) -> (String, String) {
    let (a, b): (Vec<char>, Vec<char>) = (before.chars().collect(), now.chars().collect());
    let same = a.iter().zip(&b).take_while(|(a, b)| a == b).count();
    let part = |all: &[char]| {
        if all.len() <= 120 {
            return all.iter().collect();
        }
        let from = same.saturating_sub(40).min(all.len());
        let to = all.len().min(from + 120);
        format!("{}{}{}", if from > 0 { "..." } else { "" }, all[from..to].iter().collect::<String>(), if to < all.len() { "..." } else { "" })
    };
    (part(&a), part(&b))
}

/// Without the middle of something long.
fn short(text: &str) -> String {
    let all: Vec<char> = text.chars().collect();
    match all.len() > 200 {
        true => format!("{} ... {}", all[..120].iter().collect::<String>(), all[all.len() - 60..].iter().collect::<String>()),
        false => text.into(),
    }
}

fn as_json(commit: &str, sha: &str, all: &All, code: u8) {
    let files: Vec<_> = all.files.iter().map(|f| {
        let functions: Vec<_> = f.found().into_iter().map(|(name, found)| match found {
            Found::Same(c, x) | Found::Different(c, x) | Found::Uncertain(c, x) => function_json(c, x),
            Found::Seen(Trial::Different { input, before, now, differ, runs, outside }) => object!({
                "name": name, "status": "different", "seen_in_trial_runs": differ, "trial_runs": runs,
                "arguments": { "code": input }, "before": { "code": before }, "now": { "code": now }, "not_called": outside,
            }),
            Found::Alike(Trial::Alike { runs, threw, constant, outside, from, left, .. }) => object!({
                "name": name, "status": "no_difference_seen", "trial_runs": runs, "threw_in": threw, "always_the_same": constant, "not_called": outside, "explained_by": from, "not_run": left,
            }),
            Found::Seen(_) | Found::Alike(_) => unreachable!("it was run"),
            Found::Unclaimed(why, Example { input, before, now }) => object!({
                "name": name, "status": "not_compared", "reason": why,
                "seen": { "arguments": { "code": input }, "before": { "code": before }, "now": { "code": now } },
            }),
            Found::Nothing(why) => object!({ "name": name, "status": "not_compared", "reason": why }),
        }).collect();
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
