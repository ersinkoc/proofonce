/// Like the standard macro, but does not crash when nobody reads the rest of the
/// output, as in `proofonce file.ts | head`.
macro_rules! println {
    ($($text:tt)*) => {{
        use std::io::Write;
        let _ = writeln!(std::io::stdout(), $($text)*);
    }};
}

mod agents;
mod diff_command;
mod explain;
mod json;
mod same_command;
mod split_command;
mod text;

use proofonce::ast::*;
use proofonce::front::{self, Diag};
use proofonce::add;
use proofonce::repair::{Edit, Repairs, repair};
use proofonce::smt::Smt;
use proofonce::suggest::{self, suggest};
use proofonce::types::{Files, real};
use proofonce::verify::{Report, Verdict, verify};
use serde_json::{Value, json};
use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "\
usage: proofonce [options] <file.ts>...
       proofonce add <file.ts>...   write contracts for functions that have none
       proofonce diff [commit]      which functions do something else than in this commit (default: HEAD)
       proofonce same <old.ts> <new.ts>
                                    whether the functions in both files still do the same
       proofonce split <file.ts>... show rules in large functions that could be proved on their own
       proofonce init [directory]   write the runtime file proofonce.ts
       proofonce agents [directory] write instructions for AI coding tools

  --strict     for CI: weak contracts and unconfirmed drafts are errors too;
               with diff: also what is not certain or was not compared
  --fix        write proved fixes and missing invariants to the file; contracts stay as they are
  --no-repair  do not look for fixes or invariants
  --no-cache   ignore earlier proofs
  --no-run     with diff: only prove, run no code
  --int        with add: the numbers in these files are whole, so turn `number` into `int`;
               no other file is changed
  --json       print one JSON document instead of text

environment:
  PROOFONCE_CACHE_DIR  where proofs are remembered (default: the user cache directory)

exit code of `diff`: 0 no difference was found, 1 a function does something else,
           2 git could not be asked
exit code of `same`: 0 no function that was compared changed, 1 one did or it is not
           certain, 2 nothing could be compared
exit code: 0 everything with a contract is proved, 1 something is not
           or is too weak for --strict, 2 a file could not be verified or no file had a contract";

struct Options {
    fix: bool,
    repair: bool,
    json: bool,
    int: bool,
    strict: bool,
}

/// What happened to the proved edits for a function.
#[derive(Clone, Copy)]
enum Applied {
    No,
    Yes,
    Ambiguous,
}

/// Everything found out about one function, and the source it refers to.
struct Checked<'a> {
    src: &'a str,
    prog: &'a Program,
    index: usize,
    report: &'a Report,
    /// `None` if nothing was looked for.
    fixes: Option<&'a Repairs>,
    invariants: Option<&'a [Edit]>,
    applied: Applied,
    /// Weak contracts are errors.
    strict: bool,
}

/// Outside the project on purpose: a cache that travels with the source would let
/// a change bring its own fake proofs.
fn cache_file() -> Option<PathBuf> {
    let dir = |name: &str| env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    let root = dir("PROOFONCE_CACHE_DIR")
        .or_else(|| dir("LOCALAPPDATA").map(|d| d.join("proofonce")))
        .or_else(|| dir("XDG_CACHE_HOME").map(|d| d.join("proofonce")))
        .or_else(|| dir("HOME").map(|d| d.join(".cache/proofonce")))?;
    Some(root.join("proofs"))
}

/// Never overwrites a file, so local changes cannot get lost.
fn init(dir: &str) -> ExitCode {
    use std::io::Write;
    let path = Path::new(dir).join("proofonce.ts");
    let file = std::fs::File::create_new(&path);
    match file.and_then(|mut f| f.write_all(front::RUNTIME.as_bytes())) {
        Ok(()) => {
            println!("wrote {}", path.display());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{}: {e}", path.display());
            ExitCode::from(2)
        }
    }
}

/// Long sums are trees as deep as they are long.
fn main() -> ExitCode {
    match std::thread::Builder::new().stack_size(512 << 20).spawn(command) {
        Ok(work) => work.join().unwrap_or(ExitCode::from(101)),
        // Where there is no room for that, most files still do.
        Err(_) => command(),
    }
}

fn command() -> ExitCode {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let adding = args.first().is_some_and(|a| a == "add");
    if adding {
        args.remove(0);
    }
    match &args[..] {
        _ if adding => {}
        [cmd] if cmd == "init" => return init("."),
        [cmd, dir] if cmd == "init" && !dir.starts_with('-') => return init(dir),
        [cmd] if cmd == "agents" => return agents::install("."),
        [cmd, dir] if cmd == "agents" && !dir.starts_with('-') => return agents::install(dir),
        [cmd, rest @ ..] if cmd == "diff" => return diff_command::main(rest),
        [cmd, rest @ ..] if cmd == "same" => return same_command::main(rest),
        [cmd, rest @ ..] if cmd == "split" => return split_command::main(rest),
        _ => {}
    }
    let mut files = vec![];
    let mut opt = Options { fix: false, repair: true, json: false, int: false, strict: false };
    let mut cache = cache_file();
    for a in args {
        match a.as_str() {
            "--fix" => opt.fix = true,
            "--no-repair" => opt.repair = false,
            "--no-cache" => cache = None,
            "--json" => opt.json = true,
            // What `add` writes always waits for someone to confirm it.
            "--strict" if !adding => opt.strict = true,
            "--int" if adding => opt.int = true,
            _ if a.starts_with('-') => {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
            _ => files.push(a),
        }
    }
    if files.is_empty() || (opt.fix && !opt.repair) {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    let mut smt = Smt::new(cache);
    let mut results = vec![];
    let (mut worst, mut checked) = (0, false);
    for f in &files {
        let mut out = json!({ "path": f });
        let code = check_path(f, &files, adding, &opt, &mut smt, &mut out);
        let status = match code {
            Some(0) => "proved",
            Some(1) => "not_proved",
            Some(_) => "error",
            None => "no_contracts",
        };
        if out["status"].is_null() {
            out["status"] = json!(status);
        }
        results.push(out);
        checked |= code.is_some();
        worst = worst.max(code.unwrap_or(0));
    }
    if !checked {
        // Success would sound as if something had been proved.
        worst = 2;
        if !opt.json {
            println!("\nnothing was verified");
        }
    }
    if opt.json {
        let all = json!({
            "schema": json::SCHEMA,
            "version": env!("CARGO_PKG_VERSION"),
            "npm_package": front::runtime_version(),
            "exit_code": worst,
            "files": results,
        });
        println!("{all:#}");
    } else {
        println!("\nZ3 queries: {}, from cache: {}", smt.calls, smt.hits);
    }
    if let Err(e) = smt.save() {
        eprintln!("warning: could not write the cache: {e}");
    }
    ExitCode::from(worst)
}

/// Prints as it goes, or fills `out` when JSON is wanted. Returns the exit code
/// for this file, or `None` if it has no contracts.
fn check_path(
    path: &str,
    named: &[String],
    adding: bool,
    opt: &Options,
    smt: &mut Smt,
    out: &mut Value,
) -> Option<u8> {
    let mut src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => return refuse(path, "", &[whole_file(format!("cannot read the file: {e}"))], opt, out),
    };
    if adding {
        let at = Path::new(path);
        if at.extension().is_some_and(|e| e == "tsx" || e == "jsx") {
            // Named for its fractions, which matter to the other files.
            if opt.json {
                out["functions"] = json!([]);
            } else {
                println!("{path}\n  - contracts in files with JSX are not supported yet");
            }
            return None;
        }
        let named: Vec<PathBuf> = named.iter().map(PathBuf::from).collect();
        let options =
            add::Options { int: opt.int, library: add::library_for(at), path: Some(at), named: &named };
        let added = add::add(&src, options, smt);
        if let Err(diags) = &added
            && front::parse_at(&src, &Files::around(at)).is_ok()
        {
            // Otherwise the check below explains what is wrong with the file.
            let why = diags.first().map_or("", |d| d.msg.as_str());
            return refuse(path, &src, &[whole_file(format!("no contracts can be added: {why}"))], opt, out);
        }
        if let Ok(added) = added {
            if !added.done.is_empty() {
                // An older runtime lacks functions that the new lines call.
                let texts = added.others.iter().map(|(p, text)| (real(p), text.clone()));
                let prog = front::parse_at(&added.source, &Files::around(at).replacing(texts));
                let mut diags = prog.map_or_else(|d| d, |p| front::check_runtime(&p, at));
                if diags.is_empty()
                    && let Err(e) = write_all(at, &added)
                {
                    diags.push(whole_file(e));
                }
                if !diags.is_empty() {
                    for d in &mut diags {
                        *d = whole_file(format!("no contracts were written: {}", d.msg));
                    }
                    return refuse(path, &src, &diags, opt, out);
                }
                src = added.source.clone();
            }
            if opt.json {
                out["added"] = json::added(&added);
            } else if !added.done.is_empty() || !added.skipped.is_empty() {
                text::added(path, &added);
            }
        }
    }
    check_source(path, src, opt, smt, out)
}

/// Writes the file and the types it needs from others, or nothing.
fn write_all(path: &Path, added: &add::Added) -> Result<(), String> {
    let mut before: Vec<(&Path, String)> = vec![];
    let others = added.others.iter().map(|(p, text)| (p.as_path(), text));
    for (p, text) in others.chain([(path, &added.source)]) {
        let done = std::fs::read_to_string(p).and_then(|old| {
            before.push((p, old));
            std::fs::write(p, text)
        });
        if let Err(e) = done {
            for (p, old) in before {
                let _ = std::fs::write(p, old);
            }
            return Err(format!("cannot write {}: {e}", p.display()));
        }
    }
    Ok(())
}

/// An error without a place in the source.
fn whole_file(msg: String) -> Diag {
    Diag { span: Span::default(), msg }
}

fn refuse(path: &str, src: &str, diags: &[Diag], opt: &Options, out: &mut Value) -> Option<u8> {
    if opt.json {
        out["errors"] = diags.iter().map(|d| json::error(src, d)).collect();
    } else {
        println!("{path}");
        text::errors(src, diags);
    }
    Some(2)
}

fn check_source(
    path: &str,
    mut src: String,
    opt: &Options,
    smt: &mut Smt,
    out: &mut Value,
) -> Option<u8> {
    let parsed = front::parse_at(&src, &Files::around(Path::new(path))).and_then(|p| {
        let diags = front::check_runtime(&p, Path::new(path));
        if diags.is_empty() { Ok(p) } else { Err(diags) }
    });
    let mut prog = match parsed {
        Ok(p) => p,
        Err(diags) => return refuse(path, &src, &diags, opt, out),
    };
    if !opt.json {
        println!("{path}");
    }
    if prog.own == 0 {
        if opt.json {
            out["functions"] = json!([]);
            out["not_checked"] = json!(prog.skipped);
        } else {
            println!("  - no function has a contract");
        }
        return None;
    }
    let mut functions = vec![];
    let mut failed = vec![];
    let mut weak = vec![];
    for i in 0..prog.own {
        let report = verify(&prog, i, smt);
        let seen_failing = report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_)));
        let look = opt.repair && !report.ok() && report.feasible != Some(false);
        let fixes = (look && seen_failing).then(|| repair(&src, &prog, i, &report, smt));
        let invariants =
            (look && !seen_failing && has_loop(&prog.funcs[i].body)).then(|| suggest(&src, &prog, i, smt));

        let mut applied = Applied::No;
        let mut new = None;
        if opt.fix {
            new = match (&fixes, &invariants) {
                (Some(r), _) if r.ambiguous => {
                    applied = Applied::Ambiguous;
                    None
                }
                (Some(r), _) => r.body.first().map(|f| f.edit.apply(&src)),
                (_, Some(edits)) if !edits.is_empty() => Some(suggest::apply(&src, edits)),
                _ => None,
            };
        }
        if let Some(text) = &new {
            match std::fs::write(path, text) {
                Ok(()) => applied = Applied::Yes,
                Err(e) => {
                    eprintln!("{path}: cannot write the file: {e}");
                    new = None;
                }
            }
        }
        let checked = Checked {
            src: &src,
            prog: &prog,
            index: i,
            report: &report,
            fixes: fixes.as_ref(),
            invariants: invariants.as_deref(),
            applied,
            strict: opt.strict,
        };
        if !opt.json {
            text::function(&checked);
        }
        let Some(text) = new else {
            if opt.json {
                functions.push(json::function(&checked));
            }
            if !report.ok() {
                failed.push(i);
            }
            if opt.strict && !explain::too_weak(&prog.funcs[i], &report).is_empty() {
                weak.push(i);
            }
            continue;
        };
        src = text;
        prog = prog.parse_again(&src).expect("the edit was parsed before it was proved");
        if opt.json || opt.strict {
            // Describe the code as it is now; the old one is gone.
            let report = verify(&prog, i, smt);
            if opt.strict && !explain::too_weak(&prog.funcs[i], &report).is_empty() {
                weak.push(i);
            }
            let now = Checked {
                src: &src,
                prog: &prog,
                index: i,
                report: &report,
                fixes: None,
                invariants: None,
                applied,
                strict: opt.strict,
            };
            if opt.json {
                functions.push(json::function(&now));
            }
            if !report.ok() {
                failed.push(i);
            }
        }
    }
    // Functions of other files are part of the proof, whether or not the files are
    // named. They are only looked at: fixing them is for a run on their own file.
    let mut others: Vec<usize> = (0..prog.own).flat_map(|i| reachable(&prog, i)).filter(|&c| c >= prog.own).collect();
    others.sort_unstable();
    others.dedup();
    let mut imported = vec![];
    for i in others {
        let report = verify(&prog, i, smt);
        let ok = report.ok();
        let thin = opt.strict && !explain::too_weak(&prog.funcs[i], &report).is_empty();
        if !ok {
            failed.push(i);
        } else if thin {
            weak.push(i);
        }
        let f = &prog.funcs[i];
        let status = if !ok { "not_proved" } else if thin { "too_weak" } else { "proved" };
        let from = f.source.as_ref().map_or("", |s| s.path.as_str());
        if opt.json {
            imported.push(json!({ "name": f.name, "path": from, "status": status }));
        } else if ok {
            println!("  ✓ {} in {from}: proved as well, because it is called", f.name);
        } else {
            println!("  ✗ {} in {from}: not proved, but called here; check that file for the reason", f.name);
        }
    }
    // A caller's proof rests on its callees' contracts.
    for (i, f) in prog.funcs.iter().enumerate().take(prog.own) {
        let on: Vec<_> = reachable(&prog, i)
            .into_iter()
            .filter(|c| failed.contains(c))
            .map(|c| prog.funcs[c].name.as_str())
            .collect();
        if opt.json {
            if let Some(entry) = functions.get_mut(i) {
                entry["only_holds_once_proved"] = json!(on);
            }
        } else if !on.is_empty() && !failed.contains(&i) {
            println!("  ~ {} only holds once `{}` does", f.name, on.join("`, `"));
        }
    }
    if opt.json {
        out["functions"] = json!(functions);
        out["called_in_other_files"] = json!(imported);
        out["not_checked"] = json!(prog.skipped);
    } else if !prog.skipped.is_empty() {
        println!("  - no contract, not checked: {}", prog.skipped.join(", "));
    }
    if !weak.is_empty() {
        if opt.json && failed.is_empty() {
            out["status"] = json!("too_weak");
        } else if !opt.json {
            let names: Vec<_> = weak.iter().map(|&i| prog.funcs[i].name.as_str()).collect();
            println!("  ✗ proved, but too weak for --strict: {}", names.join(", "));
        }
    }
    Some(!(failed.is_empty() && weak.is_empty()) as u8)
}

fn has_loop(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::While(_) => true,
        Stmt::Block(b) => has_loop(b),
        Stmt::If(_, t, e, _) => has_loop(t) || e.as_deref().is_some_and(has_loop),
        _ => false,
    })
}

fn reachable(prog: &Program, from: usize) -> Vec<usize> {
    let mut seen = vec![];
    let mut todo = prog.funcs[from].callees();
    while let Some(f) = todo.pop() {
        if !seen.contains(&f) {
            seen.push(f);
            todo.extend(prog.funcs[f].callees());
        }
    }
    seen
}
