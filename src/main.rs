use proofonce::ast::*;
use proofonce::repair::{Edit, Repairs, repair};
use proofonce::smt::Smt;
use proofonce::suggest::suggest;
use proofonce::vc::Trivial;
use proofonce::verify::{Problem, Report, Verdict, verify};
use proofonce::{front, interp};
use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "\
usage: proofonce [options] <file.ts>...
       proofonce add <file.ts>...   write contracts for functions that have none
       proofonce init [directory]   write the runtime file proofonce.ts

  --fix        write proved fixes and missing invariants to the file; contracts stay as they are
  --no-repair  do not look for fixes or invariants
  --no-cache   ignore earlier proofs

environment:
  PROOFONCE_CACHE_DIR  where proofs are remembered (default: the user cache directory)

exit code: 0 everything proved, 1 something is not proved, 2 a file could not be verified";

struct Options {
    fix: bool,
    repair: bool,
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

fn main() -> ExitCode {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let adding = args.first().is_some_and(|a| a == "add");
    if adding {
        args.remove(0);
    }
    match &args[..] {
        _ if adding => {}
        [cmd] if cmd == "init" => return init("."),
        [cmd, dir] if cmd == "init" => return init(dir),
        _ => {}
    }
    let mut files = vec![];
    let mut opt = Options { fix: false, repair: true };
    let mut cache = cache_file();
    for a in args {
        match a.as_str() {
            "--fix" => opt.fix = true,
            "--no-repair" => opt.repair = false,
            "--no-cache" => cache = None,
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
    let mut run = |f: &String| {
        if adding && !add_contracts(f, &mut smt) {
            return 2;
        }
        check_file(f, &opt, &mut smt)
    };
    let worst = files.iter().map(&mut run).max().unwrap_or(0);
    println!("\nZ3 queries: {}, from cache: {}", smt.calls, smt.hits);
    if let Err(e) = smt.save() {
        eprintln!("warning: could not write the cache: {e}");
    }
    ExitCode::from(worst)
}

/// Returns whether the file is worth checking afterwards.
fn add_contracts(path: &str, smt: &mut Smt) -> bool {
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: cannot read: {e}");
            return false;
        }
    };
    let added = match proofonce::add::add(&src, smt) {
        Ok(a) => a,
        // The normal check explains what is wrong with the file.
        Err(_) => return true,
    };
    // An older runtime lacks functions that the new lines call.
    let prog = front::parse(&added.source).unwrap_or_default();
    let diags = front::check_runtime(&prog, Path::new(path));
    if !added.done.is_empty() && !diags.is_empty() {
        println!("{path}: nothing written");
        for d in diags {
            println!("  ! {}", d.msg);
        }
        return false;
    }
    if added.done.is_empty() && added.skipped.is_empty() {
        return true;
    }
    println!("{path}: contracts");
    for (name, lines) in &added.done {
        println!("  + {name}");
        for l in lines {
            println!("        {l}");
        }
    }
    for (name, why) in &added.skipped {
        println!("  - {name}: left alone, {why}");
    }
    if added.done.is_empty() {
        return true;
    }
    if let Err(e) = std::fs::write(path, &added.source) {
        eprintln!("{path}: cannot write: {e}");
        return false;
    }
    if added.done.iter().any(|d| d.1.iter().any(|l| l.starts_with("requires("))) {
        println!("  note: `requires` is checked when the code runs, so calls that break it now throw");
    }
    println!();
    true
}

fn check_file(path: &str, opt: &Options, smt: &mut Smt) -> u8 {
    let mut src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: cannot read: {e}");
            return 2;
        }
    };
    println!("{path}");
    let parsed = front::parse(&src).and_then(|p| {
        let diags = front::check_runtime(&p, Path::new(path));
        if diags.is_empty() { Ok(p) } else { Err(diags) }
    });
    let mut prog = match parsed {
        Ok(p) => p,
        Err(diags) => {
            for d in diags {
                println!("  ! {}  {}", at(&src, d.span), d.msg);
                show(&src, d.span);
            }
            return 2;
        }
    };
    if prog.funcs.is_empty() {
        println!("  ! no function has a contract, nothing was verified");
        return 2;
    }
    let mut failed = vec![];
    for i in 0..prog.funcs.len() {
        let report = verify(&prog, i, smt);
        print_report(&src, &prog, i, &report);
        if report.ok() {
            continue;
        }
        if opt.repair && report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))) {
            let fixes = repair(&src, &prog, i, &report, smt);
            print_repairs(&src, &fixes);
            if opt.fix && let Some(new) = apply(path, &src, &fixes) {
                src = new;
                prog = front::parse(&src).expect("the fix was parsed before it was proved");
                continue;
            }
        }
        let seen_failing = report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_)));
        if opt.repair && !seen_failing && report.feasible == Some(true) && has_loop(&prog.funcs[i].body) {
            let edits = suggest(&src, &prog, i, smt);
            print_suggestion(&src, &edits);
            if opt.fix && !edits.is_empty() {
                let new = proofonce::suggest::apply(&src, &edits);
                if write_fix(path, &new) {
                    src = new;
                    prog = front::parse(&src).expect("the edits were parsed before they were proved");
                    continue;
                }
            }
        }
        failed.push(i);
    }
    // A caller's proof rests on its callees' contracts.
    for i in 0..prog.funcs.len() {
        let on: Vec<_> = reachable(&prog, i)
            .into_iter()
            .filter(|c| failed.contains(c))
            .map(|c| format!("`{}`", prog.funcs[c].name))
            .collect();
        if !on.is_empty() && !failed.contains(&i) {
            println!("  ~ {} only holds once {} does", prog.funcs[i].name, on.join(", "));
        }
    }
    if !prog.skipped.is_empty() {
        println!("  - no contract, not checked: {}", prog.skipped.join(", "));
    }
    !failed.is_empty() as u8
}

fn has_loop(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::While(_) => true,
        Stmt::Block(b) => has_loop(b),
        Stmt::If(_, t, e, _) => has_loop(t) || e.as_deref().is_some_and(has_loop),
        _ => false,
    })
}

fn print_suggestion(src: &str, edits: &[Edit]) {
    if edits.is_empty() {
        println!("    no simple invariant was found that completes the proof");
        return;
    }
    println!("    suggestion (proved): say what stays true in the loop");
    for e in edits {
        println!("        {} + {}", at(src, e.span), e.text.trim());
    }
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

fn print_report(src: &str, prog: &Program, index: usize, r: &Report) {
    let f = &prog.funcs[index];
    match r.feasible {
        Some(false) => {
            println!("  ✗ {}: the `requires` conditions contradict each other, so it can never be called", f.name);
            return;
        }
        None => println!("  ? {}: could not show that the `requires` conditions can be met", f.name),
        Some(true) if r.ok() => println!("  ✓ {}: {} obligations proved", f.name, r.proved),
        Some(true) => {
            println!("  ✗ {}: {} proved, {} not proved", f.name, r.proved, r.problems.len())
        }
    }
    for p in &r.problems {
        print_problem(src, prog, index, p);
    }
    for d in &r.dead {
        println!("    warning {}  no input can reach this branch", at(src, *d));
    }
    let drafts = f.ensures.iter().filter(|e| e.draft).count();
    if drafts > 0 {
        println!("    draft  {drafts} not confirmed: rename `draft` to `ensures` if it is what you want, or delete it");
    }
    if r.ok() && f.ensures.is_empty() {
        println!("    warning  no `ensures`: proved not to fail, but nothing is said about the result");
    }
    let trivial: Vec<_> = r
        .trivial
        .iter()
        .map(|t| match t {
            Trivial::Const(n) => format!("`return {n}`"),
            Trivial::Bool(b) => format!("`return {b}`"),
            Trivial::Param(p) => format!("`return {}`", f.vars[*p].name),
        })
        .collect();
    if !trivial.is_empty() {
        println!("    warning  weak contract: a body of just {} would pass too", trivial.join(" or "));
    }
}

fn print_problem(src: &str, prog: &Program, index: usize, p: &Problem) {
    let f = &prog.funcs[index];
    let what = match p.fail {
        Fail::DivByZero => "division by zero".to_string(),
        Fail::Overflow => "the result may leave the safe integer range (±(2^53 - 1))".to_string(),
        Fail::CallRequires(c, n) => {
            let c = &prog.funcs[c];
            format!("`{}` requires `{}`, which may not hold", c.name, text(src, c.requires[n].span))
        }
        Fail::Ensures(n) => {
            let e = &f.ensures[n];
            let name = if e.draft { "draft" } else { "ensures" };
            format!("`{name} {}` does not hold", text(src, e.pred.span))
        }
        Fail::Assert => "`assert` does not hold".to_string(),
        Fail::Throw => "this `throw` should be unreachable but can run".to_string(),
        Fail::InvariantInit => format!("`{}` does not hold when the loop starts", text(src, p.span)),
        Fail::InvariantStep => {
            format!("`{}` can hold before an iteration but not after it", text(src, p.span))
        }
        Fail::DecreasesNegative => {
            format!("`decreases {}` can be negative while the loop still runs", text(src, p.span))
        }
        Fail::DecreasesStep => {
            format!("`decreases {}` does not get smaller in every iteration", text(src, p.span))
        }
        Fail::MissingReturn => "a path ends without returning a value".to_string(),
    };
    println!("    {}  {what}", at(src, p.span));
    show(src, p.span);
    let list = |vars: &mut dyn Iterator<Item = (VarId, interp::Value)>| {
        vars.map(|(v, x)| format!("{} = {}", f.vars[v].name, value(f.vars[v].ty, x)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let call = |args: &[interp::Value]| {
        let args = list(&mut f.params.iter().copied().zip(args.iter().copied()));
        if args.is_empty() { "every call".to_string() } else { args }
    };
    match &p.verdict {
        Verdict::Refuted(args) => {
            let result = match interp::run(prog, index, args, interp::PATIENT) {
                Err(interp::Stop::Fail(Fail::Ensures(_), _)) => returned(prog, index, args)
                    .map(|v| format!("  ->  returns {}", value(f.ret, v)))
                    .unwrap_or_default(),
                _ => String::new(),
            };
            println!("      counterexample (executed): {}{result}", call(args));
        }
        Verdict::Suspect { args, state, survived } => {
            if *survived {
                println!("      not a failure that was seen: the code runs fine for {}", call(args));
            }
            if state.is_empty() {
                println!("      the `ensures` of a function it calls is too weak to rule this out");
            } else {
                println!(
                    "      the invariants and contracts do not rule out: {}{}",
                    list(&mut state.iter().copied()),
                    if args.is_empty() { String::new() } else { format!("  (with {})", call(args)) }
                );
            }
        }
        Verdict::Unknown => println!("      undecided: found neither a proof nor a counterexample"),
        Verdict::Proved => {}
    }
}

/// The value a function returns when its `ensures` is ignored.
fn returned(prog: &Program, index: usize, args: &[interp::Value]) -> Option<interp::Value> {
    let mut p = prog.clone();
    p.funcs[index].ensures.clear();
    interp::run(&p, index, args, interp::PATIENT).ok()
}

fn value(ty: Ty, v: interp::Value) -> String {
    if ty == Ty::Bool { (v != 0).to_string() } else { v.to_string() }
}

fn print_repairs(src: &str, r: &Repairs) {
    if r.ambiguous {
        println!("    fixes (all proved, but they behave differently; the contract does not say which is right):");
    } else if !r.body.is_empty() {
        println!("    fix (proved):");
    }
    let best = r.body.first().map(|f| f.kept);
    for (n, f) in r.body.iter().take_while(|f| Some(f.kept) == best).take(3).enumerate() {
        match f.kept {
            (_, 0) => println!("      {}. none of the sampled inputs worked before", n + 1),
            (same, all) => println!("      {}. same result on {same} of {all} inputs that already worked", n + 1),
        }
        diff(src, &f.edit);
    }
    if let Some((edit, cond, callers)) = &r.requires {
        println!("    or narrow the contract (moves the burden to callers): requires({cond})");
        diff(src, edit);
        if !callers.is_empty() {
            println!("      this would break these callers: {}", callers.join(", "));
        }
    }
    if r.body.is_empty() && r.requires.is_none() {
        println!("    no single edit was found that can be proved");
    }
}

fn apply(path: &str, src: &str, r: &Repairs) -> Option<String> {
    if r.ambiguous {
        println!("    --fix not applied: several different fixes are possible, the choice is yours");
        return None;
    }
    let new = r.body.first()?.edit.apply(src);
    write_fix(path, &new).then_some(new)
}

fn write_fix(path: &str, text: &str) -> bool {
    match std::fs::write(path, text) {
        Ok(()) => println!("    --fix applied"),
        Err(e) => {
            eprintln!("    --fix could not write the file: {e}");
            return false;
        }
    }
    true
}

fn line_of(src: &str, pos: u32) -> usize {
    src[..pos as usize].matches('\n').count()
}

fn at(src: &str, s: Span) -> String {
    let start = src[..s.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let col = src[start..s.start as usize].chars().count() + 1;
    format!("{}:{col}", line_of(src, s.start) + 1)
}

fn text(src: &str, s: Span) -> &str {
    &src[s.start as usize..s.end as usize]
}

fn show(src: &str, s: Span) {
    if let Some(l) = src.lines().nth(line_of(src, s.start)) {
        println!("      | {}", l.trim());
    }
}

fn diff(src: &str, e: &Edit) {
    let new = e.apply(src);
    let (old, new): (Vec<_>, Vec<_>) = (src.lines().collect(), new.lines().collect());
    let head = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
    let most = old.len().min(new.len()) - head;
    let tail = old.iter().rev().zip(new.iter().rev()).take(most).take_while(|(a, b)| a == b).count();
    for l in &old[head..old.len() - tail] {
        println!("        - {}", l.trim());
    }
    for l in &new[head..new.len() - tail] {
        println!("        + {}", l.trim());
    }
}
