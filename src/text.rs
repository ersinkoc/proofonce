//! Output for people.

use crate::explain::{self, Shown, position};
use crate::{Applied, Checked};
use proofonce::add::Added;
use proofonce::ast::*;
use proofonce::front::Diag;
use proofonce::interp;
use proofonce::needs::quoted;
use proofonce::repair::{Edit, Repairs};
use proofonce::types::shown as shown_path;
use proofonce::verify::{Problem, Report, Verdict};
use std::path::Path;

pub fn function(c: &Checked) {
    print_report(c.src, c.prog, c.index, c.report, c.strict);
    if let Some(r) = c.fixes {
        print_repairs(c.src, r);
    }
    if let Some(edits) = c.invariants {
        print_suggestion(c.src, edits);
    }
    match c.applied {
        Applied::No => {}
        Applied::Yes => println!("    --fix applied"),
        Applied::Ambiguous => {
            println!("    --fix not applied: several different fixes are possible, the choice is yours");
        }
    }
}

pub fn errors(src: &str, diags: &[Diag]) {
    for d in diags {
        if d.span == Span::default() {
            println!("  ! {}", d.msg);
        } else {
            println!("  ! {}  {}", at(src, d.span), d.msg);
            show(src, d.span);
        }
    }
}

pub fn added(path: &str, added: &Added) {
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
    for (other, _) in &added.others {
        println!("  {}: `number` is `int` now in the types that these functions read", shown_path(other));
    }
    if !added.unclear.is_empty() {
        let mut files: Vec<_> = added.unclear_in.iter().map(|p| shown_path(p)).collect();
        let elsewhere = !files.is_empty();
        files.push(shown_path(Path::new(path)));
        let these = if elsewhere { "these files" } else { "this file" };
        print!("  if the numbers in {these} are whole, such as cents or counts: ");
        // A command is there to be copied into a shell.
        let harmless = |c: char| c.is_alphanumeric() || matches!(c, '_' | '-' | '.' | '/' | ':');
        if files.iter().all(|f| f.chars().all(harmless)) {
            println!("proofonce add --int {}", files.join(" "));
        } else {
            println!("use `proofonce add --int` with {}", files.iter().map(|f| format!("{f:?}")).collect::<Vec<_>>().join(", "));
        }
        if elsewhere {
            println!("  name the files that use these types too: a fraction in any other file is not noticed, and will throw");
        }
    }
    if added.done.iter().any(|d| d.1.iter().any(|l| l.starts_with("requires("))) {
        println!("  note: `requires` is checked when the code runs, so calls that break it now throw");
    }
    println!();
}

fn print_report(src: &str, prog: &Program, index: usize, r: &Report, strict: bool) {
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
    let (weak, draft) = if strict { ("error", "error  draft") } else { ("warning", "draft") };
    let drafts = f.ensures.iter().filter(|e| e.draft).count();
    if drafts > 0 {
        println!("    {draft}  {drafts} not confirmed: rename `draft` to `ensures` if it is what you want, or delete it");
    }
    if r.ok() && f.ensures.is_empty() {
        println!("    {weak}  no `ensures`: proved not to fail, but nothing is said about the result");
    }
    let trivial: Vec<_> = explain::trivial(prog, f, r).iter().map(|t| format!("`{t}`")).collect();
    if !trivial.is_empty() {
        println!("    {weak}  weak contract: a body of just {} would pass too", trivial.join(" or "));
    }
}

fn print_problem(src: &str, prog: &Program, index: usize, p: &Problem) {
    let f = &prog.funcs[index];
    println!("    {}  {}", at(src, p.span), explain::problem(src, prog, index, p));
    show(src, p.span);
    let list = |vars: Vec<(String, Shown)>| {
        vars.iter().map(|(name, x)| format!("{name} = {}", shown(x))).collect::<Vec<_>>().join(", ")
    };
    let call = |args: &[interp::Value]| {
        let args = list(explain::arguments(prog, index, args));
        if args.is_empty() { "every call".to_string() } else { args }
    };
    match &p.verdict {
        Verdict::Refuted(args) => {
            let result = explain::returned(prog, index, args)
                .map(|v| format!("  ->  returns {}", shown(&explain::shown(prog, f.ret, v))))
                .unwrap_or_default();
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
                    list(explain::state(prog, f, state)),
                    if args.is_empty() { String::new() } else { format!("  (with {})", call(args)) }
                );
            }
        }
        Verdict::Unknown => println!("      undecided: found neither a proof nor a counterexample"),
        Verdict::Proved => {}
    }
}

fn shown(x: &Shown) -> String {
    match x {
        Shown::Int(x) => x.to_string(),
        Shown::Bool(x) => x.to_string(),
        Shown::Text(x) => quoted(x),
        Shown::Object(fields) => {
            let fields: Vec<_> = fields.iter().map(|(name, x)| format!("{name}: {}", shown(x))).collect();
            format!("{{ {} }}", fields.join(", "))
        }
    }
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

fn at(src: &str, s: Span) -> String {
    let (line, column) = position(src, s);
    format!("{line}:{column}")
}

fn show(src: &str, s: Span) {
    if let Some(l) = src.lines().nth(position(src, s).0 - 1) {
        println!("      | {}", l.trim());
    }
}

fn diff(src: &str, e: &Edit) {
    let (old, new) = explain::diff(src, e);
    for l in old {
        println!("        - {l}");
    }
    for l in new {
        println!("        + {l}");
    }
}
