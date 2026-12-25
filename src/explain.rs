//! What both output formats need to say about a result.

use proofonce::ast::*;
use proofonce::interp;
use proofonce::needs::quoted;
use proofonce::repair::Edit;
use proofonce::vc::Trivial;
use proofonce::verify::{Problem, Report};

pub fn problem(src: &str, prog: &Program, index: usize, p: &Problem) -> String {
    let f = &prog.funcs[index];
    match p.fail {
        Fail::DivByZero => "division by zero".to_string(),
        Fail::Overflow => "the result may leave the safe integer range (±(2^53 - 1))".to_string(),
        Fail::Round => "`Math.round(a / b)` can be off by one if `a` is beyond ±2^52".to_string(),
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
    }
}

/// Bodies that would satisfy the contract as well, as source text.
pub fn trivial(prog: &Program, f: &Func, r: &Report) -> Vec<String> {
    r.trivial
        .iter()
        .map(|t| match t {
            Trivial::Const(n) => format!("return {n}"),
            Trivial::Bool(b) => format!("return {b}"),
            Trivial::Text(i) => format!("return {}", quoted(&prog.texts[*i])),
            Trivial::Param(p) => format!("return {}", f.vars[*p].name),
        })
        .collect()
}

/// Why the contract of a proved function says too little for `--strict`.
pub fn too_weak(f: &Func, r: &Report) -> Vec<&'static str> {
    let reasons = [
        (f.ensures.is_empty(), "says_nothing_about_result"),
        (f.ensures.iter().any(|e| e.draft), "unconfirmed_drafts"),
        (!r.trivial.is_empty(), "also_satisfied_by"),
    ];
    reasons.into_iter().filter(|(yes, _)| r.ok() && *yes).map(|(_, why)| why).collect()
}

/// The value a function returns for a counterexample to its `ensures`.
pub fn returned(prog: &Program, index: usize, args: &[interp::Value]) -> Option<interp::Value> {
    let ran = interp::run(prog, index, args, interp::PATIENT);
    if !matches!(ran, Err(interp::Stop::Fail(Fail::Ensures(_), _))) {
        return None;
    }
    let mut p = prog.clone();
    p.funcs[index].ensures.clear();
    interp::run(&p, index, args, interp::PATIENT).ok()
}

/// A value as it is shown: fields are gathered into their object again.
pub enum Shown {
    Int(interp::Value),
    Bool(bool),
    Text(String),
    Object(Vec<(String, Shown)>),
}

pub fn shown(prog: &Program, ty: Ty, v: interp::Value) -> Shown {
    match ty {
        Ty::Int => Shown::Int(v),
        Ty::Bool => Shown::Bool(v != 0),
        Ty::Text(_) => Shown::Text(match usize::try_from(v).ok().and_then(|i| prog.texts.get(i)) {
            Some(s) => s.to_string(),
            // Any string that the program does not mention will do.
            None => (v..)
                .map(|n| format!("other text {n}"))
                .find(|s| prog.texts.iter().all(|t| **t != **s))
                .expect("there is no end of texts"),
        }),
    }
}

/// The arguments of a call. Fields that make no difference are left out.
pub fn arguments(prog: &Program, index: usize, args: &[interp::Value]) -> Vec<(String, Shown)> {
    let f = &prog.funcs[index];
    let relevant = prog.relevant_params(index);
    gather(prog, (0..args.len()).filter(|&i| relevant[i]).map(|i| (&f.shown[i], f.vars[f.params[i]].ty, args[i])))
}

pub fn state(prog: &Program, f: &Func, vars: &[(VarId, interp::Value)]) -> Vec<(String, Shown)> {
    gather(prog, vars.iter().map(|&(v, x)| (&f.vars[v].name, f.vars[v].ty, x)))
}

fn gather<'a>(prog: &Program, vars: impl Iterator<Item = (&'a String, Ty, interp::Value)>) -> Vec<(String, Shown)> {
    let mut out = vec![];
    for (name, ty, x) in vars {
        let mut at = &mut out;
        let mut path = name.split('.');
        let last = path.next_back().unwrap_or_default();
        for step in path {
            let i = at.iter().position(|(n, _)| n == step).unwrap_or_else(|| {
                at.push((step.to_string(), Shown::Object(vec![])));
                at.len() - 1
            });
            let Shown::Object(fields) = &mut at[i].1 else { unreachable!("a value has no fields") };
            at = fields;
        }
        at.push((last.to_string(), shown(prog, ty, x)));
    }
    out
}

/// Line and column, both counted from one.
pub fn position(src: &str, s: Span) -> (usize, usize) {
    let start = src[..s.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let line = src[..s.start as usize].matches('\n').count() + 1;
    (line, src[start..s.start as usize].chars().count() + 1)
}

pub fn text(src: &str, s: Span) -> &str {
    &src[s.start as usize..s.end as usize]
}

/// The lines an edit removes and adds.
pub fn diff(src: &str, e: &Edit) -> (Vec<String>, Vec<String>) {
    let new = e.apply(src);
    let (old, new): (Vec<_>, Vec<_>) = (src.lines().collect(), new.lines().collect());
    let head = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
    let most = old.len().min(new.len()) - head;
    let tail = old.iter().rev().zip(new.iter().rev()).take(most).take_while(|(a, b)| a == b).count();
    let trim = |l: &[&str]| l.iter().map(|l| l.trim().to_string()).collect();
    (trim(&old[head..old.len() - tail]), trim(&new[head..new.len() - tail]))
}
