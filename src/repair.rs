//! Proposes edits and keeps only those that pass the full proof.
//!
//! Candidates are plain text edits that go through the same parser and
//! verifier as hand-written code, so a bad candidate can only be discarded.

use crate::ast::*;
use crate::interp::{self, QUICK, Stop, Value};
use crate::needs::presence;
use crate::smt::Smt;
use crate::verify::{self, Report, Verdict};
use std::time::{Duration, Instant};

const BUDGET: Duration = Duration::from_secs(10);
const KEEP: usize = 8;

#[derive(Clone, Debug)]
pub struct Edit {
    pub span: Span,
    pub text: String,
}

impl Edit {
    pub fn apply(&self, src: &str) -> String {
        format!("{}{}{}", &src[..self.span.start as usize], self.text, &src[self.span.end as usize..])
    }
}

#[derive(Clone, Debug)]
pub struct Fix {
    pub edit: Edit,
    /// Results on inputs the original already handled correctly: (same, all).
    pub kept: (usize, usize),
    outputs: Vec<Option<Vec<Value>>>,
}

#[derive(Debug, Default)]
pub struct Repairs {
    /// Proved body edits, best first.
    pub body: Vec<Fix>,
    /// The best edits tie and behave differently: the contract does not say
    /// which one is meant, so none may be applied automatically.
    pub ambiguous: bool,
    /// A `requires` that makes the function provable, and the callers that no
    /// longer are.
    pub requires: Option<(Edit, String, Vec<String>)>,
}

pub fn repair(src: &str, prog: &Program, index: usize, report: &Report, smt: &mut Smt) -> Repairs {
    let deadline = Instant::now() + BUDGET;
    // Inputs that run into the iteration limit say nothing about a candidate.
    let (samples, before): (Vec<_>, Vec<_>) = interp::samples(prog, index, 400)
        .into_iter()
        .map(|a| (interp::run(prog, index, &a, QUICK), a))
        .filter(|(r, _)| matches!(r, Ok(_) | Err(Stop::Fail(..))))
        .map(|(r, a)| (a, r.ok()))
        .unzip();
    let bad: Vec<_> = report
        .problems
        .iter()
        .filter_map(|p| match &p.verdict {
            Verdict::Refuted(a) => Some(a.clone()),
            _ => None,
        })
        .collect();

    let mut out = Repairs::default();
    // Without a failure that really happens the code may well be right, and the
    // thing to change is an invariant or another function's contract.
    if bad.is_empty() {
        return out;
    }
    for edit in body_edits(src, prog, index) {
        if out.body.len() == KEEP || Instant::now() > deadline {
            break;
        }
        let Ok(new) = prog.parse_again(&edit.apply(src)) else { continue };
        if new.funcs[index].misfits() > prog.funcs[index].misfits() {
            continue;
        }
        // Running is far cheaper than proving, so filter with it first.
        if bad.iter().any(|a| interp::run(&new, index, a, interp::PATIENT).is_err()) {
            continue;
        }
        let runs: Vec<_> = samples.iter().map(|a| interp::run(&new, index, a, QUICK)).collect();
        if runs.iter().any(|r| matches!(r, Err(Stop::Fail(..)))) || !verify::holds(&new, index, smt) {
            continue;
        }
        let outputs: Vec<_> = runs.into_iter().map(Result::ok).collect();
        let was_ok = before.iter().filter(|o| o.is_some()).count();
        let same = before.iter().zip(&outputs).filter(|(a, b)| a.is_some() && a == b).count();
        // Results that were not observed may differ, so they never count as equal.
        let observed = !outputs.is_empty() && !outputs.contains(&None);
        if !observed || !out.body.iter().any(|x| x.outputs == outputs) {
            out.body.push(Fix { edit, kept: (same, was_ok), outputs });
        }
    }
    out.body.sort_by_key(|x| std::cmp::Reverse(x.kept.0));
    // Fixes seen to agree were merged above, so a tie is, or may be, a difference.
    out.ambiguous = matches!(&out.body[..], [a, b, ..] if a.kept == b.kept);
    let working: Vec<_> =
        samples.iter().zip(&before).filter(|(_, o)| o.is_some()).map(|(a, _)| a.clone()).collect();
    out.requires = precondition(src, prog, index, &working, smt, deadline + BUDGET);
    out
}

fn slice(src: &str, s: Span) -> &str {
    &src[s.start as usize..s.end as usize]
}

fn arith_text(op: Arith) -> &'static str {
    match op {
        Arith::Add => "+",
        Arith::Sub => "-",
        Arith::Mul => "*",
    }
}

/// Single edits to the body, most conservative first. Contracts are never touched.
fn body_edits(src: &str, prog: &Program, index: usize) -> Vec<Edit> {
    let f = &prog.funcs[index];
    // Tiers: boundary and constant slips, wrong operator or name, clamps, guards.
    let mut tiers: [Vec<Edit>; 4] = Default::default();
    let relevant = prog.relevant_params(index);
    let unread: Vec<VarId> = f.params.iter().zip(relevant).filter(|p| !p.1).map(|p| *p.0).collect();
    walk_stmts(&f.body, &mut |e| {
        let mut put = |tier: usize, span: Span, text: String| tiers[tier].push(Edit { span, text });
        let operator = |a: &Expr, b: &Expr, from: &str, to: &str| {
            let gap = Span::new(a.span.end, b.span.start.max(a.span.end));
            slice(src, gap).find(from).map(|i| {
                let start = gap.start + i as u32;
                (Span::new(start, start + from.len() as u32), to.to_string())
            })
        };
        match &e.kind {
            Kind::Cmp(op, a, b) => {
                let (near, far) = match op {
                    Cmp::Lt => (Cmp::Le, vec![Cmp::Gt, Cmp::Ge]),
                    Cmp::Le => (Cmp::Lt, vec![Cmp::Ge, Cmp::Gt]),
                    Cmp::Gt => (Cmp::Ge, vec![Cmp::Lt, Cmp::Le]),
                    Cmp::Ge => (Cmp::Gt, vec![Cmp::Le, Cmp::Lt]),
                    Cmp::Eq => (Cmp::Ne, vec![Cmp::Le, Cmp::Ge]),
                    Cmp::Ne => (Cmp::Eq, vec![Cmp::Lt, Cmp::Gt]),
                };
                let ops = std::iter::once((0, near)).chain(far.into_iter().map(|o| (1, o)));
                for (tier, to) in ops {
                    if let Some((s, t)) = operator(a, b, op.text(), to.text()) {
                        put(tier, s, t);
                    }
                }
            }
            Kind::Arith(op, a, b) if a.span.end < b.span.start => {
                let whole = slice(src, e.span);
                put(0, e.span, format!("{whole} - 1"));
                put(0, e.span, format!("{whole} + 1"));
                put(0, e.span, slice(src, a.span).to_string());
                put(0, e.span, slice(src, b.span).to_string());
                for to in [Arith::Add, Arith::Sub, Arith::Mul] {
                    if to != *op
                        && let Some((s, t)) = operator(a, b, arith_text(*op), arith_text(to))
                    {
                        put(1, s, t);
                    }
                }
                if *op == Arith::Sub {
                    let (l, r) = (slice(src, a.span), slice(src, b.span));
                    put(1, e.span, format!("({r}) - ({l})"));
                }
            }
            Kind::And(a, b) | Kind::Or(a, b) => {
                let (from, to) = if matches!(e.kind, Kind::And(..)) { ("&&", "||") } else { ("||", "&&") };
                if let Some((s, t)) = operator(a, b, from, to) {
                    put(1, s, t);
                }
            }
            // Not for the name of a constant, which is there to be used.
            Kind::Int(n) if slice(src, e.span).trim_start_matches('-').starts_with(|c: char| c.is_ascii_digit()) => {
                for to in [n + 1, n - 1] {
                    put(0, e.span, to.to_string());
                }
            }
            // Zero-width spans mark expressions that are not in the source.
            Kind::Var(v) if e.span.start < e.span.end => {
                for (i, w) in f.vars.iter().enumerate() {
                    // The samples have no values for fields that are not read.
                    if i != *v && w.ty == e.ty && !unread.contains(&i) && !w.name.contains(' ') {
                        put(1, e.span, crate::ast::in_source(&w.name));
                    }
                }
            }
            Kind::Needs(..) if e.span.start < e.span.end => {
                let other = match e.ty {
                    Ty::Int => "0",
                    Ty::Bool => "false",
                    _ => return,
                };
                let text = slice(src, e.span).trim_end_matches('!');
                put(0, e.span, format!("({text} ?? {other})"));
                if let Some((object, field)) = text.rsplit_once('.') {
                    put(0, e.span, format!("({}?.{field} ?? {other})", object.trim_end_matches('!')));
                }
            }
            Kind::Min(_) | Kind::Max(_) => {
                let text = slice(src, e.span);
                let to = if matches!(e.kind, Kind::Min(_)) { "Math.max" } else { "Math.min" };
                if text.starts_with("Math.m") {
                    put(1, e.span, format!("{to}{}", &text["Math.max".len()..]));
                }
            }
            _ => {}
        }
    });

    let ints = prog.int_params(index);
    let limits: Vec<&str> = std::iter::once("0").chain(ints.iter().map(String::as_str)).collect();
    conditions_and_returns(&f.body, &mut |e, is_return| {
        let text = slice(src, e.span);
        // Not in the source, such as the fields of an object that has a name.
        if text.is_empty() {
            return;
        }
        if !is_return {
            tiers[1].push(Edit { span: e.span, text: format!("!({text})") });
        } else if e.ty == Ty::Int {
            if !matches!(e.kind, Kind::Arith(..) | Kind::Int(_)) {
                for step in ["+ 1", "- 1"] {
                    // Only `?:` binds weaker than a sum.
                    let whole =
                        if matches!(e.kind, Kind::Ite(..)) { format!("({text})") } else { text.into() };
                    tiers[0].push(Edit { span: e.span, text: format!("{whole} {step}") });
                }
            }
            for l in &limits {
                tiers[1].push(Edit { span: e.span, text: l.to_string() });
                for m in ["max", "min"] {
                    tiers[2].push(Edit { span: e.span, text: format!("Math.{m}({l}, {text})") });
                }
            }
            for l in &ints {
                tiers[2].push(Edit { span: e.span, text: format!("Math.max(0, Math.min({l}, {text}))") });
            }
        }
    });

    let results: Vec<&str> = match f.plain_result() {
        Some(Ty::Int) => limits,
        Some(Ty::Bool) => vec!["false", "true"],
        Some(Ty::Text(_) | Ty::Column(_)) => vec![],
        // All of it, if that may be missing.
        None => f.absent_results.iter().filter(|m| m.there == 0).map(|m| m.absent.text()).collect(),
    };
    let at = Span::new(f.contract_end, f.contract_end);
    for m in maybes(f) {
        for r in &results {
            tiers[3].push(Edit { span: at, text: format!("\n  if ({}) return {r};", presence(f, m, "===")) });
        }
    }
    for p in &ints {
        for test in ["=== 0", "< 0"] {
            for r in &results {
                tiers[3].push(Edit { span: at, text: format!("\n  if ({p} {test}) return {r};") });
            }
        }
    }
    tiers.into_iter().flatten().collect()
}

/// The parameters, and fields of them, that may be missing and have a name.
fn maybes(f: &Func) -> impl Iterator<Item = &Maybe> {
    f.maybes.iter().filter(|m| {
        let Var { name, ty } = &f.vars[m.there];
        f.params.contains(&m.there) && !Maybe::path(name).contains(' ') && (*ty == Ty::Bool || m.kinds.is_some() && matches!(ty, Ty::Text(_)))
    })
}

fn conditions_and_returns<'a>(stmts: &'a [Stmt], f: &mut dyn FnMut(&'a Expr, bool)) {
    for s in stmts {
        match s {
            Stmt::Return(all, _) => all.iter().for_each(|e| f(e, true)),
            Stmt::If(c, t, e, _) => {
                f(c, false);
                conditions_and_returns(t, f);
                conditions_and_returns(e.as_deref().unwrap_or_default(), f);
            }
            Stmt::Block(b) => conditions_and_returns(b, f),
            Stmt::While(w) => conditions_and_returns(&w.body, f),
            _ => {}
        }
    }
}

/// The first `requires` from a fixed list, weakest first, that makes the function
/// provable without forbidding most of the inputs that already work.
fn precondition(
    src: &str,
    prog: &Program,
    index: usize,
    working: &[Vec<Value>],
    smt: &mut Smt,
    deadline: Instant,
) -> Option<(Edit, String, Vec<String>)> {
    let f = &prog.funcs[index];
    let ints = prog.int_params(index);
    let mut single: Vec<String> = maybes(f).map(|m| presence(f, m, "!==")).collect();
    for p in &ints {
        single.extend([format!("{p} !== 0"), format!("{p} >= 0"), format!("{p} > 0")]);
        single.extend(ints.iter().filter(|q| *q != p).map(|q| format!("{p} <= {q}")));
    }
    let bounds: Vec<String> = ["1_000_000_000_000", "1_000_000_000", "1_000_000", "1_000"]
        .iter()
        .map(|k| ints.iter().map(|p| format!("Math.abs({p}) <= {k}")).collect::<Vec<_>>().join(" && "))
        .filter(|s| !s.is_empty())
        .collect();
    let pairs = single.iter().flat_map(|s| bounds.iter().map(move |b| format!("{s} && {b}")));
    let all: Vec<String> = single.iter().cloned().chain(bounds.iter().cloned()).chain(pairs).collect();

    for cond in all {
        if Instant::now() > deadline {
            return None;
        }
        let at = Span::new(f.contract_end, f.contract_end);
        let edit = Edit { span: at, text: format!("\n  requires({cond});") };
        // Fails for every candidate alike when `requires` is not imported.
        let Ok(new) = prog.parse_again(&edit.apply(src)) else { return None };
        if new.funcs[index].misfits() > prog.funcs[index].misfits() {
            continue;
        }
        let allowed = working
            .iter()
            .filter(|a| interp::run(&new, index, a, QUICK) != Err(Stop::Precondition))
            .count();
        if allowed * 3 < working.len() * 2 {
            continue;
        }
        let broken = interp::samples(&new, index, 200)
            .iter()
            .any(|a| matches!(interp::run(&new, index, a, QUICK), Err(Stop::Fail(..))));
        if broken || !verify::holds(&new, index, smt) {
            continue;
        }
        let callers = (0..new.own)
            .filter(|&c| new.funcs[c].callees().contains(&index))
            .filter(|&c| verify::holds(prog, c, smt) && !verify::holds(&new, c, smt))
            .map(|c| new.funcs[c].name.clone())
            .collect();
        return Some((edit, cond, callers));
    }
    None
}
