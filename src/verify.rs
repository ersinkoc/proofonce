//! Combines the query generator, the solver and concrete replay into a verdict.

use crate::ast::*;
use crate::interp::{self, Stop, Value};
use crate::smt::{Answer, FULL, QUICK, Smt};
use crate::vc::{self, Trivial};

const SAMPLES: usize = 2000;

#[derive(Clone, Debug)]
pub enum Verdict {
    Proved,
    /// These arguments make the function fail when it is actually run.
    Refuted(Vec<Value>),
    /// The solver found an input, but the real code survives it: some callee
    /// promises less than it does.
    WeakCallee(Vec<Value>),
    Unknown,
}

#[derive(Clone, Debug)]
pub struct Problem {
    pub fail: Fail,
    pub span: Span,
    pub verdict: Verdict,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub proved: usize,
    pub problems: Vec<Problem>,
    /// `Some(false)`: no input satisfies `requires`; `None`: undecided.
    pub feasible: Option<bool>,
    pub dead: Vec<Span>,
    pub trivial: Vec<Trivial>,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.problems.is_empty() && self.feasible == Some(true)
    }
}

/// Fast yes/no used for repair candidates.
pub fn holds(prog: &Program, index: usize, smt: &mut Smt) -> bool {
    let vcs = vc::generate(prog, index);
    smt.check(&vcs.feasible, QUICK) == Answer::Sat
        && vcs.obligations.iter().all(|o| smt.check(&o.query, QUICK) == Answer::Unsat)
}

pub fn verify(prog: &Program, index: usize, smt: &mut Smt) -> Report {
    let f = &prog.funcs[index];
    let vcs = vc::generate(prog, index);
    let mut report = Report {
        feasible: match smt.check(&vcs.feasible, FULL) {
            Answer::Sat => Some(true),
            Answer::Unsat => Some(false),
            Answer::Unknown => None,
        },
        ..Report::default()
    };
    if report.feasible == Some(false) {
        return report;
    }
    let params: Vec<_> =
        vcs.params.iter().cloned().zip(f.params.iter().map(|&p| f.vars[p].ty)).collect();
    for o in &vcs.obligations {
        let verdict = match smt.check(&o.query, FULL) {
            Answer::Unsat => {
                report.proved += 1;
                continue;
            }
            Answer::Sat => match smt.model(&o.query, &params) {
                Some(args) => replay(prog, index, args, o.fail, o.span),
                None => search(prog, index, o.fail, o.span),
            },
            Answer::Unknown => search(prog, index, o.fail, o.span),
        };
        report.problems.push(Problem { fail: o.fail, span: o.span, verdict });
    }
    if report.ok() {
        lint(prog, index, &vcs, smt, &mut report);
    }
    report
}

fn replay(prog: &Program, index: usize, args: Vec<Value>, fail: Fail, span: Span) -> Verdict {
    match interp::run(prog, index, &args) {
        Err(Stop::Fail(..)) => Verdict::Refuted(args),
        Ok(_) => match search(prog, index, fail, span) {
            Verdict::Unknown if !prog.funcs[index].callees().is_empty() => Verdict::WeakCallee(args),
            Verdict::Unknown => {
                unreachable!("solver and interpreter disagree on {args:?}; this is a bug in proofonce")
            }
            found => found,
        },
        Err(_) => Verdict::Unknown,
    }
}

/// Looks for a concrete failure of one obligation without the solver.
fn search(prog: &Program, index: usize, fail: Fail, span: Span) -> Verdict {
    interp::samples(prog, index, SAMPLES)
        .into_iter()
        .find(|a| interp::run(prog, index, a) == Err(Stop::Fail(fail, span)))
        .map_or(Verdict::Unknown, Verdict::Refuted)
}

/// Hints about contracts that are proved but probably not what was meant.
fn lint(prog: &Program, index: usize, vcs: &vc::Vcs, smt: &mut Smt, report: &mut Report) {
    for (span, query) in &vcs.branches {
        let inside = report.dead.iter().any(|d| d.contains_inclusive(*span));
        if !inside && smt.check(query, QUICK) == Answer::Unsat {
            report.dead.push(*span);
        }
    }
    let f = &prog.funcs[index];
    let samples = interp::samples(prog, index, 200);
    for (what, query) in &vcs.trivial {
        let differs = samples.iter().any(|args| {
            let trivial = match what {
                Trivial::Const(n) => *n as Value,
                Trivial::Bool(b) => *b as Value,
                Trivial::Param(p) => {
                    args[f.params.iter().position(|q| q == p).expect("a parameter")]
                }
            };
            interp::run(prog, index, args) != Ok(trivial)
        });
        if differs && smt.check(query, QUICK) == Answer::Unsat {
            report.trivial.push(*what);
        }
    }
}
