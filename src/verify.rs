//! Combines the query generator, the solver and concrete replay into a verdict.

use crate::ast::*;
use crate::interp::{self, Stop, Value};
use crate::smt::{Answer, CANDIDATE, FULL, ITEMS, QUICK, Smt};
use crate::vc::{self, Obligation, Trivial};

const SAMPLES: usize = 2000;

#[derive(Clone, Debug)]
pub enum Verdict {
    Proved,
    /// These arguments make the function fail when it is actually run.
    Refuted(Vec<Value>),
    /// The contracts and invariants allow this, but no real run was seen doing
    /// it: probably the code is fine and one of them says too little.
    Suspect {
        args: Vec<Value>,
        /// Loop variables (or the result, inside `ensures`) in that situation.
        state: Vec<(VarId, Value)>,
        /// Running the function with `args` succeeded.
        survived: bool,
    },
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
    /// Results that would do as well, by field.
    pub trivial: Vec<Vec<Trivial>>,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.problems.is_empty() && self.feasible == Some(true)
    }
}

/// Fast yes/no used for repair candidates.
pub fn holds(prog: &Program, index: usize, smt: &mut Smt) -> bool {
    let vcs = vc::generate(prog, index);
    smt.check(&vcs.feasible, CANDIDATE) == Answer::Sat
        && vcs.obligations.iter().all(|o| smt.check(&o.query, CANDIDATE) == Answer::Unsat)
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
        // Proofs are found soon. If there is none, running the code is quicker than
        // to work out an input from a question as large as this.
        if o.abstracted
            && o.query.len() > LARGE
            && smt.check(&o.query, QUICK) != Answer::Unsat
            && let Verdict::Refuted(args) = search(prog, index, o)
        {
            let args = smaller(prog, index, args, o);
            report.problems.push(Problem { fail: o.fail, span: o.span, verdict: Verdict::Refuted(args) });
            continue;
        }
        let verdict = match smt.check(&o.query, FULL) {
            Answer::Unsat => {
                report.proved += 1;
                continue;
            }
            Answer::Sat => {
                let mut names = params.clone();
                names.extend(o.state.iter().map(|(v, n)| (n.clone(), f.vars[*v].ty)));
                match smt.model(&o.query, &names) {
                    Some(values) => replay(prog, index, values, o),
                    None => search(prog, index, o),
                }
            }
            Answer::Unknown => search(prog, index, o),
        };
        let verdict = match verdict {
            Verdict::Refuted(args) => Verdict::Refuted(smaller(prog, index, args, o)),
            other => other,
        };
        report.problems.push(Problem { fail: o.fail, span: o.span, verdict });
    }
    if report.ok() {
        lint(prog, index, &vcs, smt, &mut report);
    }
    report
}

/// Runs the solver's input for real before calling it a counterexample.
fn replay(prog: &Program, index: usize, mut values: Vec<Value>, o: &Obligation) -> Verdict {
    let state = values.split_off(prog.funcs[index].params.len());
    let args = values;
    let ran = interp::run(prog, index, &args, interp::PATIENT);
    if ran == Err(Stop::Fail(o.fail, o.span)) {
        return Verdict::Refuted(args);
    }
    if !o.abstracted {
        return match ran {
            Err(Stop::Fail(..)) => Verdict::Refuted(args),
            Err(_) => Verdict::Unknown,
            // Only the first items of a very long list are known here.
            Ok(_) if prog.funcs[index].lists.iter().any(|l| {
                let of = prog.funcs[index].params.iter().position(|&p| p == l.length);
                of.is_some_and(|i| args[i] > ITEMS)
            }) => search(prog, index, o),
            Ok(_) => {
                unreachable!("solver and interpreter disagree on {args:?}; this is a bug in proofonce")
            }
        };
    }
    match search(prog, index, o) {
        Verdict::Unknown => Verdict::Suspect {
            args,
            state: o.state.iter().map(|s| s.0).zip(state).collect(),
            survived: ran.is_ok(),
        },
        found => found,
    }
}

/// Bytes of a question from which on finding an input for it takes long.
const LARGE: usize = 40_000;

/// The same failure with shorter lists and smaller numbers, if that is possible.
fn smaller(prog: &Program, index: usize, mut args: Vec<Value>, o: &Obligation) -> Vec<Value> {
    let f = &prog.funcs[index];
    let mut left = 600;
    let mut fails = |a: &[Value]| {
        left -= 1;
        left > 0 && interp::run(prog, index, a, interp::QUICK) == Err(Stop::Fail(o.fail, o.span))
    };
    let of = |v: VarId| f.params.iter().position(|p| *p == v).expect("a parameter");
    if f.lists.is_empty() || f.lists.iter().any(|l| args[of(l.length)] > 40) {
        return args;
    }
    for l in &f.lists {
        let mut n = 0;
        while n < args[of(l.length)] as usize {
            let mut less = args.clone();
            less[of(l.length)] -= 1;
            for &c in &l.columns {
                let all: Vec<_> = (0..args[of(l.length)] as usize).filter(|i| *i != n).map(|i| interp::item(args[of(c)], i)).collect();
                less[of(c)] = interp::column(&all);
            }
            if fails(&less) { args = less } else { n += 1 }
        }
    }
    let simpler = |v: Value| [0, 1, -1, v / 2].into_iter().filter(move |x| x.abs() < v.abs());
    for (i, &p) in f.params.iter().enumerate() {
        if let Some(l) = f.lists.iter().find(|l| l.columns.contains(&p)) {
            if f.vars[p].ty != Ty::Column(Item::Int) {
                continue;
            }
            for n in 0..args[of(l.length)] as usize {
                // As long as one of them does.
                while let Some(less) = simpler(interp::item(args[i], n)).find_map(|x| {
                    let mut all: Vec<_> = (0..args[of(l.length)] as usize).map(|n| interp::item(args[i], n)).collect();
                    all[n] = x;
                    let mut less = args.clone();
                    less[i] = interp::column(&all);
                    fails(&less).then_some(less)
                }) {
                    args = less;
                }
            }
        } else if f.vars[p].ty == Ty::Int && !f.lists.iter().any(|l| l.length == p) {
            while let Some(less) = simpler(args[i]).find_map(|x| {
                let mut less = args.clone();
                less[i] = x;
                fails(&less).then_some(less)
            }) {
                args = less;
            }
        }
    }
    args
}

/// Looks for a concrete failure of one obligation without the solver.
fn search(prog: &Program, index: usize, o: &Obligation) -> Verdict {
    let samples = interp::samples(prog, index, SAMPLES);
    let fails = |a: &Vec<Value>| interp::run(prog, index, a, interp::QUICK) == Err(Stop::Fail(o.fail, o.span));
    if let Some(found) = samples.iter().find(|a| fails(a)) {
        return Verdict::Refuted(found.clone());
    }
    // Fractions go wrong for a few numbers in between, such as 29 of 100.
    let f = &prog.funcs[index];
    if f.has_real() {
        let ok = |a: &&Vec<Value>| interp::run(prog, index, a, interp::QUICK) != Err(Stop::Precondition);
        for from in samples.iter().filter(ok).take(12) {
            for (i, p) in f.params.iter().enumerate() {
                if f.vars[*p].ty != Ty::Int || f.lists.iter().any(|l| l.length == *p) {
                    continue;
                }
                let mut args = from.clone();
                for n in (0..1500).flat_map(|n| [n, -n]) {
                    args[i] = n;
                    if fails(&args) {
                        return Verdict::Refuted(args);
                    }
                }
            }
        }
    }
    Verdict::Unknown
}

/// Hints about contracts that are proved but probably not what was meant.
fn lint(prog: &Program, index: usize, vcs: &vc::Vcs, smt: &mut Smt, report: &mut Report) {
    for (span, query) in &vcs.branches {
        let inside = report.dead.iter().any(|d| d.contains_inclusive(*span));
        // The body of a `do ... while` is there twice.
        let mut copies = vcs.branches.iter().filter(|b| b.0 == *span && b.1 != *query);
        if !inside && smt.check(query, QUICK) == Answer::Unsat && copies.all(|b| smt.check(&b.1, QUICK) == Answer::Unsat) {
            report.dead.push(*span);
        }
    }
    let f = &prog.funcs[index];
    let samples = interp::samples(prog, index, 200);
    for (what, query) in &vcs.trivial {
        let differs = samples.iter().any(|args| {
            let value = |t: &Trivial| match t {
                Trivial::Const(n) => *n as Value,
                Trivial::Bool(b) => *b as Value,
                Trivial::Text(i) => *i as Value,
                Trivial::Param(p) => {
                    args[f.params.iter().position(|q| q == p).expect("a parameter")]
                }
            };
            let trivial: Vec<Value> = what.iter().map(value).collect();
            matches!(interp::run(prog, index, args, interp::QUICK), Ok(v) if v != trivial)
        });
        if differs && smt.check(query, QUICK) == Answer::Unsat {
            report.trivial.push(what.clone());
            // One example is enough for an object, which has a lot of them.
            if what.len() > 1 {
                break;
            }
        }
    }
}
