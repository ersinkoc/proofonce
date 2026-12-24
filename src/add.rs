//! Writes contracts for functions that have none.
//!
//! `requires` follows from the code: without it some step can fail. It is
//! written as is. What a function returns is another matter. The code only says
//! what it does, not what it should do, so facts about the result are written
//! as `draft` for somebody to confirm.

use crate::ast::*;
use crate::front::{self, Diag};
use crate::interp::{self, QUICK, Stop, Value};
use crate::needs::{Need, needs, show};
use crate::smt::{self, Answer, Smt};
use crate::suggest;
use crate::vc;
use crate::verify;
use std::time::{Duration, Instant};

/// Stands in for a contract while a function is being worked on.
const PLACEHOLDER: &str = "/*proofonce*/ensures(r => true);";
const NAMES: [&str; 5] = ["requires", "ensures", "draft", "invariant", "isInt"];
const MAX_DRAFTS: usize = 4;
/// For one function. Running out of it only means that nothing is written.
const BUDGET: Duration = Duration::from_secs(15);

#[derive(Debug, Default)]
pub struct Added {
    pub source: String,
    /// Function name and the lines written into it.
    pub done: Vec<(String, Vec<String>)>,
    /// Function name and why it was left alone.
    pub skipped: Vec<(String, String)>,
}

/// Fails only if the file cannot be verified for reasons that have nothing to
/// do with missing contracts.
pub fn add(src: &str, smt: &mut Smt) -> Result<Added, Vec<Diag>> {
    let outline = front::outline(src)?;
    let mut out = Added { source: src.to_string(), ..Added::default() };
    let mut open: Vec<String> =
        outline.functions.iter().filter(|f| !f.contracted).map(|f| f.name.clone()).collect();
    if open.is_empty() {
        return Ok(out);
    }
    let Some((at, before, after)) = import_edit(src, &outline) else {
        for name in open {
            out.skipped.push((name, "import `int` from \"proofonce\" and use it for whole numbers".into()));
        }
        return Ok(out);
    };
    let missing = |used: &dyn Fn(&str) -> bool| {
        let names: Vec<&str> = NAMES
            .into_iter()
            .filter(|n| !outline.names.iter().any(|m| m == n) && used(n))
            .collect();
        if names.is_empty() { String::new() } else { format!("{before}{}{after}", names.join(", ")) }
    };

    let mut edits: Vec<(u32, &str)> = outline
        .functions
        .iter()
        .filter(|f| !f.contracted)
        .map(|f| (f.body_start, PLACEHOLDER))
        .collect();
    let all_names = missing(&|_| true);
    edits.push((at, &all_names));
    edits.sort_by_key(|e| std::cmp::Reverse(e.0));
    let mut work = src.to_string();
    for (at, text) in edits {
        work.insert_str(at as usize, text);
    }

    while let Some(prog) = settle(&mut work, &mut open, &mut out.skipped)? {
        // Callees first, because callers need their `requires`.
        let index = |name: &String| prog.funcs.iter().position(|f| f.name == *name).expect("is open");
        let next = open
            .iter()
            .position(|n| !prog.funcs[index(n)].callees().iter().any(|&c| open.contains(&prog.funcs[c].name)))
            .expect("recursion was rejected");
        let name = open.remove(next);
        match contract(&work, &prog, index(&name), smt) {
            Ok((new, lines)) => {
                work = new;
                out.done.push((name, lines));
            }
            Err(why) => {
                work = without_placeholder(&work, &name);
                out.skipped.push((name, why));
            }
        }
    }

    let written = |n: &str| out.done.iter().flat_map(|d| &d.1).any(|l| l.contains(&format!("{n}(")));
    out.source = if all_names.is_empty() {
        work
    } else {
        work.replacen(&all_names, &missing(&written), 1)
    };
    let prog = front::parse(&out.source)?;
    for (name, _) in &out.done {
        let i = prog.funcs.iter().position(|f| f.name == *name).expect("was just written");
        assert!(verify::holds(&prog, i, smt), "the contract of {name} was proved a moment ago");
    }
    Ok(out)
}

/// Where new names go and the text around them.
fn import_edit(src: &str, o: &front::Outline) -> Option<(u32, String, String)> {
    if let Some(start) = o.import {
        let brace = src[start as usize..].find('{')? as u32;
        return Some((start + brace + 1, " ".into(), ",".into()));
    }
    // Only types are imported so far, and functions cannot join those.
    let (from, end) = o.runtime.as_ref()?;
    let end = *end as usize;
    let line = src[end..].find('\n').map_or(src.len(), |i| end + i);
    Some((line as u32, "\nimport { ".into(), format!(" }} from \"{from}\";")))
}

/// Gives up on functions that cannot be verified until the rest can.
fn settle(
    work: &mut String,
    open: &mut Vec<String>,
    skipped: &mut Vec<(String, String)>,
) -> Result<Option<Program>, Vec<Diag>> {
    loop {
        let diags = match front::parse(work) {
            Ok(p) => return Ok((!open.is_empty()).then_some(p)),
            Err(d) => d,
        };
        let outline = front::outline(work)?;
        let hit = diags.iter().find_map(|d| {
            let f = outline.functions.iter().find(|f| {
                f.span.contains_inclusive(d.span) || f.name_span == d.span
            })?;
            open.contains(&f.name).then(|| (f.name.clone(), d.msg.clone()))
        });
        let Some((name, why)) = hit else { return Err(diags) };
        *work = without_placeholder(work, &name);
        open.retain(|n| *n != name);
        skipped.push((name, why));
    }
}

fn without_placeholder(work: &str, name: &str) -> String {
    replace_placeholder(work, name, "")
}

fn replace_placeholder(work: &str, name: &str, text: &str) -> String {
    let outline = front::outline(work).expect("only contracts were added");
    let f = outline.functions.iter().find(|f| f.name == name).expect("is in the file");
    let at = f.body_start as usize;
    assert!(work[at..].starts_with(PLACEHOLDER));
    format!("{}{text}{}", &work[..at], &work[at + PLACEHOLDER.len()..])
}

/// The source with a proved contract for one function, and the lines of it.
fn contract(work: &str, prog: &Program, index: usize, smt: &mut Smt) -> Result<(String, Vec<String>), String> {
    let name = &prog.funcs[index].name;
    let deadline = Instant::now() + BUDGET;
    let requires = requires(prog, index, deadline, smt)?;
    let mut trial = prog.clone();
    trial.funcs[index].requires = requires.clone();

    let f = &prog.funcs[index];
    let mut lines: Vec<String> =
        requires.iter().map(|r| format!("requires({});", show(f, r))).collect();
    // Facts about the result may need invariants, which are found again below.
    let strong = suggest::with_strongest(&trial, index, smt);
    let drafts = drafts(&strong, index, deadline, smt);
    for keep in [drafts.len(), 0] {
        lines.truncate(requires.len());
        lines.extend(drafts[..keep].iter().cloned());
        if lines.is_empty() {
            break;
        }
        let text: String = lines.iter().map(|l| format!("\n  {l}")).collect();
        let new = replace_placeholder(work, name, &format!("{text}\n"));
        let p = front::parse(&new).expect("the contract uses parameters only");
        if verify::holds(&p, index, smt) {
            return Ok((new, lines));
        }
        let edits = suggest::suggest(&new, &p, index, smt);
        if !edits.is_empty() {
            lines.extend(edits.iter().map(|e| e.text.trim().to_string()));
            return Ok((suggest::apply(&new, &edits), lines));
        }
    }
    Err(if requires.is_empty() && verify::holds(prog, index, smt) {
        "it cannot fail, and nothing simple can be said about its result".into()
    } else {
        "a loop needs an invariant that was not found".into()
    })
}

/// Conditions on the parameters without which the function can fail.
fn requires(
    prog: &Program,
    index: usize,
    deadline: Instant,
    smt: &mut Smt,
) -> Result<Vec<Expr>, String> {
    let with = |requires: &[Expr]| {
        let mut p = prog.clone();
        p.funcs[index].requires = requires.to_vec();
        p
    };
    let samples = interp::samples(prog, index, 300);
    // Seeing a step fail is much cheaper than having the solver find out.
    let needs = needs(prog, index);
    let place = |fail: Fail, span: Span| needs.iter().position(|n| n.fail == fail && n.span == span);
    // The first step that fails: conditions for later ones may build on it.
    let failing = |p: &Program| {
        samples
            .iter()
            .filter_map(|a| match interp::run(p, index, a, QUICK) {
                Err(Stop::Fail(fail, span)) => Some((fail, span)),
                _ => None,
            })
            .min_by_key(|&(fail, span)| place(fail, span).unwrap_or(usize::MAX))
    };
    let fine = |requires: &[Expr], smt: &mut Smt| {
        let p = with(requires);
        // Loops may be fine as they are and only lack invariants.
        failing(&p).is_none()
            && Instant::now() < deadline
            && verify::holds(&suggest::with_strongest(&p, index, smt), index, smt)
    };
    if fine(&[], smt) {
        return Ok(vec![]);
    }
    let working: Vec<Vec<Value>> = interp::samples(prog, index, 1000)
        .into_iter()
        .filter(|a| interp::run(prog, index, a, QUICK).is_ok())
        .collect();
    let mut found: Vec<Expr> = vec![];
    // Where each condition comes from, to keep them in the order of the steps.
    let mut order: Vec<usize> = vec![];
    // A condition can make a later step safe, so look again after each one.
    let mut unknown = None;
    'search: loop {
        let p = with(&found);
        let seen = failing(&p);
        let p = if seen.is_some() { p } else { suggest::with_strongest(&p, index, smt) };
        for o in vc::generate(&p, index).obligations {
            if Instant::now() > deadline {
                return Err("finding its conditions takes too long".into());
            }
            let fails = match seen {
                Some(s) => s == (o.fail, o.span),
                None => smt.check(&o.query, smt::CANDIDATE) != Answer::Unsat,
            };
            if !fails {
                continue;
            }
            let at_step = |n: &Need| n.fail == o.fail && n.span == o.span;
            for (at, need) in needs.iter().enumerate().filter(|(_, n)| at_step(n)) {
                let Some(c) = choose(need, &working, |c| with(std::slice::from_ref(c)), index) else {
                    continue;
                };
                let text = show(&prog.funcs[index], &c);
                if !found.iter().any(|f| show(&prog.funcs[index], f) == text) {
                    let i = order.partition_point(|&o| o <= at);
                    order.insert(i, at);
                    found.insert(i, c);
                    continue 'search;
                }
            }
            unknown.get_or_insert(o.fail);
        }
        break;
    }
    if !fine(&found, smt) {
        return Err(match unknown {
            Some(Fail::MissingReturn) => "a path ends without returning a value".into(),
            Some(Fail::Overflow) => "a computed value can leave the safe range, and no condition on the parameters was found that prevents it".into(),
            _ => "it can fail, and no condition on the parameters was found that prevents it".into(),
        });
    }
    let mut i = 0;
    while i < found.len() {
        let removed = found.remove(i);
        if !fine(&found, smt) {
            found.insert(i, removed);
            i += 1;
        }
    }
    Ok(found)
}

/// The shorter form, unless it would forbid calls that work today. The longer
/// one can do that too, when a step is only reached under unknown conditions.
fn choose(
    need: &Need,
    working: &[Vec<Value>],
    with: impl Fn(&Expr) -> Program,
    index: usize,
) -> Option<Expr> {
    // With no working call to look at, nothing speaks for the shorter form.
    let plain = need.plain().filter(|_| !working.is_empty());
    [plain, need.guarded()].into_iter().flatten().find(|c| {
        let p = with(c);
        !working.iter().any(|a| interp::run(&p, index, a, QUICK) == Err(Stop::Precondition))
    })
}

#[derive(Clone, Copy)]
enum Operand {
    Const(i64),
    Param(usize),
}

/// Simple facts about the result that hold for every allowed call, strongest
/// first and without those that follow from the others.
fn drafts(prog: &Program, index: usize, deadline: Instant, smt: &mut Smt) -> Vec<String> {
    let f = &prog.funcs[index];
    let seen: Vec<(Vec<Value>, Value)> = interp::samples(prog, index, 500)
        .into_iter()
        .filter_map(|a| interp::run(prog, index, &a, QUICK).ok().map(|r| (a, r)))
        .collect();
    if f.ret != Ty::Int || seen.is_empty() {
        return vec![];
    }
    let mut operands: Vec<Operand> = (0..f.params.len())
        .filter(|&i| f.vars[f.params[i]].ty == Ty::Int)
        .map(Operand::Param)
        .collect();
    operands.push(Operand::Const(0));
    let mut constants = vec![];
    walk_stmts(&f.body, &mut |e| {
        if let Kind::Int(n) = e.kind
            && n != 0
            && !constants.contains(&n)
        {
            constants.push(n);
        }
    });
    operands.extend(constants.into_iter().take(6).map(Operand::Const));

    // The result as an extra parameter, to see what follows from what.
    let mut about = f.clone();
    let result = about.vars.len();
    about.vars.push(Var { name: String::new(), ty: Ty::Int });
    let fact = |op: Cmp, x: Operand| {
        let span = Span::default();
        let int = |kind| Box::new(Expr { kind, ty: Ty::Int, span });
        let x = int(match x {
            Operand::Const(n) => Kind::Int(n),
            Operand::Param(i) => Kind::Var(f.params[i]),
        });
        Expr { kind: Kind::Cmp(op, int(Kind::Var(result)), x), ty: Ty::Bool, span }
    };
    let mut kept: Vec<(Cmp, Operand)> = vec![];
    for op in [Cmp::Eq, Cmp::Gt, Cmp::Lt, Cmp::Ge, Cmp::Le] {
        for &x in &operands {
            let ok = seen.iter().all(|(args, r)| {
                let x = match x {
                    Operand::Const(n) => n as Value,
                    Operand::Param(i) => args[i],
                };
                op.holds(*r, x)
            });
            if !ok || Instant::now() > deadline {
                continue;
            }
            let mut p = prog.clone();
            p.funcs[index].vars = about.vars.clone();
            p.funcs[index].ensures = vec![Ensures { draft: true, result, pred: fact(op, x) }];
            let proved = vc::generate(&p, index)
                .obligations
                .iter()
                .filter(|o| o.fail == Fail::Ensures(0))
                .all(|o| smt.check(&o.query, smt::QUICK) == Answer::Unsat);
            if proved && !follows(&about, result, &kept, (op, x), &fact, smt) {
                kept.push((op, x));
            }
        }
    }
    // A weaker fact may have come before the one it follows from.
    let mut i = 0;
    while i < kept.len() {
        let fact_i = kept.remove(i);
        if !follows(&about, result, &kept, fact_i, &fact, smt) {
            kept.insert(i, fact_i);
            i += 1;
        }
    }
    kept.truncate(MAX_DRAFTS);
    let taken = |n: &str| f.params.iter().any(|&p| f.vars[p].name == n);
    let r = ["r", "result", "returned"].into_iter().find(|n| !taken(n)).unwrap_or("r_");
    kept.iter()
        .map(|(op, x)| {
            let x = match x {
                Operand::Const(n) => n.to_string(),
                Operand::Param(i) => f.vars[f.params[*i]].name.clone(),
            };
            format!("draft({r} => {r} {} {x});", op.text())
        })
        .collect()
}

fn follows(
    about: &Func,
    result: VarId,
    kept: &[(Cmp, Operand)],
    new: (Cmp, Operand),
    fact: &dyn Fn(Cmp, Operand) -> Expr,
    smt: &mut Smt,
) -> bool {
    let mut f = about.clone();
    f.params.push(result);
    f.requires.extend(kept.iter().map(|&(op, x)| fact(op, x)));
    let span = Span::default();
    f.body = vec![Stmt::Return(Expr { kind: Kind::Var(result), ty: Ty::Int, span })];
    // The fact is about the parameter, so the result needs a variable of its own.
    f.vars.push(Var { name: String::new(), ty: Ty::Int });
    let unused = f.vars.len() - 1;
    f.ensures = vec![Ensures { draft: false, result: unused, pred: fact(new.0, new.1) }];
    let p = Program { funcs: vec![f], ..Program::default() };
    verify::holds(&p, 0, smt)
}
