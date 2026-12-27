//! Looks for loop invariants that complete a proof.
//!
//! Simple candidates are added to every loop, those that turn out wrong are
//! dropped until the rest prove each other, and then everything unnecessary is
//! removed. The result becomes part of the source or is shown, but never used
//! silently: an invariant that nobody can see in the code would make a later
//! failure impossible to understand.

use crate::ast::*;
use crate::found;
use crate::needs;
use crate::interp::{self, QUICK, Stop};
use crate::repair::Edit;
use crate::smt::{self, Answer, Smt};
use crate::vc;
use crate::verify;
use std::collections::HashMap;
use std::time::{Duration, Instant};

/// Safety net; the limits on candidates and solver work are what normally ends
/// the search.
const BUDGET: Duration = Duration::from_secs(20);
const PER_LOOP: usize = 80;

struct Candidate {
    /// Which loop of the function, outer loops first.
    place: usize,
    expr: Expr,
    text: String,
}

/// Edits that add invariants, and possibly their import, and with which the
/// function is proved.
pub fn suggest(src: &str, prog: &Program, index: usize, smt: &mut Smt) -> Vec<Edit> {
    let deadline = Instant::now() + BUDGET;
    let mut found = strongest(prog, index, deadline, smt);
    if found.is_empty() || !verify::holds(&with(prog, index, &found), index, smt) {
        return vec![];
    }

    // Large pieces first, and the least telling candidates before the others.
    let mut size = found.len().div_ceil(2);
    loop {
        let mut end = found.len();
        while end > 0 && Instant::now() < deadline {
            let start = end.saturating_sub(size);
            let removed: Vec<_> = found.drain(start..end).collect();
            if !verify::holds(&with(prog, index, &found), index, smt) {
                found.splice(start..start, removed);
            }
            end = start;
        }
        if size == 1 {
            break;
        }
        size = size.div_ceil(2);
    }
    // The same fact about nested loops holds itself up: neither copy can go alone.
    let mut texts: Vec<String> = found.iter().rev().map(|c| c.text.clone()).collect();
    texts.dedup();
    for text in texts {
        if Instant::now() > deadline {
            break;
        }
        let (same, rest): (Vec<_>, Vec<_>) = found.into_iter().partition(|c| c.text == text);
        found = rest;
        if !verify::holds(&with(prog, index, &found), index, smt) {
            found.extend(same);
        }
    }
    found.sort_by_key(|c| std::cmp::Reverse(c.expr.span.start));

    // What counts is the program the user would get, so prove exactly that.
    let edits = edits(src, prog, index, &found);
    let ok = prog.parse_again(&apply(src, &edits)).is_ok_and(|p| verify::holds(&p, index, smt));
    if ok { edits } else { vec![] }
}

/// The program with every simple invariant that holds in this function.
pub fn with_strongest(prog: &Program, index: usize, smt: &mut Smt) -> Program {
    let found = strongest(prog, index, Instant::now() + BUDGET, smt);
    with(prog, index, &found)
}

fn strongest(prog: &Program, index: usize, deadline: Instant, smt: &mut Smt) -> Vec<Candidate> {
    let mut found = candidates(&prog.funcs[index]);
    if found.is_empty() {
        return found;
    }
    drop_refuted(prog, index, &mut found);
    loop {
        let trial = with(prog, index, &found);
        let failed: Vec<Span> = vc::generate(&trial, index)
            .obligations
            .iter()
            .filter(|o| matches!(o.fail, Fail::InvariantInit | Fail::InvariantStep))
            .filter(|o| found.iter().any(|c| c.expr.span == o.span))
            .filter(|o| smt.check(&o.query, smt::QUICK) != Answer::Unsat)
            .map(|o| o.span)
            .collect();
        if failed.is_empty() {
            return found;
        }
        // The others were proved with these assumed, so they need another look.
        found.retain(|c| !failed.contains(&c.expr.span));
        if Instant::now() > deadline {
            return vec![];
        }
    }
}

/// Applies edits that are sorted by position.
pub fn apply(src: &str, edits: &[Edit]) -> String {
    edits.iter().rev().fold(src.to_string(), |s, e| e.apply(&s))
}

fn edits(src: &str, prog: &Program, index: usize, found: &[Candidate]) -> Vec<Edit> {
    let mut out = vec![];
    if let Some((names, start)) = &prog.import
        && !names.iter().any(|n| n == "invariant")
        && let Some(brace) = src[*start as usize..].find('{')
    {
        let at = start + brace as u32 + 1;
        out.push(Edit { span: Span::new(at, at), text: " invariant,".into() });
    }
    let mut closing = vec![];
    let mut place = 0;
    each_loop(&mut prog.funcs[index].body.clone(), &mut vec![], &mut |w, _| {
        let mut open = false;
        for c in found.iter().filter(|c| c.place == place) {
            let (at, first) = match (w.annotations_end, w.bare) {
                (Some(end), _) => (end, "\n    "),
                (None, body) => (body.expect("no others are looked at").start, if open { "" } else { "{ " }),
            };
            open = true;
            let last = if w.annotations_end.is_some() { "" } else { " " };
            out.push(Edit { span: Span::new(at, at), text: format!("{first}invariant(() => {});{last}", c.text) });
        }
        if let (true, None, Some(body)) = (open, w.annotations_end, w.bare) {
            closing.push(Edit { span: Span::new(body.end, body.end), text: " }".into() });
        }
        place += 1;
    });
    out.extend(closing);
    // Those at one place stay in this order.
    out.sort_by_key(|e| e.span.start);
    out
}

fn with(prog: &Program, index: usize, extra: &[Candidate]) -> Program {
    let mut prog = prog.clone();
    let mut place = 0;
    each_loop(&mut prog.funcs[index].body, &mut vec![], &mut |w, _| {
        w.invariants.extend(extra.iter().filter(|c| c.place == place).map(|c| c.expr.clone()));
        place += 1;
    });
    prog
}

/// Running the function is the cheapest way to get rid of wrong guesses.
fn drop_refuted(prog: &Program, index: usize, found: &mut Vec<Candidate>) {
    let mut trial = with(prog, index, found);
    for args in interp::samples(prog, index, 200) {
        while let Err(Stop::Fail(Fail::InvariantInit | Fail::InvariantStep, span)) =
            interp::run(&trial, index, &args, QUICK)
        {
            let before = found.len();
            found.retain(|c| c.expr.span != span);
            if found.len() == before {
                break;
            }
            trial = with(prog, index, found);
        }
    }
}

/// Calls `f` for every loop, outer loops first, with the variables that exist
/// where the loop starts.
fn each_loop(
    stmts: &mut [Stmt],
    visible: &mut Vec<VarId>,
    f: &mut dyn FnMut(&mut While, &[VarId]),
) {
    let outside = visible.len();
    for s in stmts {
        match s {
            Stmt::Set(v, _) => {
                if !visible.contains(v) {
                    visible.push(*v);
                }
            }
            Stmt::Call(all, _) => {
                for v in all {
                    if !visible.contains(v) {
                        visible.push(*v);
                    }
                }
            }
            Stmt::Map(_) | Stmt::Join(_) => {}
            Stmt::If(_, then, other, _) => {
                each_loop(then, visible, f);
                each_loop(other.as_deref_mut().unwrap_or_default(), visible, f);
            }
            Stmt::Block(b) => each_loop(b, visible, f),
            Stmt::While(w) => {
                f(w, visible);
                each_loop(&mut w.body, visible, f);
            }
            Stmt::Return(..) | Stmt::Throw(_) | Stmt::Assert(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    visible.truncate(outside);
}

/// Variables that are the whole result somewhere.
fn returned_variables(stmts: &[Stmt], out: &mut Vec<VarId>) {
    for s in stmts {
        match s {
            Stmt::Return(all, _) => {
                if let [Expr { kind: Kind::Var(v), .. }] = all.as_slice()
                    && !out.contains(v)
                {
                    out.push(*v);
                }
            }
            Stmt::Block(b) => returned_variables(b, out),
            Stmt::If(_, then, other, _) => {
                returned_variables(then, out);
                returned_variables(other.as_deref().unwrap_or_default(), out);
            }
            Stmt::While(w) => returned_variables(&w.body, out),
            _ => {}
        }
    }
}

/// See [`needs::show`], which cannot write questions about lists.
fn can_be_written(e: &Expr) -> bool {
    let mut ok = true;
    e.walk(&mut |e| {
        let no = matches!(e.kind, Kind::At(..) | Kind::Item(..) | Kind::Upto(..) | Kind::Letter(Outside::Fails, ..) | Kind::Call(..) | Kind::Pick(..));
        ok &= !no && e.kind.goes_through().is_none();
    });
    ok
}

fn candidates(func: &Func) -> Vec<Candidate> {
    let mut constants = vec![];
    let mut note = |e: &Expr| {
        if let Kind::Int(n) = e.kind
            && n != 0
            && !constants.contains(&n)
            && constants.len() < 6
        {
            constants.push(n);
        }
    };
    func.ensures.iter().for_each(|e| e.pred.walk(&mut note));
    func.requires.iter().chain(&func.throws).for_each(|r| r.walk(&mut note));
    walk_stmts(&func.body, &mut note);

    let mut returned = vec![];
    returned_variables(&func.body, &mut returned);

    let mut out: Vec<Candidate> = vec![];
    let mut place = 0;
    each_loop(&mut func.body.clone(), &mut func.params.clone(), &mut |w, visible| {
        let changed = w.changed();
        // Of two variables with one name only the inner one can be written, and
        // names with spaces are not in the source at all.
        let ints: Vec<VarId> = visible
            .iter()
            .enumerate()
            .filter(|(i, v)| {
                let var = &func.vars[**v];
                var.ty == Ty::Int
                    && !var.name.contains(' ')
                    && !visible[i + 1..].iter().any(|u| func.vars[*u].name == var.name)
            })
            .map(|(_, v)| *v)
            .collect();
        if w.annotations_end.is_none() && w.bare.is_none() {
            place += 1;
            return;
        }
        let (moving, still): (Vec<_>, Vec<_>) = ints.iter().partition(|v| changed.contains(v));
        let first = out.len();
        let mut add = |op: Cmp, v: VarId, kind: Kind, text: String| {
            if out.len() - first == PER_LOOP {
                return;
            }
            // Beyond the end of any file, to tell candidates from real code.
            let at = u32::MAX - out.len() as u32;
            let span = Span::new(at, at);
            let int = |kind| Box::new(Expr { kind, ty: Ty::Int, span });
            let kind = Kind::Cmp(op, int(Kind::Var(v)), int(kind));
            let text = format!("{} {} {text}", crate::ast::in_source(&func.vars[v].name), op.text());
            out.push(Candidate { place, expr: Expr { kind, ty: Ty::Bool, span }, text });
        };
        // Roughly from the most to the least telling.
        for (i, &v) in moving.iter().enumerate() {
            for &u in &moving[i + 1..] {
                add(Cmp::Eq, v, Kind::Var(u), crate::ast::in_source(&func.vars[u].name));
            }
        }
        for &v in &moving {
            add(Cmp::Ge, v, Kind::Int(0), "0".into());
            for &u in moving.iter().filter(|u| **u != v) {
                add(Cmp::Le, v, Kind::Var(u), crate::ast::in_source(&func.vars[u].name));
            }
        }
        for &v in &moving {
            for &u in &still {
                for op in [Cmp::Eq, Cmp::Le, Cmp::Ge, Cmp::Lt, Cmp::Gt] {
                    add(op, v, Kind::Var(u), crate::ast::in_source(&func.vars[u].name));
                }
            }
        }
        for &v in &moving {
            add(Cmp::Le, v, Kind::Int(0), "0".into());
            for &n in &constants {
                add(Cmp::Le, v, Kind::Int(n), n.to_string());
                add(Cmp::Ge, v, Kind::Int(n), n.to_string());
            }
        }
        // Last, so that they are only kept if the simple ones do not do.
        for v in &returned {
            let name = &func.vars[*v].name;
            let hidden = visible.iter().rev().find(|u| func.vars[**u].name == *name) != Some(v);
            if !changed.contains(v) || !visible.contains(v) || hidden || name.contains(' ') {
                continue;
            }
            // What is promised about the result may hold in every round already.
            for e in func.ensures.iter().filter(|e| e.result.len() == 1 && can_be_written(&e.pred)) {
                let at = u32::MAX - out.len() as u32;
                let mut expr = found::placed(&e.pred, Span::new(at, at));
                let now = Expr { kind: Kind::Var(*v), ty: func.vars[*v].ty, span: expr.span };
                found::put_in(&mut expr, &HashMap::from([(e.result[0], now)]), &mut HashMap::new(), &mut |v| v);
                let text = needs::show(func, &expr);
                out.push(Candidate { place, expr, text });
            }
        }
        place += 1;
    });
    out
}
