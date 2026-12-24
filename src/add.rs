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
/// `int` in place of a `number` that may have to come back.
const CONVERTED: &str = "int/*proofonce*/";
/// The same in an object type or type alias, which functions share.
const CONVERTED_TYPE: &str = "int/*proofonce:type*/";
/// Names a contract can need, as they are imported.
const NAMES: [(&str, &str); 6] = [
    ("int", "type int"),
    ("requires", "requires"),
    ("ensures", "ensures"),
    ("draft", "draft"),
    ("invariant", "invariant"),
    ("isInt", "isInt"),
];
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
    /// Those of them that `--int` would handle, if their numbers are whole.
    pub unclear: Vec<String>,
}

#[derive(Clone, Copy)]
pub struct Options<'a> {
    /// The user says that the numbers in this file are whole.
    pub int: bool,
    /// Where to import from if the file does not import the library yet.
    pub library: &'a str,
}

/// Fails only if the file cannot be verified for reasons that have nothing to
/// do with missing contracts.
pub fn add(src: &str, options: Options, smt: &mut Smt) -> Result<Added, Vec<Diag>> {
    let outline = front::outline(src)?;
    let mut out = Added { source: src.to_string(), ..Added::default() };
    // See what would happen, but do not act on it.
    let (_, all, skipped) = prepare(src, &outline, options.library, &|_| true, true)?;
    // Some functions do not say `number` themselves, but read such a field.
    let via_types: Vec<String> = if outline.type_numbers.is_empty() {
        vec![]
    } else {
        let without = prepare(src, &outline, options.library, &|_| true, false)?.1;
        all.iter().filter(|n| !without.contains(n)).cloned().collect()
    };
    let numeric = |name: &str| {
        via_types.iter().any(|n| n == name)
            || outline.functions.iter().any(|f| f.name == name && !f.numbers.is_empty())
    };
    if !options.int {
        out.skipped.extend(skipped.into_iter().filter(|s| numeric(&s.0)));
        for name in all.into_iter().filter(|n| numeric(n)) {
            let why = "it uses `number`, with no trace of fractions";
            out.skipped.push((name.clone(), why.into()));
            out.unclear.push(name);
        }
    }
    let wanted = |f: &front::Shape| options.int || !numeric(&f.name);
    let (mut work, mut open, skipped) = prepare(src, &outline, options.library, &wanted, options.int)?;
    out.skipped.extend(skipped);
    let import = import_text(src, &outline, options.library, &|_| true);

    while let Some(prog) = settle(&mut work, &mut open, &mut out.skipped)? {
        // Callees first, because callers need their `requires`.
        let index = |name: &String| prog.funcs.iter().position(|f| f.name == *name).expect("is open");
        let next = open
            .iter()
            .position(|n| !prog.funcs[index(n)].callees().iter().any(|&c| open.contains(&prog.funcs[c].name)))
            .expect("recursion was rejected");
        let name = open.remove(next);
        let i = index(&name);
        let result = contract(&work, &prog, i, smt).or_else(|e| match (e, guard(&prog, i)) {
            // The guard is a contract too, and callers need one.
            (Failure::NothingToSay, Some(g)) if numeric(&name) => {
                Ok((replace_placeholder(&work, &name, &format!("\n  {g}\n")), vec![g]))
            }
            (e, _) => Err(e),
        });
        match result {
            Ok((new, lines)) => {
                work = in_function(&new, &name, |f| f.replace(CONVERTED, "int"));
                out.done.push((name, lines));
            }
            Err(why) => {
                work = give_up(&work, &name);
                out.skipped.push((name, why.text().into()));
            }
        }
    }

    // What is left are the fields of object types. Those that no contract needs
    // stay as they were.
    let mut int_field = false;
    while let Some(at) = work.find(CONVERTED_TYPE) {
        let with = |ty: &str| format!("{}{ty}{}", &work[..at], &work[at + CONVERTED_TYPE.len()..]);
        let before = with("number");
        work = if front::parse(&before).is_ok() {
            before
        } else {
            int_field = true;
            with("int")
        };
    }

    // Only now is it known which callers are verified. A stronger condition on
    // the parameters cannot make a proof fail, and verified callers meet it.
    let (mut now, prog) = (front::outline(&work)?, front::parse(&work)?);
    for (name, lines) in out.done.iter_mut().filter(|d| numeric(&d.0)) {
        let i = prog.funcs.iter().position(|f| f.name == *name).expect("was just written");
        let Some(g) = guard(&prog, i).filter(|g| !lines.contains(g)) else { continue };
        if now.open_to_unverified_code(name) {
            let shape = now.functions.iter().find(|f| f.name == *name).expect("was just written");
            work.insert_str(shape.body_start as usize, &format!("\n  {g}"));
            lines.insert(0, g);
            now = front::outline(&work)?;
        }
    }

    let used = |n: &str| match n {
        "int" => int_field || out.done.iter().any(|d| numeric(&d.0)),
        n => out.done.iter().flat_map(|d| &d.1).any(|l| l.contains(&format!("{n}("))),
    };
    out.source = match import {
        Some(all) => {
            let needed = import_text(src, &outline, options.library, &used).unwrap_or_default();
            work.replacen(&all, &needed, 1)
        }
        None => work,
    };
    let prog = front::parse(&out.source)?;
    for (name, _) in &out.done {
        let i = prog.funcs.iter().position(|f| f.name == *name).expect("was just written");
        assert!(verify::holds(&prog, i, smt), "the contract of {name} was proved a moment ago");
    }
    Ok(out)
}

/// Stops a value that is not a whole number at the border.
fn guard(prog: &Program, index: usize) -> Option<String> {
    let ints = prog.int_params(index);
    (!ints.is_empty()).then(|| format!("requires(isInt({}));", ints.join(", ")))
}

type Skipped = Vec<(String, String)>;

/// The source with every name imported and a placeholder in the functions to
/// work on, those functions, and the ones that cannot be handled. With `types`,
/// fields of object types are converted as well.
fn prepare(
    src: &str,
    outline: &front::Outline,
    library: &str,
    wanted: &dyn Fn(&front::Shape) -> bool,
    types: bool,
) -> Result<(String, Vec<String>, Skipped), Vec<Diag>> {
    let (mut open, mut skipped) = (vec![], vec![]);
    let import = import_text(src, outline, library, &|_| true);
    let mut edits: Vec<(Span, &str)> = vec![];
    if let Some(text) = &import {
        let at = import_place(src, outline).0;
        edits.push((Span::new(at, at), text));
    }
    for f in outline.functions.iter().filter(|f| !f.contracted && wanted(f)) {
        let fraction = outline.fractions.iter().find(|c| c.0 == f.name).filter(|_| !f.numbers.is_empty());
        if let Some((name, value)) = fraction {
            skipped.push((name.clone(), format!("this file calls it with {value}, which is not whole")));
            continue;
        }
        open.push(f.name.clone());
        edits.push((Span::new(f.body_start, f.body_start), PLACEHOLDER));
        edits.extend(f.numbers.iter().map(|n| (*n, CONVERTED)));
    }
    if types {
        edits.extend(outline.type_numbers.iter().map(|n| (*n, CONVERTED_TYPE)));
    }
    edits.sort_by_key(|e| std::cmp::Reverse(e.0.start));
    let mut work = src.to_string();
    for (span, text) in edits {
        work.replace_range(span.start as usize..span.end as usize, text);
    }
    settle(&mut work, &mut open, &mut skipped)?;
    for (name, why) in skipped.iter_mut().filter(|s| s.1.starts_with("`number` may be fractional")) {
        if let Some((_, value)) = outline.fractions.iter().find(|f| f.0 == *name) {
            why.push_str(&format!("; this file calls it with {value}"));
        } else if let Some((field, value)) = outline.fraction_fields.iter().find(|f| why.ends_with(&format!("the field `{}`", f.0))) {
            why.push_str(&format!("; this file sets `{field}` to {value}"));
        }
    }
    Ok((work, open, skipped))
}

/// Where missing names are imported, and the text around them.
fn import_place(src: &str, o: &front::Outline) -> (u32, &'static str, &'static str) {
    if let Some(start) = o.import
        && let Some(brace) = src[start as usize..].find('{')
    {
        return (start + brace as u32 + 1, " ", ",");
    }
    if let Some((_, end)) = o.runtime {
        // Only types are imported so far, and functions cannot join those.
        let line = src[end as usize..].find('\n').map_or(src.len() as u32, |i| end + i as u32);
        return (line, "\nimport { ", "");
    }
    (o.top.0, "import { ", if o.top.1 { "\n" } else { "\n\n" })
}

/// The text that imports the names that are used and missing, if any.
fn import_text(
    src: &str,
    o: &front::Outline,
    library: &str,
    used: &dyn Fn(&str) -> bool,
) -> Option<String> {
    let names: Vec<&str> = NAMES
        .into_iter()
        .filter(|(n, _)| !o.names.iter().any(|m| m == n) && used(n))
        .map(|(_, text)| text)
        .collect();
    if names.is_empty() {
        return None;
    }
    let (_, before, after) = import_place(src, o);
    let from = if o.import.is_some() {
        String::new()
    } else {
        format!(" }} from \"{}\";", o.runtime.as_ref().map_or(library, |r| &r.0))
    };
    Some(format!("{before}{}{from}{after}", names.join(", ")))
}

/// Gives up on functions that cannot be verified until the rest can.
fn settle(
    work: &mut String,
    open: &mut Vec<String>,
    skipped: &mut Skipped,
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
        *work = give_up(work, &name);
        open.retain(|n| *n != name);
        skipped.push((name, why));
    }
}

/// Puts a function back as it was.
fn give_up(work: &str, name: &str) -> String {
    in_function(work, name, |f| f.replacen(PLACEHOLDER, "", 1).replace(CONVERTED, "number"))
}

fn in_function(work: &str, name: &str, change: impl Fn(&str) -> String) -> String {
    let outline = front::outline(work).expect("only contracts were added");
    let f = outline.functions.iter().find(|f| f.name == name).expect("is in the file");
    let (a, b) = (f.span.start as usize, f.span.end as usize);
    format!("{}{}{}", &work[..a], change(&work[a..b]), &work[b..])
}

fn replace_placeholder(work: &str, name: &str, text: &str) -> String {
    in_function(work, name, |f| f.replacen(PLACEHOLDER, text, 1))
}

enum Failure {
    /// It cannot fail, and there is no simple fact about its result.
    NothingToSay,
    Other(&'static str),
}

impl Failure {
    fn text(&self) -> &'static str {
        match self {
            Failure::NothingToSay => "it cannot fail, and nothing simple can be said about its result",
            Failure::Other(why) => why,
        }
    }
}

/// The source with a proved contract for one function, and the lines of it.
fn contract(work: &str, prog: &Program, index: usize, smt: &mut Smt) -> Result<(String, Vec<String>), Failure> {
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
        Failure::NothingToSay
    } else {
        Failure::Other("a loop needs an invariant that was not found")
    })
}

/// Conditions on the parameters without which the function can fail.
fn requires(
    prog: &Program,
    index: usize,
    deadline: Instant,
    smt: &mut Smt,
) -> Result<Vec<Expr>, Failure> {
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
                return Err(Failure::Other("finding its conditions takes too long"));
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
        return Err(Failure::Other(match unknown {
            Some(Fail::MissingReturn) => "a path ends without returning a value",
            Some(Fail::Overflow) => "a computed value can leave the safe range, and no condition on the parameters was found that prevents it",
            _ => "it can fail, and no condition on the parameters was found that prevents it",
        }));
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
    let relevant = prog.relevant_params(index);
    let mut operands: Vec<Operand> = (0..f.params.len())
        .filter(|&i| relevant[i] && f.vars[f.params[i]].ty == Ty::Int)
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
    let taken = |n: &str| f.objects.iter().any(|o| o == n) || f.params.iter().any(|&p| f.vars[p].name == n);
    let names = ["r", "result", "returned"].map(String::from).into_iter();
    let r = names.chain((1..).map(|i| format!("r{i}"))).find(|n| !taken(n)).expect("there is no end of names");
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
