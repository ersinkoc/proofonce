//! Whether two versions of a function do the same, without any contract.

use crate::add;
use crate::ast::*;
use crate::front::Diag;
use crate::inline::inlined;
use crate::interp::{self, Stop, Value};
use crate::smt::{Answer, FULL, Smt};
use crate::suggest;
use crate::types::Files;
use crate::vc;
use std::path::Path;
use std::time::{Duration, Instant};

/// How many inputs are tried from each version.
const SAMPLES: usize = 2000;
/// The time for the proof of one function.
const BUDGET: Duration = Duration::from_secs(10);

/// One of the versions of a file.
pub struct Version<'a> {
    pub path: &'a Path,
    pub text: &'a str,
    /// What this version finds around it.
    pub files: Files,
}

impl<'a> Version<'a> {
    /// Among the files on the disk.
    pub fn new(path: &'a Path, text: &'a str) -> Version<'a> {
        Version { path, text, files: Files::around(path) }
    }
}

pub struct Compared {
    pub old: Program,
    pub new: Program,
    /// In the order of the newer file.
    pub functions: Vec<Function>,
    /// Functions that only the older or the newer version has.
    pub gone: Vec<String>,
    pub added: Vec<String>,
}

pub struct Function {
    pub name: String,
    pub outcome: Outcome,
    /// Whether `number` was taken for whole numbers.
    pub whole: bool,
    /// An input that was left out, and why: the older version fails for it in a
    /// way that says nothing about JavaScript.
    pub left_out: Option<(Vec<Value>, Fail)>,
    /// Set if there may be such inputs, but none was found.
    pub may_leave_out: Option<Fail>,
    /// Whether something is or may be left out for another reason than large numbers.
    pub gaps: bool,
    /// The place among the parameters of the older version, for each of the newer one.
    pub from: Vec<usize>,
    /// Whether any of them throws. What is thrown is not compared.
    pub throws: bool,
}

pub enum Outcome {
    /// Proved for all inputs that were not left out.
    Same,
    /// Nothing changed that means anything, also not in what it calls.
    Unchanged,
    /// The arguments, in the order of the newer version, and what both do.
    Different { args: Vec<Value>, before: End, now: End },
    /// So many inputs were tried, and all of them gave the same.
    Open(usize),
    /// Why they could not be compared.
    Refused(String),
}

/// What a call comes to.
#[derive(Clone, Debug, PartialEq)]
pub enum End {
    Returns(Vec<Value>),
    Throws,
    /// It leaves what is known here.
    Fails(Fail),
}

pub fn same(old: Version, new: Version, smt: &mut Smt) -> Result<Compared, (bool, Vec<Diag>)> {
    some(old, new, &|_| true, smt)
}

/// Compares only the functions with these names.
pub fn some(old: Version, new: Version, wanted: &dyn Fn(&str) -> bool, smt: &mut Smt) -> Result<Compared, (bool, Vec<Diag>)> {
    let open = |v: &Version| add::opened_in(v.text, v.path, &v.files).map(|o| (o, v.files.clone()));
    let (a, files_a) = open(&old).map_err(|d| (false, d))?;
    let (b, files_b) = open(&new).map_err(|d| (true, d))?;
    let empty = Program::default();
    let first = empty.parse_beside(&a.source, &files_a).map_err(|d| (false, d))?;
    let mut b_prog = first.parse_beside(&b.source, &files_b).map_err(|d| (true, d))?;
    let mut a_prog = b_prog.parse_beside(&a.source, &files_a).map_err(|d| (false, d))?;
    assert_eq!(a_prog.texts, b_prog.texts, "the second one knows all texts already");
    // Texts mean the same in both.
    let measured = a_prog.measures() || b_prog.measures();
    (a_prog.measured, b_prog.measured) = (measured, measured);
    let mut out = Compared { old: a_prog, new: b_prog, functions: vec![], gone: vec![], added: vec![] };
    for name in &a.names {
        if !b.names.contains(name) {
            out.gone.push(name.clone());
        }
    }
    for name in &b.names {
        if !a.names.contains(name) {
            out.added.push(name.clone());
            continue;
        }
        if !wanted(name) {
            continue;
        }
        let whole = [(&a, &out.old), (&b, &out.new)].iter().any(|(o, p)| reached(p, name).iter().any(|f| o.converted.contains(f)));
        let why = |o: &add::Opened, which: &str| o.skipped.iter().find(|s| s.0 == *name).map(|s| format!("{which}: {}", s.1));
        let mut f = Function { name: name.clone(), outcome: Outcome::Open(0), whole, left_out: None, may_leave_out: None, gaps: false, from: vec![], throws: false };
        match why(&b, "now").or_else(|| why(&a, "before")) {
            Some(why) => f.outcome = Outcome::Refused(why),
            None => compare(&out.old, &out.new, &mut f, smt),
        }
        out.functions.push(f);
    }
    Ok(out)
}

fn compare(old: &Program, new: &Program, f: &mut Function, smt: &mut Smt) {
    let find = |p: &Program| p.funcs[..p.own].iter().position(|g| g.name == f.name);
    let (Some(i), Some(j)) = (find(old), find(new)) else {
        f.outcome = Outcome::Refused("it is not a function that can be verified".into());
        return;
    };
    let (a, b) = (&old.funcs[i], &new.funcs[j]);
    if a.takes == b.takes && a.defaults == b.defaults && meaning(old, i) == meaning(new, j) {
        f.from = (0..b.params.len()).collect();
        f.outcome = Outcome::Unchanged;
        return;
    }
    let from = match fits(a, b) {
        Ok(from) => from,
        Err(why) => {
            f.outcome = Outcome::Refused(why);
            return;
        }
    };
    f.from = from.clone();
    let mut types = bare(new, j);
    types.funcs[j].requires.truncate(b.given);
    types.funcs[j].body.clear();
    let open = |p: Program, n: usize, which: &str| inlined(&p, n).map_err(|why| format!("{which}: {why}"));
    let (before, now) = match (open(bare(old, i), i, "before"), open(bare(new, j), j, "now")) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(why), _) | (_, Err(why)) => {
            f.outcome = Outcome::Refused(why);
            return;
        }
    };
    let pair = Pair { old: running(&before, i), new: running(&now, j), types, i, j, from };
    // Also inputs that `requires` refuses.
    let open = |p: &Program, n: usize| {
        let mut p = p.clone();
        let given = p.funcs[n].given;
        p.funcs[n].requires.truncate(given);
        interp::samples(&p, n, SAMPLES)
    };
    let mut inputs = interp::samples(&now, j, SAMPLES);
    inputs.extend(open(&now, j));
    inputs.extend(interp::samples(&before, i, SAMPLES).into_iter().chain(open(&before, i)).map(|a| pair.from.iter().map(|&n| a[n]).collect()));
    let mut tried = 0;
    for args in inputs {
        match pair.run(&args, interp::QUICK) {
            Ran::Same(end) => {
                tried += 1;
                f.throws |= end == End::Throws;
            }
            Ran::Out(fail) => {
                f.gaps |= !size(fail);
                f.left_out.get_or_insert((args, fail));
            }
            Ran::Unclear => {}
            Ran::Different(..) => {
                f.outcome = pair.different(args);
                return;
            }
        }
    }
    f.outcome = Outcome::Open(tried);
    let deadline = Instant::now() + BUDGET;
    // Invariants for loops that need some; they are proved below.
    let (a, b) = (suggest::with_strongest(&before, i, smt), suggest::with_strongest(&now, j, smt));
    let (vcs, limited) = vc::compare((&a, i), (&b, j), &pair.from);
    // Without any input it would be the same as everything.
    if smt.check(&vcs.feasible, FULL) != Answer::Sat {
        return;
    }
    let names: Vec<_> = vcs.params.iter().cloned().zip(new.funcs[j].params.iter().map(|&p| new.funcs[j].vars[p].ty)).collect();
    let mut all = true;
    for o in &vcs.obligations {
        if Instant::now() > deadline {
            all = false;
            break;
        }
        match smt.check(&o.query, FULL) {
            Answer::Unsat => {}
            Answer::Sat => {
                all = false;
                if let Some(args) = smt.model(&o.query, &names)
                    && let Ran::Different(..) = pair.run(&args, interp::PATIENT)
                {
                    f.outcome = pair.different(args);
                    return;
                }
            }
            Answer::Unknown => all = false,
        }
    }
    if !all {
        if before.funcs[i].has_real() || now.funcs[j].has_real() {
            let samples = interp::samples(&now, j, SAMPLES);
            if let Some(args) = interp::nearby(&now, j, &samples, &mut |a| matches!(pair.run(a, interp::QUICK), Ran::Different(..))) {
                f.outcome = pair.different(args);
            }
        }
        return;
    }
    f.outcome = Outcome::Same;
    f.gaps = f.gaps || limited.iter().any(|o| !size(o.fail) && (Instant::now() > deadline || smt.check(&o.query, FULL) != Answer::Unsat));
    // Whether that is about every input.
    for o in &limited {
        if f.left_out.is_some() {
            return;
        }
        let answer = if Instant::now() > deadline { Answer::Unknown } else { smt.check(&o.query, FULL) };
        if answer == Answer::Unsat {
            continue;
        }
        f.may_leave_out.get_or_insert(o.fail);
        if answer == Answer::Sat
            && let Some(args) = smt.model(&o.query, &names)
            && let Ran::Out(fail) = pair.run(&args, interp::PATIENT)
        {
            f.left_out = Some((args, fail));
        }
    }
}

/// Whether only numbers that are too large to be exact lead to this.
fn size(fail: Fail) -> bool {
    matches!(fail, Fail::Overflow | Fail::Round)
}

/// The program where the `requires` of this function are code that throws, as they are
/// when it runs. What the types say stays.
fn running(prog: &Program, index: usize) -> Program {
    let mut p = prog.clone();
    let f = &mut p.funcs[index];
    let checks = f.requires.split_off(f.given).into_iter().map(|r| {
        let span = r.span;
        let not = Expr { kind: Kind::Not(Box::new(r)), ty: Ty::Bool, span };
        Stmt::If(not, vec![Stmt::Throw(span)], None, span)
    });
    f.body.splice(0..0, checks);
    p
}

/// The names of this function and of all that it calls.
fn reached(prog: &Program, name: &str) -> Vec<String> {
    let mut all: Vec<usize> = prog.funcs[..prog.own].iter().position(|f| f.name == name).into_iter().collect();
    let mut n = 0;
    while n < all.len() {
        for c in prog.funcs[all[n]].callees() {
            if !all.contains(&c) {
                all.push(c);
            }
        }
        n += 1;
    }
    all.iter().map(|&i| prog.funcs[i].name.clone()).collect()
}

/// The program where nothing is claimed about this function: only what it does counts.
fn bare(prog: &Program, index: usize) -> Program {
    let mut p = prog.clone();
    p.funcs[index].ensures.clear();
    p.funcs[index].throws.clear();
    p
}

/// Everything a function does, as text without places in the source, and after it all
/// functions that it calls, numbered as they come.
fn meaning(prog: &Program, index: usize) -> String {
    let (mut all, mut out, mut n) = (vec![index], String::new(), 0);
    while n < all.len() {
        let f = &prog.funcs[all[n]];
        // What `requires` says counts as well: it runs.
        let text = format!(
            "{:?} {:?} {:?} {} {:?} {:?} {:?} {:?} {:?} {:?}\n",
            f.params, f.vars, f.requires, f.given, f.body, f.results, f.made, f.absent_results, f.takes, f.defaults
        );
        let mut rest = text.as_str();
        while let Some(at) = rest.find("Call(").map(|i| i + 5) {
            let digits = rest[at..].find(|c: char| !c.is_ascii_digit()).expect("a comma at least");
            out += &rest[..at];
            if let Ok(called) = rest[at..at + digits].parse::<usize>() {
                let known = all.iter().position(|c| *c == called).unwrap_or_else(|| {
                    all.push(called);
                    all.len() - 1
                });
                out += &format!("#{known}");
            }
            rest = &rest[at + digits..];
        }
        out += rest;
        n += 1;
    }
    placeless(out)
}

/// Without places in the source.
fn placeless(text: String) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(at) = rest.find("Span {") {
        out += &rest[..at];
        out.push('_');
        rest = &rest[at + rest[at..].find('}').expect("a span ends") + 1..];
    }
    out + rest
}

/// For each parameter of the newer version the place of the same one in the older.
fn fits(old: &Func, new: &Func) -> Result<Vec<usize>, String> {
    let types = |f: &Func| f.params.iter().map(|&p| f.vars[p].ty).collect::<Vec<_>>();
    let (a, b) = (types(old), types(new));
    let from: Option<Vec<usize>> = new.takes.iter().zip(&b).map(|(name, ty)| old.takes.iter().zip(&a).position(|o| o == (name, ty))).collect();
    let Some(from) = from.filter(|_| old.takes.len() == new.takes.len()) else {
        return Err("the parameters have other types now".into());
    };
    // What `1 | 2` says about them.
    let given = |f: &Func| placeless(format!("{:?}", &f.requires[..f.given]));
    if given(old) != given(new) {
        return Err("the parameters have other types now".into());
    }
    if old.loose || new.loose {
        return Err("a type such as `1 | 2` in a list, a union, a value that may be missing or a parameter that is taken apart is not supported here yet".into());
    }
    if old.defaults != new.defaults {
        return Err("the default values of the parameters are different".into());
    }
    let places = |f: &Func| {
        let of = |v: &VarId| f.params.iter().position(|p| p == v);
        let lists: Vec<_> = f.lists.iter().map(|l| (of(&l.length), l.columns.iter().map(of).collect::<Vec<_>>(), l.keyed)).collect();
        let maybes: Vec<_> = f.maybes.iter().filter(|m| of(&m.there).is_some()).map(|m| (of(&m.there), m.absent)).collect();
        format!("{lists:?} {maybes:?}")
    };
    let moved = from.iter().enumerate().any(|(n, m)| n != *m);
    if places(old) != places(new) || (moved && !(old.lists.is_empty() && old.maybes.is_empty())) {
        return Err("the fields of the parameters have another order now, which is not supported here for lists and values that may be missing".into());
    }
    let result = |f: &Func| {
        let all: Vec<_> = f.results.iter().map(|(name, ty)| (name.clone(), if let Ty::Text(_) = ty { ANY_TEXT } else { *ty })).collect();
        format!("{all:?} {:?} {:?}", f.made, f.absent_results)
    };
    if result(old) != result(new) {
        return Err("the result has another type now, or its fields another order".into());
    }
    Ok(from)
}

struct Pair {
    old: Program,
    new: Program,
    /// The newer one without a body, to ask whether the types allow an input.
    types: Program,
    i: usize,
    j: usize,
    from: Vec<usize>,
}

enum Ran {
    Same(End),
    Different(End, End),
    /// The older version leaves what is known here.
    Out(Fail),
    Unclear,
}

/// The same arguments in the order of the older version.
pub fn first(from: &[usize], args: &[Value]) -> Vec<Value> {
    let mut first = vec![0; args.len()];
    from.iter().zip(args).for_each(|(&n, &a)| first[n] = a);
    first
}

impl Pair {
    fn run(&self, args: &[Value], limit: u32) -> Ran {
        if interp::run(&self.types, self.j, args, limit) == Err(Stop::Precondition) {
            return Ran::Unclear;
        }
        let first = first(&self.from, args);
        let end = |r: Result<Vec<Value>, Stop>| match r {
            Ok(v) => Some(End::Returns(v)),
            // `requires` throws as well when the code runs.
            Err(Stop::Fail(Fail::Throw, _) | Stop::Thrown | Stop::Precondition) => Some(End::Throws),
            Err(Stop::Fail(fail, _)) if vc::limits(fail) => Some(End::Fails(fail)),
            Err(_) => None,
        };
        let before = match end(interp::run(&self.old, self.i, &first, limit)) {
            Some(End::Fails(fail)) => return Ran::Out(fail),
            Some(e) => e,
            None => return Ran::Unclear,
        };
        match end(interp::run(&self.new, self.j, args, limit)) {
            None => Ran::Unclear,
            Some(now) if self.equal(&before, &now) => Ran::Same(before),
            Some(now) => Ran::Different(before, now),
        }
    }

    fn equal(&self, a: &End, b: &End) -> bool {
        let (End::Returns(a), End::Returns(b)) = (a, b) else { return a == b };
        let f = &self.new.funcs[self.j];
        let one = |n: usize, at: Option<usize>| {
            let of = |all: &[Value], n: usize| at.map_or(all[n], |i| interp::item(all[n], i));
            let there = f.absent_results.iter().filter(|m| m.values.contains(&n)).all(|m| match &m.kinds {
                Some(k) => k.has(of(a, m.there)),
                None => of(a, m.there) != 0,
            });
            let text = |v| interp::content(&self.new, v);
            let (x, y) = (of(a, n), of(b, n));
            !there || x == y || (matches!(f.results[n].1, Ty::Text(_) | Ty::Column(Item::Text(_))) && text(x).is_some() && text(x) == text(y))
        };
        (0..f.results.len()).all(|n| match f.made.iter().find(|l| l.columns.contains(&n)) {
            None => one(n, None),
            Some(l) => a[l.length] != b[l.length] || (0..a[l.length] as usize).all(|i| one(n, Some(i))),
        })
    }

    /// With numbers as small and lists as short as possible.
    fn different(&self, mut args: Vec<Value>) -> Outcome {
        let f = &self.new.funcs[self.j];
        // Long runs are tried less often.
        let quick = matches!(self.run(&args, interp::QUICK), Ran::Different(..));
        let differs = |a: &[Value]| matches!(self.run(a, if quick { interp::QUICK } else { interp::PATIENT }), Ran::Different(..));
        let of = |v: VarId| f.params.iter().position(|p| *p == v).expect("a parameter");
        let mut left = if quick { 600 } else { 100 };
        // Long lists are hard to read, and one half may do.
        for l in &f.lists {
            while args[of(l.length)] > 8 && args[of(l.length)] <= 1_000_000 && left > 0 {
                let length = args[of(l.length)] as usize;
                let shorter = [(0, length / 2), (length / 2, length)].into_iter().find_map(|(a, b)| {
                    left -= 1;
                    let mut less = args.clone();
                    less[of(l.length)] = (b - a) as Value;
                    for &c in &l.columns {
                        let all: Vec<_> = (a..b).map(|i| interp::item(args[of(c)], i)).collect();
                        less[of(c)] = interp::column(&all);
                    }
                    differs(&less).then_some(less)
                });
                match shorter {
                    Some(less) => args = less,
                    None => break,
                }
            }
        }
        for l in &f.lists {
            while args[of(l.length)] > 0 && args[of(l.length)] <= 40 && left > 0 {
                let length = args[of(l.length)] as usize;
                let shorter = (0..length).find_map(|n| {
                    left -= 1;
                    let mut less = args.clone();
                    less[of(l.length)] -= 1;
                    for &c in &l.columns {
                        let all: Vec<_> = (0..length).filter(|i| *i != n).map(|i| interp::item(args[of(c)], i)).collect();
                        less[of(c)] = interp::column(&all);
                    }
                    differs(&less).then_some(less)
                });
                match shorter {
                    Some(less) => args = less,
                    None => break,
                }
            }
        }
        for (n, &p) in f.params.iter().enumerate() {
            if f.vars[p].ty != Ty::Int || f.lists.iter().any(|l| l.length == p) {
                continue;
            }
            while left > 0
                && let Some(less) = [0, 1, -1, 2, 10, 100, args[n] / 2, args[n] / 10, args[n] - args[n].signum()].into_iter().filter(|x| x.abs() < args[n].abs()).find_map(|x| {
                    left -= 1;
                    let mut less = args.clone();
                    less[n] = x;
                    differs(&less).then_some(less)
                })
            {
                args = less;
            }
        }
        match self.run(&args, interp::PATIENT) {
            Ran::Different(before, now) => Outcome::Different { args, before, now },
            _ => unreachable!("it was different a moment ago"),
        }
    }
}
