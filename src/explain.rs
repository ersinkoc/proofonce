//! What both output formats need to say about a result.

use proofonce::ast::*;
use proofonce::found::Found;
use proofonce::interp;
use proofonce::needs::quoted;
use proofonce::repair::Edit;
use proofonce::vc::{self, Trivial};
use proofonce::verify::{Problem, Report};

/// Why there may be no proof for something that was not seen to fail.
pub fn not_ruled_out(prog: &Program, f: &Func) -> &'static str {
    let (mut calls, mut texts, mut bits) = (false, false, false);
    walk_stmts(&f.body, &mut |e| {
        calls |= matches!(e.kind, Kind::Call(..));
        bits |= matches!(e.kind, Kind::Bits(..));
        texts |= matches!(e.kind, Kind::Concat(..) | Kind::Digits(_) | Kind::Within(..) | Kind::Changed(..) | Kind::IndexOf(..) | Kind::Repeat(..) | Kind::Swap(..) | Kind::Glue(_) | Kind::Letter(..) | Kind::Slice(..) | Kind::Pad(..));
    });
    if f.has_real() {
        "JavaScript rounds fractions such as `29 / 100` in every step; the result may be off by one where the exact one is right at the edge"
    } else if calls {
        "the `ensures` of a function it calls is too weak to rule this out"
    } else if texts && prog.measures() {
        "not everything about what is in a text is known here, so this is not ruled out"
    } else if bits && f.lists.is_empty() {
        "not everything about the bits of its numbers is known here, so this is not ruled out"
    } else {
        "what is known about its lists is too little to rule this out"
    }
}

pub fn problem(src: &str, prog: &Program, index: usize, p: &Problem) -> String {
    let f = &prog.funcs[index];
    match p.fail {
        Fail::Missing => "the value may be missing here".to_string(),
        Fail::Place | Fail::Upto => "the list may have no item at this place".to_string(),
        Fail::DivByZero => "division by zero".to_string(),
        Fail::Overflow => "the result may leave the safe integer range (±(2^53 - 1))".to_string(),
        Fail::Repeat => "`repeat` throws for a number below 0".to_string(),
        Fail::Round => "the numbers can be too large here to be rounded exactly, as with `Math.round(a / b)` for `a` beyond ±2^52".to_string(),
        Fail::CallRequires(c, n) => {
            let c = &prog.funcs[c];
            let src = c.source.as_ref().map_or(src, |s| &s.text);
            format!("`{}` requires `{}`, which may not hold", c.name, text(src, c.requires[n].span))
        }
        Fail::CallThrows(c, n) => {
            let c = &prog.funcs[c];
            let src = c.source.as_ref().map_or(src, |s| &s.text);
            format!("`{}` throws if `{}`, which may be so here", c.name, text(src, c.throws[n].span))
        }
        Fail::Same => "another version does something else".to_string(),
        Fail::NotThrown(n) => format!("this can return although `throws({})` says that it throws", text(src, f.throws[n].span)),
        Fail::Ensures(n) => {
            let e = &f.ensures[n];
            let name = if e.draft { "draft" } else { "ensures" };
            format!("`{name} {}` does not hold", text(src, e.pred.span))
        }
        Fail::Assert => "`assert` does not hold".to_string(),
        Fail::Throw if f.throws.is_empty() => "this `throw` should be unreachable but can run; if it is meant to, say when with `throws(...)`".to_string(),
        Fail::Throw => "this `throw` can run when no `throws` says so".to_string(),
        Fail::InvariantInit | Fail::InvariantStep if p.span.start == p.span.end => {
            "what was found out about this loop could not be proved, so nothing can be said about its result".into()
        }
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
    let one = |t: &Trivial| match t {
        Trivial::Const(n) => n.to_string(),
        Trivial::Bool(b) => b.to_string(),
        Trivial::Text(i) => quoted(&prog.texts[*i]),
        Trivial::Param(p) => proofonce::ast::in_source(&f.vars[*p].name),
    };
    let result = |all: &Vec<Trivial>| match f.plain_result() {
        Some(_) => one(&all[0]),
        None => {
            let there = |n: usize| Some(!matches!(all[n], Trivial::Bool(false)) as interp::Value);
            written(&whole(f, all.iter().map(|t| Shown::Source(one(t))), &there))
        }
    };
    r.trivial.iter().map(|all| format!("return {}", result(all))).collect()
}

/// Invariants that nobody wrote, and where their loops are.
pub fn found(prog: &Program, f: &Func) -> Vec<(Span, String)> {
    let one = |x: &Found| match &x.term {
        Some(t) => {
            let (low, high) = vc::range(prog, f, t);
            let most = MAX_SAFE as i128;
            let what = match (low <= -most, high >= most) {
                (false, false) => format!(", and each adds {low} to {high}"),
                (false, true) => format!(", and each adds {low} or more"),
                (true, false) => format!(", and each adds {high} at most"),
                (true, true) => ", and nothing limits what an item adds".into(),
            };
            (x.span, format!("{}{what}", x.text))
        }
        None => (x.span, x.text.clone()),
    };
    f.found.iter().map(one).collect()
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
pub fn returned(prog: &Program, index: usize, args: &[interp::Value]) -> Option<Shown> {
    let ran = interp::run(prog, index, args, interp::PATIENT);
    if !matches!(ran, Err(interp::Stop::Fail(Fail::Ensures(_), _))) {
        return None;
    }
    let mut p = prog.clone();
    p.funcs[index].ensures.clear();
    let f = &prog.funcs[index];
    let values = interp::run(&p, index, args, interp::PATIENT).ok()?;
    Some(result(prog, f, &values))
}

/// What a function returns, given a value for each of its results.
pub fn result(prog: &Program, f: &Func, values: &[interp::Value]) -> Shown {
    match f.plain_result() {
        Some(ty) => shown(prog, ty, values[0]),
        None => {
            // A list takes the place of its length.
            let all: Vec<_> = f.results.iter().enumerate().map(|(n, (_, ty))| match f.made.iter().find(|l| l.length == n || l.columns.contains(&n)) {
                Some(l) if l.length == n => made(prog, f, l, values),
                Some(_) => Shown::Bool(false),
                None => shown(prog, *ty, values[n]),
            }).collect();
            whole(f, all.into_iter(), &|n| Some(values[n]))
        }
    }
}

/// A list in a result.
fn made(prog: &Program, f: &Func, l: &List, values: &[interp::Value]) -> Shown {
    let length = values[l.length];
    if length > MOST_SHOWN {
        return Shown::Source(format!("a list with {length} items"));
    }
    let items = (0..length as usize).map(|n| {
        let mut fields = gather(l.columns.iter().filter_map(|&c| {
            let (name, Ty::Column(item)) = &f.results[c] else { unreachable!("a column") };
            let (_, field) = name.rsplit_once("[].").or_else(|| name.rsplit_once("[]")).expect("the name of a column");
            let x = shown(prog, item.ty(), interp::item(values[c], n));
            present(&f.absent_results, c, field, x, &|v| Some(interp::item(values[v], n)))
        }));
        match fields.as_slice() {
            [(name, _)] if name.is_empty() => fields.remove(0).1,
            _ => Shown::Object(fields),
        }
    });
    Shown::List(items.collect())
}

/// A result that consists of these values.
fn whole(f: &Func, all: impl Iterator<Item = Shown>, get: &dyn Fn(usize) -> Option<interp::Value>) -> Shown {
    let inside = |n: usize| f.made.iter().any(|l| l.columns.contains(&n));
    let is_list = |n: usize| f.made.iter().any(|l| l.length == n);
    let named = f.results.iter().zip(all).enumerate().filter(|(n, _)| !inside(*n));
    let named = named.map(|(n, ((name, ty), x))| match is_list(n) {
        // `rows.length`, or only `length`
        true => (n, ((name.strip_suffix("length").expect("its name").trim_end_matches('.').to_string(), *ty), x)),
        false => (n, ((name.clone(), *ty), x)),
    });
    let mut out = gather(named.filter_map(|(n, ((name, _), x))| present(&f.absent_results, n, &name, x, get)));
    // Without a name it is all of it, and not a field.
    if out.first().is_some_and(|x| x.0.is_empty()) { out.remove(0).1 } else { Shown::Object(out) }
}

/// A value as it is shown: fields are gathered into their object again.
pub enum Shown {
    Int(interp::Value),
    Bool(bool),
    Text(String),
    /// An expression.
    Source(String),
    Missing(Absent),
    Object(Vec<(String, Shown)>),
    List(Vec<Shown>),
    /// A `Map` or `Set` with these entries or items.
    Keyed(Keyed, Vec<Shown>),
}

/// Whether these are the items of a tuple, with none left out in front.
pub fn all_items(fields: &[(String, Shown)]) -> bool {
    !fields.is_empty() && fields.iter().enumerate().all(|(i, f)| f.0 == i.to_string())
}

/// As it would be written in the source.
pub fn written(x: &Shown) -> String {
    match x {
        Shown::Int(x) => x.to_string(),
        Shown::Bool(x) => x.to_string(),
        Shown::Text(x) => quoted(x),
        Shown::Source(x) => x.clone(),
        Shown::Missing(x) => x.text().to_string(),
        Shown::Object(fields) if all_items(fields) => format!("[{}]", fields.iter().map(|f| written(&f.1)).collect::<Vec<_>>().join(", ")),
        Shown::Object(fields) => {
            let fields: Vec<_> = fields.iter().map(|(name, x)| format!("{name}: {}", written(x))).collect();
            if fields.is_empty() {
                return "{}".into();
            }
            format!("{{ {} }}", fields.join(", "))
        }
        Shown::Keyed(of, items) => {
            let one = |x: &Shown| match (of, x) {
                (Keyed::Map, Shown::Object(all)) => {
                    let part = |name: &str| all.iter().find(|f| f.0 == name).map_or_else(|| "undefined".into(), |f| written(&f.1));
                    format!("[{}, {}]", part("key"), if all.iter().any(|f| f.0 == "value") { part("value") } else { "{}".into() })
                }
                _ => written(x),
            };
            format!("new {of:?}([{}])", items.iter().map(one).collect::<Vec<_>>().join(", "))
        }
        Shown::List(items) => format!("[{}]", items.iter().map(written).collect::<Vec<_>>().join(", ")),
    }
}

pub fn shown(prog: &Program, ty: Ty, v: interp::Value) -> Shown {
    match ty {
        Ty::Int => Shown::Int(v),
        Ty::Bool => Shown::Bool(v != 0),
        Ty::Column(_) => unreachable!("columns are shown as lists"),
        Ty::Text(_) => Shown::Text(match usize::try_from(v).ok().and_then(|i| prog.texts.get(i)) {
            Some(s) => s.to_string(),
            None if prog.measures() => match interp::content(prog, v) {
                Some(s) => s.to_string(),
                None => return Shown::Source(format!("a text with {} characters", prog.text_length(v))),
            },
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
    let of = |v: VarId| f.params.iter().position(|p| *p == v).expect("lists here are parameters");
    let mut out: Vec<(String, Shown)> = vec![];
    for i in (0..args.len()).filter(|&i| relevant[i]) {
        let p = f.params[i];
        let Some(l) = f.lists.iter().find(|l| l.length == p || l.columns.contains(&p)) else {
            let get = |v: VarId| Some(args[of(v)]);
            out.extend(present(&f.maybes, p, &f.shown[i], shown(prog, f.vars[p].ty, args[i]), &get));
            continue;
        };
        let name = f.shown[of(l.length)].as_str();
        // Only once: a field can have this name as well.
        let name = name.strip_suffix(if l.keyed.is_some() { ".size" } else { ".length" }).unwrap_or(name).to_string();
        if out.iter().any(|o| o.0 == name) {
            continue;
        }
        let length = args[of(l.length)];
        if length > MOST_SHOWN {
            let what = match l.keyed {
                None => "list",
                Some(Keyed::Map) => "map",
                Some(Keyed::Set) => "set",
            };
            out.push((name, Shown::Source(format!("a {what} with {length} items"))));
            continue;
        }
        let columns: Vec<_> = l.columns.iter().map(|&c| (of(c), f.vars[c].ty)).filter(|c| relevant[c.0] || l.keyed.is_some()).collect();
        let items = (0..length as usize).map(|n| {
            let mut fields = gather(columns.iter().filter_map(|&(i, ty)| {
                let Ty::Column(item) = ty else { unreachable!("a column") };
                // `items[].price` or `items[]`
                let (_, field) = f.shown[i].rsplit_once("[].").or_else(|| f.shown[i].rsplit_once("[]")).expect("the name of a column");
                // A `Map` cannot leave out what makes no difference.
                let x = match item.ty() {
                    _ if relevant[i] || f.params[i] == l.columns[0] => interp::item(args[i], n),
                    Ty::Text(set) => set.trailing_zeros() as interp::Value,
                    _ => 0,
                };
                let x = shown(prog, item.ty(), x);
                present(&f.maybes, f.params[i], field, x, &|v| Some(interp::item(args[of(v)], n)))
            }));
            match fields.as_slice() {
                [(name, _)] if name.is_empty() => fields.remove(0).1,
                _ => Shown::Object(fields),
            }
        });
        let items = items.collect();
        out.push((name, match l.keyed {
            None => Shown::List(items),
            Some(of) => Shown::Keyed(of, items),
        }));
    }
    gather(out.into_iter())
}

/// Longer lists are not written out.
const MOST_SHOWN: interp::Value = 20;

pub fn state(prog: &Program, f: &Func, vars: &[(VarId, interp::Value)]) -> Vec<(String, Shown)> {
    // Names that start with a space are not in the source.
    let known = |v: VarId| vars.iter().find(|x| x.0 == v).map(|x| x.1);
    let named = vars.iter().filter(|v| !f.vars[v.0].name.trim_start_matches('(').starts_with(' '));
    gather(named.filter_map(|&(v, x)| present(&f.maybes, v, &f.vars[v].name, shown(prog, f.vars[v].ty, x), &known)))
}

/// How to show a variable, called `name`, if something may be missing. `get` gives
/// the values of others.
fn present(
    maybes: &[Maybe],
    v: VarId,
    name: &str,
    x: Shown,
    get: &dyn Fn(VarId) -> Option<interp::Value>,
) -> Option<(String, Shown)> {
    let missing = |m: &Maybe| match &m.kinds {
        Some(kinds) => get(m.there).is_some_and(|x| !kinds.has(x)),
        None => get(m.there) == Some(0),
    };
    if maybes.iter().any(|m| m.values.contains(&v) && missing(m)) {
        return None;
    }
    match maybes.iter().find(|m| m.there == v && m.kinds.is_none()) {
        None => Some((name.replace('!', ""), x)),
        Some(m) => {
            let path = Maybe::path(name).replace('!', "");
            match missing(m) {
                true => Some((path, Shown::Missing(m.absent))),
                // Also if nothing in it makes a difference.
                false if m.object => Some((path, Shown::Object(vec![]))),
                false => None,
            }
        }
    }
}

fn gather(vars: impl Iterator<Item = (String, Shown)>) -> Vec<(String, Shown)> {
    let mut out = vec![];
    for (name, x) in vars {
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
        at.push((last.to_string(), x));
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
