//! What a loop over a list computes, as invariants.
//!
//! `for (const x of list)` has no counter to write invariants with, so they are
//! worked out from the statements in it. Loops that count `i` from zero and read
//! `list[i]` get the same. They are proved like those that people write: a
//! mistake here can make a proof fail, but never make a wrong one.

use crate::ast::*;
use std::collections::HashMap;

/// Something that was found, for people to read.
#[derive(Clone, Debug)]
pub struct Found {
    pub span: Span,
    pub text: String,
    /// What a sum gets for an item.
    pub term: Option<Expr>,
}

/// Paths through one iteration that are followed.
const PATHS: usize = 64;

type Env = HashMap<VarId, Option<Expr>>;

/// What one iteration does, by the conditions on the way.
enum Tree {
    End(Env),
    /// The loop is left.
    Leave,
    If(Expr, Box<Tree>, Box<Tree>),
}

/// Builds a changed copy. `f` gives the replacement for a part, or `None` to look
/// inside. Unknown if a replacement is, or for parts with variables of their own.
fn replace(e: &Expr, f: &dyn Fn(&Expr) -> Option<Option<Expr>>) -> Option<Expr> {
    if let Some(done) = f(e) {
        return done;
    }
    let one = |e: &Expr| replace(e, f).map(Box::new);
    let all = |v: &[Expr]| v.iter().map(|e| replace(e, f)).collect::<Option<Vec<_>>>();
    let kind = match &e.kind {
        Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) | Kind::Var(_) | Kind::At(..) => e.kind.clone(),
        Kind::Neg(a) => Kind::Neg(one(a)?),
        Kind::Item(l, c, i) => Kind::Item(*l, *c, one(i)?),
        Kind::Upto(l, i) => Kind::Upto(*l, one(i)?),
        Kind::Needs(a, b) => Kind::Needs(one(a)?, one(b)?),
        Kind::Not(a) => Kind::Not(one(a)?),
        Kind::Abs(a) => Kind::Abs(one(a)?),
        Kind::Arith(op, a, b) => Kind::Arith(*op, one(a)?, one(b)?),
        Kind::Div(op, a, b) => Kind::Div(*op, one(a)?, one(b)?),
        Kind::Cmp(op, a, b) => Kind::Cmp(*op, one(a)?, one(b)?),
        Kind::And(a, b) => Kind::And(one(a)?, one(b)?),
        Kind::Or(a, b) => Kind::Or(one(a)?, one(b)?),
        Kind::Ite(c, a, b) => Kind::Ite(one(c)?, one(a)?, one(b)?),
        Kind::Pick(key, rows, last) => {
            let rows = rows.iter().map(|(k, v)| Some((k.clone(), replace(v, f)?))).collect::<Option<_>>()?;
            Kind::Pick(one(key)?, rows, one(last)?)
        }
        Kind::Min(v) => Kind::Min(all(v)?),
        Kind::Max(v) => Kind::Max(all(v)?),
        Kind::IsInt(v) => Kind::IsInt(all(v)?),
        Kind::Call(i, args, n) => Kind::Call(*i, all(args)?, *n),
        Kind::Every(..) | Kind::Count(..) | Kind::First(..) | Kind::Sum(_) => return None,
    };
    Some(Expr { kind, ty: e.ty, span: e.span })
}

/// The same with this place in the source everywhere.
pub fn placed(e: &Expr, at: Span) -> Expr {
    let mut e = e.clone();
    fn go(e: &mut Expr, at: Span) {
        e.span = at;
        match &mut e.kind {
            Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) | Kind::Var(_) | Kind::At(..) => {}
            Kind::Neg(a) | Kind::Not(a) | Kind::Abs(a) | Kind::Item(_, _, a) | Kind::Upto(_, a) => go(a, at),
            Kind::Arith(_, a, b) | Kind::Div(_, a, b) | Kind::Cmp(_, a, b) | Kind::And(a, b) | Kind::Or(a, b) | Kind::Needs(a, b) => {
                go(a, at);
                go(b, at);
            }
            Kind::Ite(c, a, b) => [c, a, b].into_iter().for_each(|e| go(e, at)),
            Kind::Pick(key, rows, last) => {
                go(key, at);
                go(last, at);
                for (k, v) in rows {
                    go(k, at);
                    go(v, at);
                }
            }
            Kind::Min(v) | Kind::Max(v) | Kind::IsInt(v) | Kind::Call(_, v, _) => v.iter_mut().for_each(|e| go(e, at)),
            Kind::Every(_, n, _, p) | Kind::Count(_, n, _, p) | Kind::First(_, n, _, p) => {
                go(n, at);
                go(p, at);
            }
            Kind::Sum(s) => {
                go(&mut s.upto, at);
                go(&mut s.term, at);
            }
        }
    }
    go(&mut e, at);
    e
}

/// Without asking whether anything is there.
fn bare(e: &Expr) -> Option<Expr> {
    replace(e, &|e| match &e.kind {
        Kind::Needs(_, value) => Some(bare(value)),
        _ => None,
    })
}

fn same(a: &Expr, b: &Expr) -> bool {
    let text = |e| format!("{:?}", placed(e, Span::default()));
    text(a) == text(b)
}

fn mentions(e: &Expr, v: VarId) -> bool {
    let mut found = false;
    e.walk(&mut |e| found |= matches!(e.kind, Kind::Var(w) if w == v));
    found
}

fn int(kind: Kind) -> Expr {
    Expr { kind, ty: Ty::Int, span: Span::default() }
}

fn boolean(kind: Kind) -> Expr {
    Expr { kind, ty: Ty::Bool, span: Span::default() }
}

fn not(e: Expr) -> Expr {
    boolean(match e.kind {
        Kind::Bool(b) => Kind::Bool(!b),
        Kind::Not(a) => return *a,
        _ => Kind::Not(Box::new(e)),
    })
}

fn choose(c: Expr, a: Expr, b: Expr) -> Expr {
    match (&c.kind, &a.kind, &b.kind) {
        (Kind::Bool(true), ..) => a,
        (Kind::Bool(false), ..) => b,
        (_, Kind::Bool(true), Kind::Bool(false)) => c,
        (_, Kind::Bool(false), Kind::Bool(true)) => not(c),
        _ if same(&a, &b) => a,
        _ => Expr { ty: a.ty.or(b.ty).unwrap_or(a.ty), kind: Kind::Ite(Box::new(c), Box::new(a), Box::new(b)), span: Span::default() },
    }
}

/// Without parts that a known `true` or `false` decides.
fn simple(e: &Expr) -> Expr {
    let s = |e: &Expr| simple(e);
    match &e.kind {
        Kind::Not(a) => not(s(a)),
        Kind::And(a, b) => match (s(a), s(b)) {
            (a, b) if matches!(a.kind, Kind::Bool(true)) => b,
            (a, b) if matches!(b.kind, Kind::Bool(true)) => a,
            (a, b) if [&a, &b].iter().any(|e| matches!(e.kind, Kind::Bool(false))) => boolean(Kind::Bool(false)),
            (a, b) => boolean(Kind::And(Box::new(a), Box::new(b))),
        },
        Kind::Or(a, b) => match (s(a), s(b)) {
            (a, b) if matches!(a.kind, Kind::Bool(false)) => b,
            (a, b) if matches!(b.kind, Kind::Bool(false)) => a,
            (a, b) if [&a, &b].iter().any(|e| matches!(e.kind, Kind::Bool(true))) => boolean(Kind::Bool(true)),
            (a, b) => boolean(Kind::Or(Box::new(a), Box::new(b))),
        },
        Kind::Ite(c, a, b) => choose(s(c), s(a), s(b)),
        _ => e.clone(),
    }
}

fn run(stmts: &[&Stmt], mut env: Env, paths: &mut usize) -> Option<Tree> {
    let now = |e: &Expr, env: &Env| {
        replace(e, &|e| match &e.kind {
            Kind::Var(v) => env.get(v).cloned(),
            _ => None,
        })
    };
    for (n, s) in stmts.iter().enumerate() {
        let then_rest = |first: &[Stmt], env: Env, paths: &mut usize| {
            let all: Vec<&Stmt> = first.iter().chain(stmts[n + 1..].iter().copied()).collect();
            run(&all, env, paths)
        };
        match s {
            Stmt::Set(v, e) => {
                let value = now(e, &env);
                env.insert(*v, value);
            }
            Stmt::Call(all, _) => env.extend(all.iter().map(|v| (*v, None))),
            Stmt::Assert(_) => {}
            Stmt::Block(b) => return then_rest(b, env, paths),
            Stmt::If(c, a, b, _) => {
                *paths = paths.checked_sub(1)?;
                let c = now(c, &env)?;
                let a = then_rest(a, env.clone(), paths)?;
                let b = then_rest(b.as_deref().unwrap_or_default(), env, paths)?;
                return Some(Tree::If(c, Box::new(a), Box::new(b)));
            }
            Stmt::While(w) => {
                if returns(&w.body) {
                    return None;
                }
                env.extend(w.changed().into_iter().map(|v| (v, None)));
            }
            Stmt::Continue(_) => break,
            Stmt::Break(_) | Stmt::Return(..) | Stmt::Throw(_) => return Some(Tree::Leave),
        }
    }
    Some(Tree::End(env))
}

fn returns(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Return(..) => true,
        Stmt::If(_, a, b, _) => returns(a) || returns(b.as_deref().unwrap_or_default()),
        Stmt::Block(b) => returns(b),
        Stmt::While(w) => returns(&w.body),
        _ => false,
    })
}

impl Tree {
    fn leaves(&self) -> bool {
        match self {
            Tree::End(_) => false,
            Tree::Leave => true,
            Tree::If(_, a, b) => a.leaves() && b.leaves(),
        }
    }

    /// Whether the loop goes on.
    fn stays(&self) -> Expr {
        match self {
            Tree::End(_) => boolean(Kind::Bool(true)),
            Tree::Leave => boolean(Kind::Bool(false)),
            Tree::If(c, a, b) => {
                let (a, b) = (a.stays(), b.stays());
                let c = || Box::new(c.clone());
                match (&a.kind, &b.kind) {
                    (Kind::Bool(false), Kind::Bool(true)) => not(*c()),
                    (Kind::Bool(false), _) => boolean(Kind::And(Box::new(not(*c())), Box::new(b))),
                    (_, Kind::Bool(false)) if !matches!(a.kind, Kind::Bool(true)) => boolean(Kind::And(c(), Box::new(a))),
                    _ => choose(*c(), a, b),
                }
            }
        }
    }

    /// The value of a variable at the end. With `staying`, only if the loop goes
    /// on, which is the only time that an invariant is looked at.
    fn value(&self, v: VarId, ty: Ty, staying: bool) -> Option<Expr> {
        let old = || Expr { kind: Kind::Var(v), ty, span: Span::default() };
        match self {
            Tree::End(env) => env.get(&v).cloned().unwrap_or_else(|| Some(old())),
            Tree::Leave => Some(old()),
            Tree::If(_, a, b) if staying && a.leaves() => b.value(v, ty, staying),
            Tree::If(_, a, b) if staying && b.leaves() => a.value(v, ty, staying),
            Tree::If(c, a, b) => Some(choose(c.clone(), a.value(v, ty, staying)?, b.value(v, ty, staying)?)),
        }
    }
}

/// How much `e` is more than the variable `v`, if that does not depend on `v`.
pub fn added(e: &Expr, v: VarId) -> Option<Expr> {
    let zero = |e: &Expr| matches!(e.kind, Kind::Int(0));
    match &e.kind {
        Kind::Var(w) if *w == v => Some(int(Kind::Int(0))),
        Kind::Arith(Arith::Add, a, b) => {
            let (with, other) = if mentions(a, v) { (a, b) } else { (b, a) };
            let more = added(with, v).filter(|_| !mentions(other, v))?;
            Some(match zero(&more) {
                true => (**other).clone(),
                false => int(Kind::Arith(Arith::Add, Box::new(more), other.clone())),
            })
        }
        Kind::Arith(Arith::Sub, a, b) if !mentions(b, v) => {
            let more = added(a, v)?;
            Some(match (zero(&more), &b.kind) {
                (true, Kind::Int(n)) => int(Kind::Int(-n)),
                (true, _) => int(Kind::Neg(b.clone())),
                _ => int(Kind::Arith(Arith::Sub, Box::new(more), b.clone())),
            })
        }
        Kind::Ite(c, a, b) if !mentions(c, v) => Some(choose((**c).clone(), added(a, v)?, added(b, v)?)),
        _ => None,
    }
}

/// The values that `v` is replaced by if they are larger, or smaller, and when
/// they are looked at.
fn extreme(e: &Expr, v: VarId) -> Option<(bool, Vec<(Expr, Expr)>)> {
    let always = || boolean(Kind::Bool(true));
    if let Some((larger, all)) = plain_extreme(e, v) {
        return Some((larger, all.into_iter().map(|t| (always(), t)).collect()));
    }
    let Kind::Ite(c, a, b) = &e.kind else { return None };
    let old = |e: &Expr| matches!(e.kind, Kind::Var(w) if w == v);
    let only = |when: Expr, (larger, all): (bool, Vec<(Expr, Expr)>)| {
        let both = |w: Expr| simple(&boolean(Kind::And(Box::new(when.clone()), Box::new(w))));
        (larger, all.into_iter().map(|(w, t)| (both(w), t)).collect())
    };
    if !mentions(c, v) {
        return match (old(a), old(b)) {
            (false, true) => extreme(a, v).map(|x| only((**c).clone(), x)),
            (true, false) => extreme(b, v).map(|x| only(not((**c).clone()), x)),
            _ => None,
        };
    }
    // `when && x > v ? x : v`
    let (Kind::And(p, q), true) = (&c.kind, old(b)) else { return None };
    let (when, rest) = if mentions(p, v) { (q, p) } else { (p, q) };
    let inner = Expr { kind: Kind::Ite(rest.clone(), a.clone(), b.clone()), ..e.clone() };
    (!mentions(when, v)).then(|| extreme(&inner, v)).flatten().map(|x| only((**when).clone(), x))
}

fn plain_extreme(e: &Expr, v: VarId) -> Option<(bool, Vec<Expr>)> {
    let old = |e: &Expr| matches!(e.kind, Kind::Var(w) if w == v);
    match &e.kind {
        Kind::Max(all) | Kind::Min(all) if all.iter().filter(|e| old(e)).count() == 1 => {
            let others: Vec<Expr> = all.iter().filter(|e| !old(e)).cloned().collect();
            (!others.iter().any(|e| mentions(e, v))).then_some((matches!(e.kind, Kind::Max(_)), others))
        }
        Kind::Ite(c, a, b) => {
            let (new, taken) = if old(b) { (a, true) } else if old(a) { (b, false) } else { return None };
            let Kind::Cmp(op, l, r) = &c.kind else { return None };
            let op = if same(l, new) && old(r) {
                *op
            } else if old(l) && same(r, new) {
                op.flip()
            } else {
                return None;
            };
            let op = if taken { op } else { op.negate() };
            let larger = match op {
                Cmp::Gt | Cmp::Ge => true,
                Cmp::Lt | Cmp::Le => false,
                _ => return None,
            };
            (!mentions(new, v)).then(|| (larger, vec![(**new).clone()]))
        }
        _ => None,
    }
}

pub struct Loop<'a> {
    pub vars: &'a mut Vec<Var>,
    pub list: VarId,
    /// The place of the item, which the body reads columns at.
    pub index: VarId,
    pub body: &'a [Stmt],
    /// Variables that exist before the loop.
    pub outside: usize,
    pub at: Span,
}

impl Loop<'_> {
    /// Statements for before the loop, invariants, and what to say about them.
    pub fn invariants(self) -> (Vec<Stmt>, Vec<Expr>, Vec<Found>) {
        let (mut before, mut out, mut found) = (vec![], vec![], vec![]);
        let body: Vec<&Stmt> = self.body.iter().collect();
        let Some(tree) = run(&body, Env::new(), &mut PATHS.clone()) else { return (before, out, found) };
        let mut changed = vec![];
        assigned(self.body, &mut changed);
        let (index, list) = (self.index, self.list);
        let place = self.vars.len();
        self.vars.push(Var { name: " place".into(), ty: Ty::Int });
        // Says something about any item, so nothing in it may change with the loop.
        let about = |e: &Expr, but: Option<VarId>| {
            let moved = |e: &Expr| {
                let column = match &e.kind {
                    Kind::At(c, i) if *i == index => *c,
                    Kind::Item(l, c, i) if *l == list && matches!(i.kind, Kind::Var(v) if v == index) => *c,
                    _ => return None,
                };
                Some(Some(Expr { kind: Kind::At(column, place), ..e.clone() }))
            };
            let mut ok = true;
            // The loop proves that they are there where it needs them.
            let bare = bare(e)?;
            let e = replace(&bare, &moved)?;
            e.walk(&mut |e| match &e.kind {
                Kind::Var(v) => ok &= *v != index && (Some(*v) == but || !changed.contains(v)),
                // One item would lead to another one, and that to the next.
                Kind::Item(_, _, i) => i.walk(&mut |e| ok &= !matches!(e.kind, Kind::At(..))),
                _ => {}
            });
            Some(e).filter(|_| ok)
        };
        let every = |p: Expr| boolean(Kind::Every(list, Box::new(int(Kind::Var(index))), place, Box::new(p)));
        let cmp = |op, a: Expr, b: Expr| boolean(Kind::Cmp(op, Box::new(a), Box::new(b)));
        let mut say = |text: String, term: Option<Expr>| found.push(Found { span: self.at, text, term });

        let stays = simple(&tree.stays());
        if !matches!(stays.kind, Kind::Bool(true))
            && let Some(p) = about(&stays, None)
        {
            out.push(every(p));
            say("no item so far has left the loop".into(), None);
        }
        for &v in changed.iter().filter(|v| **v < self.outside) {
            let Var { name, ty } = self.vars[v].clone();
            // Without the condition, a division could be by zero.
            let divides = |e: &Expr| {
                let mut any = false;
                e.walk(&mut |e| any |= matches!(e.kind, Kind::Div(..)));
                any
            };
            let staying = tree.value(v, ty, true).filter(|e| !divides(e));
            let Some(value) = staying.or_else(|| tree.value(v, ty, false)) else { continue };
            let start = self.vars.len();
            let was = Expr { kind: Kind::Var(start), ty, span: Span::default() };
            let is = Expr { kind: Kind::Var(v), ty, span: Span::default() };
            let mut new = vec![];
            if matches!(value.kind, Kind::Var(w) if w == v) {
                new.push(cmp(Cmp::Eq, is, was));
                say(format!("`{name}` only changes when the loop is left"), None);
            } else if ty == Ty::Bool {
                let given = |b: bool| {
                    let with = |e: &Expr| matches!(e.kind, Kind::Var(w) if w == v).then(|| Some(boolean(Kind::Bool(b))));
                    replace(&value, &with).map(|e| simple(&e))
                };
                let (Some(on), Some(off)) = (given(true), given(false)) else { continue };
                let (all, any) = (matches!(off.kind, Kind::Bool(false)), matches!(on.kind, Kind::Bool(true)));
                let right = match (all, any) {
                    (true, false) => about(&on, None).map(|p| Kind::And(Box::new(was.clone()), Box::new(every(p)))),
                    (false, true) => about(&off, None).map(|p| Kind::Or(Box::new(was.clone()), Box::new(not(every(not(p)))))),
                    _ => None,
                };
                let Some(right) = right else { continue };
                new.push(cmp(Cmp::Eq, is, boolean(right)));
                say(format!("`{name}` says whether something holds for {} so far", if all { "all items" } else { "any item" }), None);
            } else if ty != Ty::Int {
                continue;
            } else if let Some(term) = added(&value, v).and_then(|t| about(&t, None)) {
                let sum = Sum { list, upto: int(Kind::Var(index)), place, term: term.clone(), step: None };
                let sum = Box::new(int(Kind::Sum(Box::new(sum))));
                new.push(cmp(Cmp::Eq, is, int(Kind::Arith(Arith::Add, Box::new(was.clone()), sum))));
                say(format!("`{name}` is a sum over the items so far"), Some(term));
            } else if let Some((larger, others)) = extreme(&value, v) {
                let (op, word) = if larger { (Cmp::Le, "largest") } else { (Cmp::Ge, "smallest") };
                let Some(others) = others.iter().map(|(w, t)| Some((about(w, None)?, about(t, None)?))).collect::<Option<Vec<_>>>() else { continue };
                new.push(cmp(op, was.clone(), is.clone()));
                let mut origin = cmp(Cmp::Eq, is.clone(), was.clone());
                for (when, t) in others {
                    let then = |e: Expr| simple(&boolean(Kind::Or(Box::new(not(when.clone())), Box::new(e))));
                    new.push(every(then(cmp(op, t.clone(), is.clone()))));
                    let one = not(every(then(cmp(Cmp::Ne, t, is.clone()))));
                    origin = boolean(Kind::Or(Box::new(origin), Box::new(one)));
                }
                new.push(origin);
                say(format!("`{name}` is the {word} value so far"), None);
            } else {
                continue;
            }
            self.vars.push(Var { name: format!("{name} at the start"), ty });
            before.push(Stmt::Set(start, Expr { kind: Kind::Var(v), ty, span: self.at }));
            out.extend(new);
        }
        (before, out.iter().map(|e| placed(e, self.at)).collect(), found)
    }
}
