//! Puts the code of called functions in place of the calls, to compare what a function
//! does as a whole. Nothing is taken from their contracts.

use crate::ast::*;

/// How many statements and conditions one function can grow by.
const MOST: usize = 2000;

type Res<T> = Result<T, String>;

/// The program where the function at `index` calls nothing.
pub fn inlined(prog: &Program, index: usize) -> Res<Program> {
    if prog.funcs[index].callees().is_empty() {
        return Ok(prog.clone());
    }
    let f = &prog.funcs[index];
    let mut at = Inline { prog, vars: f.vars.clone(), open: vec![index], left: MOST };
    let body = at.stmts(&f.body)?;
    let mut left = false;
    each_expr(&body, &mut |e| left |= calls(e));
    if left {
        return Err("a call in this place is not supported here yet".into());
    }
    let vars = at.vars;
    let mut out = prog.clone();
    (out.funcs[index].body, out.funcs[index].vars) = (body, vars);
    Ok(out)
}

struct Inline<'p> {
    prog: &'p Program,
    vars: Vec<Var>,
    /// The functions that this code is in.
    open: Vec<usize>,
    left: usize,
}

fn calls(e: &Expr) -> bool {
    let mut found = false;
    e.walk(&mut |e| found |= matches!(e.kind, Kind::Call(..)));
    found
}

fn var(v: VarId, ty: Ty, span: Span) -> Expr {
    Expr { kind: Kind::Var(v), ty, span }
}

fn truth(value: bool, span: Span) -> Expr {
    Expr { kind: Kind::Bool(value), ty: Ty::Bool, span }
}

fn not(e: Expr) -> Expr {
    let span = e.span;
    Expr { kind: Kind::Not(Box::new(e)), ty: Ty::Bool, span }
}

/// Whether a `return` is somewhere in there.
fn returns(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Return(..) => true,
        Stmt::If(_, a, b, _) => returns(a) || returns(b.as_deref().unwrap_or_default()),
        Stmt::Block(b) => returns(b),
        Stmt::While(w) => returns(&w.body) || returns(&w.update),
        _ => false,
    })
}

impl Inline<'_> {
    fn new_var(&mut self, name: &str, ty: Ty) -> VarId {
        self.vars.push(Var { name: name.into(), ty });
        self.vars.len() - 1
    }

    fn grow(&mut self) -> Res<()> {
        self.left = self.left.checked_sub(1).ok_or("it is too large together with the functions that it calls")?;
        Ok(())
    }

    fn stmts(&mut self, stmts: &[Stmt]) -> Res<Vec<Stmt>> {
        let mut out = vec![];
        for s in stmts {
            self.grow()?;
            let s = match s {
                Stmt::Set(v, e) => Stmt::Set(*v, self.expr(e, &mut out)?),
                Stmt::Call(all, e) => {
                    let Kind::Call(i, args, _) = &e.kind else { unreachable!("only for calls") };
                    let results = self.call(*i, args, e.span, &mut out)?;
                    for (&v, r) in all.iter().zip(results) {
                        out.push(Stmt::Set(v, var(r, self.vars[r].ty, e.span)));
                    }
                    continue;
                }
                Stmt::Map(m) => {
                    let mut m = m.clone();
                    let by = match &mut m.by {
                        Some(Order::By(key, _)) => Some(key),
                        _ => None,
                    };
                    for e in m.only.iter_mut().chain(&mut m.values).chain(by) {
                        *e = self.inside(e)?;
                    }
                    Stmt::Map(m)
                }
                Stmt::Join(j) => {
                    let mut j = j.clone();
                    for p in &mut j.pieces {
                        match p {
                            Piece::One(only, all) => {
                                let always = only.is_none();
                                if let Some(only) = only {
                                    *only = self.expr(only, &mut out)?;
                                }
                                for e in all {
                                    *e = if always { self.expr(e, &mut out)? } else { self.inside(e)? };
                                }
                            }
                            Piece::Part { from, upto, .. } => {
                                *from = self.expr(from, &mut out)?;
                                *upto = self.expr(upto, &mut out)?;
                            }
                            Piece::Split(text, _) => *text = self.expr(text, &mut out)?,
                        }
                    }
                    Stmt::Join(j)
                }
                Stmt::If(c, a, b, span) => {
                    let c = self.expr(c, &mut out)?;
                    let a = self.stmts(a)?;
                    let b = b.as_ref().map(|b| self.stmts(b)).transpose()?;
                    Stmt::If(c, a, b, *span)
                }
                Stmt::Block(b) => Stmt::Block(self.stmts(b)?),
                Stmt::Return(all, span) => {
                    let all = all.iter().map(|e| self.expr(e, &mut out)).collect::<Res<_>>()?;
                    Stmt::Return(all, *span)
                }
                Stmt::While(w) => {
                    let mut w = w.clone();
                    // It is computed again and again, so nothing can go before it.
                    w.cond = self.inside(&w.cond)?;
                    // Those that the tool found itself may ask functions as well. Without one
                    // less may be proved, but nothing wrong.
                    w.invariants = w.invariants.iter().filter_map(|e| self.claim(e)).collect();
                    w.body = self.stmts(&w.body)?;
                    w.update = self.stmts(&w.update)?;
                    Stmt::While(w)
                }
                Stmt::Throw(_) | Stmt::Assert(_) | Stmt::Break(_) | Stmt::Continue(_) => s.clone(),
            };
            out.push(s);
        }
        Ok(out)
    }

    /// The same value after what is put into `out`. Whatever is only computed under
    /// some condition stays under it.
    fn expr(&mut self, e: &Expr, out: &mut Vec<Stmt>) -> Res<Expr> {
        if !calls(e) {
            return Ok(e.clone());
        }
        let span = e.span;
        let mut new = e.clone();
        match &mut new.kind {
            Kind::Call(i, args, n) => {
                let r = self.call(*i, args, span, out)?[*n];
                return Ok(var(r, self.vars[r].ty, span));
            }
            Kind::And(a, b) | Kind::Or(a, b) if calls(b) => {
                let and = matches!(e.kind, Kind::And(..));
                let t = self.new_var("", Ty::Bool);
                let first = self.expr(a, out)?;
                out.push(Stmt::Set(t, first));
                let mut then = vec![];
                let second = self.expr(b, &mut then)?;
                then.push(Stmt::Set(t, second));
                let first = var(t, Ty::Bool, span);
                out.push(Stmt::If(if and { first.clone() } else { not(first.clone()) }, then, None, span));
                return Ok(first);
            }
            Kind::Ite(c, a, b) if calls(a) || calls(b) => {
                let t = self.new_var("", e.ty);
                let c = self.expr(c, out)?;
                let (mut then, mut other) = (vec![], vec![]);
                let a = self.expr(a, &mut then)?;
                then.push(Stmt::Set(t, a));
                let b = self.expr(b, &mut other)?;
                other.push(Stmt::Set(t, b));
                out.push(Stmt::If(c, then, Some(other), span));
                return Ok(var(t, e.ty, span));
            }
            Kind::Every(_, upto, _, holds) | Kind::Count(_, upto, _, holds) | Kind::First(_, upto, _, holds) => {
                **upto = self.expr(upto, out)?;
                **holds = self.inside(holds)?;
            }
            Kind::Sum(s) => {
                s.upto = self.expr(&s.upto, out)?;
                s.term = self.inside(&s.term)?;
                if let Some(step) = &mut s.step {
                    step.start = self.expr(&step.start, out)?;
                    step.value = self.inside(&step.value)?;
                }
            }
            Kind::Pick(key, rows, last) => {
                **key = self.expr(key, out)?;
                if rows.iter().any(|(a, b)| calls(a) || calls(b)) || calls(last) {
                    return Err("a call in this place is not supported here yet".into());
                }
            }
            Kind::Needs(there, value) => {
                **there = self.expr(there, out)?;
                **value = self.inside(value)?;
            }
            _ => {
                for c in new.children_mut() {
                    *c = self.expr(c, out)?;
                }
            }
        }
        Ok(new)
    }

    /// The code of a function, and the variables with its results after that.
    fn call(&mut self, index: usize, args: &[Expr], span: Span, out: &mut Vec<Stmt>) -> Res<Vec<VarId>> {
        let args = args.iter().map(|a| self.expr(a, out)).collect::<Res<Vec<_>>>()?;
        self.enter(index)?;
        let f = &self.prog.funcs[index];
        let lists: Vec<VarId> = f.lists.iter().flat_map(|l| l.columns.iter().chain([&l.length])).copied().collect();
        let base = self.vars.len();
        self.vars.extend(f.vars.iter().cloned());
        let mut to: Vec<VarId> = (0..f.vars.len()).map(|v| base + v).collect();
        for (&p, a) in f.params.iter().zip(args) {
            match a.kind {
                // A list is never assigned to.
                Kind::Var(v) if lists.contains(&p) => to[p] = v,
                _ if lists.contains(&p) => return Err(format!("the list that `{}` gets is not supported here", f.name)),
                _ => out.push(Stmt::Set(to[p], a)),
            }
        }
        let mut body: Vec<Stmt> = f.requires[f.given..].iter().map(|r| Stmt::If(not(r.clone()), vec![Stmt::Throw(r.span)], None, r.span)).collect();
        body.extend(f.body.iter().cloned());
        renamed(&mut body, &to);
        let body = self.stmts(&body)?;
        let mut results = vec![];
        for (name, ty) in &f.results {
            let r = self.new_var(name, *ty);
            // It has a value on every path, for the sake of those that go on.
            let kind = match ty {
                Ty::Int => Kind::Int(0),
                Ty::Bool => Kind::Bool(false),
                Ty::Column(_) => return Err(format!("`{}` returns a list, and calls of such functions are not supported here yet", f.name)),
                Ty::Text(_) => {
                    let first = ty.members().into_iter().find(|&t| t < self.prog.texts.len()).ok_or("a text is not supported here")?;
                    Kind::Text(first, self.prog.texts[first].clone())
                }
            };
            out.push(Stmt::Set(r, Expr { kind, ty: *ty, span }));
            results.push(r);
        }
        let done = self.new_var("", Ty::Bool);
        out.push(Stmt::Set(done, truth(false, span)));
        let mut to = Ends { results: &results, done, name: &f.name, left: &mut self.left };
        let (body, ends) = to.flat(body, false)?;
        if !ends {
            return Err(format!("`{}` does not return on every path", f.name));
        }
        out.push(Stmt::Block(body));
        self.open.pop();
        Ok(results)
    }

    /// The same claim without calls, if it can be said like that.
    fn claim(&mut self, e: &Expr) -> Option<Expr> {
        let open = self.open.len();
        let e = self.inside(e).ok();
        self.open.truncate(open);
        e
    }

    fn enter(&mut self, index: usize) -> Res<()> {
        self.grow()?;
        let f = &self.prog.funcs[index];
        if self.open.contains(&index) {
            return Err(format!("`{}` calls itself", f.name));
        }
        self.open.push(index);
        Ok(())
    }

    /// The same where nothing can go before it: only for functions that are one
    /// expression, with conditions.
    fn inside(&mut self, e: &Expr) -> Res<Expr> {
        if !calls(e) {
            return Ok(e.clone());
        }
        let mut new = e.clone();
        let Kind::Call(index, args, n) = &mut new.kind else {
            for c in new.children_mut() {
                *c = self.inside(c)?;
            }
            return Ok(new);
        };
        let args = args.iter().map(|a| self.inside(a)).collect::<Res<Vec<_>>>()?;
        self.enter(*index)?;
        let f = &self.prog.funcs[*index];
        let why = || format!("`{}` is called for each item or in the condition of a loop, which is only supported here for simple functions", f.name);
        // They may be needed twice or not at all.
        let plain = |e: &Expr| matches!(e.kind, Kind::Var(_) | Kind::At(..) | Kind::Int(_) | Kind::Bool(_) | Kind::Text(..));
        if !args.iter().all(plain) || !f.lists.is_empty() || f.requires.len() > f.given {
            return Err(why());
        }
        let body: Vec<&Stmt> = f.body.iter().collect();
        let mut value = self.value(&body, *n)?.ok_or_else(why)?;
        fill(&mut value, &f.params, &args);
        let value = self.inside(&value)?;
        self.open.pop();
        Ok(value)
    }

    fn value(&mut self, stmts: &[&Stmt], n: usize) -> Res<Option<Expr>> {
        self.grow()?;
        let Some((first, rest)) = stmts.split_first() else { return Ok(None) };
        let then = |inner: &'_ [Stmt], rest: &[&Stmt]| -> Vec<Stmt> { inner.iter().chain(rest.iter().copied()).cloned().collect() };
        Ok(match first {
            Stmt::Return(all, _) => {
                let mut asks = false;
                all[n].walk(&mut |e| asks |= matches!(e.kind, Kind::Every(..) | Kind::Count(..) | Kind::First(..) | Kind::Sum(_) | Kind::Item(..) | Kind::Glue(_)));
                (!asks).then(|| all[n].clone())
            }
            Stmt::Block(b) => self.value(&then(b, rest).iter().collect::<Vec<_>>(), n)?,
            Stmt::If(c, a, b, span) => {
                let a = self.value(&then(a, rest).iter().collect::<Vec<_>>(), n)?;
                let b = self.value(&then(b.as_deref().unwrap_or_default(), rest).iter().collect::<Vec<_>>(), n)?;
                a.zip(b).and_then(|(a, b)| {
                    let ty = a.ty.or(b.ty)?;
                    Some(Expr { kind: Kind::Ite(Box::new(c.clone()), Box::new(a), Box::new(b)), ty, span: *span })
                })
            }
            _ => None,
        })
    }
}

/// Puts the arguments in place of the parameters.
fn fill(e: &mut Expr, params: &[VarId], args: &[Expr]) {
    if let Kind::Var(v) = e.kind {
        let n = params.iter().position(|p| *p == v).expect("it has no other variables");
        let span = e.span;
        *e = Expr { span, ..args[n].clone() };
        return;
    }
    for c in e.children_mut() {
        fill(c, params, args);
    }
}

/// Turns `return` into assignments.
struct Ends<'a> {
    results: &'a [VarId],
    /// Whether it has returned, for the code that comes after a loop or a condition.
    done: VarId,
    name: &'a str,
    left: &'a mut usize,
}

impl Ends<'_> {
    /// Whether no path gets to the end is known as well, but only outside of loops.
    fn flat(&mut self, stmts: Vec<Stmt>, looped: bool) -> Res<(Vec<Stmt>, bool)> {
        *self.left = self.left.checked_sub(1 + stmts.len()).ok_or_else(|| format!("`{}` is too large to be compared where it is called", self.name))?;
        let mut out = vec![];
        let mut rest = stmts.into_iter();
        while let Some(s) = rest.next() {
            match s {
                Stmt::Throw(_) => {
                    out.push(s);
                    return Ok((out, true));
                }
                Stmt::Return(all, span) => {
                    for (&r, e) in self.results.iter().zip(all) {
                        out.push(Stmt::Set(r, e));
                    }
                    out.push(Stmt::Set(self.done, truth(true, span)));
                    if looped {
                        out.push(Stmt::Break(span));
                    }
                    return Ok((out, true));
                }
                Stmt::Block(b) if returns(&b) => rest = b.into_iter().chain(rest).collect::<Vec<_>>().into_iter(),
                Stmt::If(c, a, b, span) if returns(&a) || returns(b.as_deref().unwrap_or_default()) => {
                    let b = b.unwrap_or_default();
                    if looped {
                        out.push(Stmt::If(c, self.flat(a, true)?.0, Some(self.flat(b, true)?.0), span));
                        continue;
                    }
                    let rest: Vec<Stmt> = rest.collect();
                    let (first, second) = (returns(&a), returns(&b));
                    let (a, x) = self.flat(a, false)?;
                    // What follows is written once: lists in there are made only once.
                    if x && !second {
                        let (b, ends) = self.flat(b.into_iter().chain(rest).collect(), false)?;
                        out.push(Stmt::If(c, a, Some(b), span));
                        return Ok((out, ends));
                    }
                    let (b, y) = self.flat(b, false)?;
                    if y && !first {
                        let (a, ends) = self.flat(a.into_iter().chain(rest).collect(), false)?;
                        out.push(Stmt::If(c, a, Some(b), span));
                        return Ok((out, ends));
                    }
                    out.push(Stmt::If(c, a, Some(b), span));
                    if x && y {
                        return Ok((out, true));
                    }
                    let (then, ends) = self.flat(rest, false)?;
                    out.push(Stmt::If(not(var(self.done, Ty::Bool, span)), then, None, span));
                    return Ok((out, ends));
                }
                Stmt::While(mut w) if returns(&w.body) || returns(&w.update) => {
                    let span = w.span;
                    let done = var(self.done, Ty::Bool, span);
                    w.body = self.flat(w.body, true)?.0;
                    w.update = self.flat(w.update, true)?.0;
                    w.invariants.push(not(done.clone()));
                    out.push(Stmt::While(w));
                    if looped {
                        out.push(Stmt::If(done, vec![Stmt::Break(span)], None, span));
                        continue;
                    }
                    let (then, ends) = self.flat(rest.collect(), false)?;
                    out.push(Stmt::If(not(done), then, None, span));
                    return Ok((out, ends));
                }
                s => out.push(s),
            }
        }
        Ok((out, false))
    }
}

fn renamed(stmts: &mut [Stmt], to: &[VarId]) {
    let all = |vs: &mut Vec<VarId>| vs.iter_mut().for_each(|v| *v = to[*v]);
    for s in stmts {
        match s {
            Stmt::Set(v, e) => {
                *v = to[*v];
                rename(e, to);
            }
            Stmt::Call(vs, e) => {
                all(vs);
                rename(e, to);
            }
            Stmt::Map(m) => {
                all(&mut m.new);
                (m.list, m.place) = (to[m.list], to[m.place]);
                m.only.iter_mut().chain(&mut m.values).for_each(|e| rename(e, to));
                if let Some(Order::By(key, _)) = &mut m.by {
                    rename(key, to);
                }
            }
            Stmt::Join(j) => {
                all(&mut j.new);
                for p in &mut j.pieces {
                    match p {
                        Piece::One(only, es) => only.iter_mut().chain(es).for_each(|e| rename(e, to)),
                        Piece::Part { list, columns, from, upto } => [list, from, upto].into_iter().chain(columns).for_each(|e| rename(e, to)),
                        Piece::Split(text, _) => rename(text, to),
                    }
                }
            }
            Stmt::If(c, a, b, _) => {
                rename(c, to);
                renamed(a, to);
                renamed(b.as_deref_mut().unwrap_or_default(), to);
            }
            Stmt::Block(b) => renamed(b, to),
            Stmt::Return(es, _) => es.iter_mut().for_each(|e| rename(e, to)),
            Stmt::Assert(e) => rename(e, to),
            Stmt::While(w) => {
                rename(&mut w.cond, to);
                rename(&mut w.decreases, to);
                w.invariants.iter_mut().for_each(|e| rename(e, to));
                renamed(&mut w.body, to);
                renamed(&mut w.update, to);
            }
            Stmt::Throw(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

fn rename(e: &mut Expr, to: &[VarId]) {
    match &mut e.kind {
        Kind::Var(v) | Kind::Upto(v, _) => *v = to[*v],
        Kind::At(a, b) | Kind::Item(a, b, _) | Kind::Every(a, _, b, _) | Kind::Count(a, _, b, _) | Kind::First(a, _, b, _) => (*a, *b) = (to[*a], to[*b]),
        Kind::Glue(g) => (g.list, g.column, g.place) = (to[g.list], to[g.column], to[g.place]),
        Kind::Sum(s) => {
            (s.list, s.place) = (to[s.list], to[s.place]);
            if let Some(step) = &mut s.step {
                step.sum = to[step.sum];
            }
        }
        _ => {}
    }
    e.children_mut().into_iter().for_each(|c| rename(c, to));
}
