//! What has to be true of the parameters for each step of a function to work.
//!
//! The function is followed along every path with its parameters left open.
//! Values that cannot be written in terms of the parameters are unknown.

use crate::ast::*;

pub struct Need {
    pub fail: Fail,
    pub span: Span,
    /// Known conditions under which this step is reached.
    pub guard: Vec<Expr>,
    /// Must hold there; `None` if it depends on something unknown.
    goal: Option<Expr>,
}

const PATHS: usize = 32;
const SIZE: usize = 40;

type Env = Vec<Option<Expr>>;
/// Conditions passed on the way; unknown ones are left out.
type Guard = Vec<Expr>;

struct Walk<'a> {
    prog: &'a Program,
    out: Vec<Need>,
    /// Whether the function says when it throws.
    throws: bool,
}

pub fn needs(prog: &Program, index: usize) -> Vec<Need> {
    let f = &prog.funcs[index];
    let mut env: Env = vec![None; f.vars.len()];
    for &p in &f.params {
        let span = Span::default();
        env[p] = Some(Expr { kind: Kind::Var(p), ty: f.vars[p].ty, span });
    }
    let mut w = Walk { prog, out: vec![], throws: !f.throws.is_empty() };
    w.exec(&f.body, vec![(env, vec![])]);
    w.out
}

impl Need {
    /// The condition by itself, which is easier to read but also applies to
    /// calls that never get to this step.
    pub fn plain(&self) -> Option<Expr> {
        let goal = self.goal.clone()?;
        if matches!(goal.kind, Kind::Bool(false)) { None } else { Some(goal) }
    }

    /// The condition only for calls that do get to this step.
    pub fn guarded(&self) -> Option<Expr> {
        let goal = self.goal.clone()?;
        let mut parts: Vec<Expr> = self.guard.iter().map(negate).collect();
        if !matches!(goal.kind, Kind::Bool(false)) {
            parts.push(goal);
        }
        parts.into_iter().reduce(|a, b| boolean(Kind::Or(Box::new(a), Box::new(b))))
    }
}

fn boolean(kind: Kind) -> Expr {
    Expr { kind, ty: Ty::Bool, span: Span::default() }
}

fn negate(e: &Expr) -> Expr {
    boolean(match &e.kind {
        Kind::Bool(b) => Kind::Bool(!b),
        Kind::Not(a) => return (**a).clone(),
        Kind::Cmp(op, a, b) => Kind::Cmp(op.negate(), a.clone(), b.clone()),
        Kind::And(a, b) => Kind::Or(Box::new(negate(a)), Box::new(negate(b))),
        Kind::Or(a, b) => Kind::And(Box::new(negate(a)), Box::new(negate(b))),
        _ => Kind::Not(Box::new(e.clone())),
    })
}

fn size(e: &Expr) -> usize {
    1 + e.children().into_iter().map(size).sum::<usize>()
}

/// Replaces variables; unknown if one of them is.
fn substitute(e: &Expr, env: &Env) -> Option<Expr> {
    let sub = |e: &Expr| substitute(e, env).map(Box::new);
    let all = |v: &[Expr]| v.iter().map(|e| substitute(e, env)).collect::<Option<Vec<_>>>();
    let kind = match &e.kind {
        Kind::Var(v) => return env[*v].clone(),
        Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) => e.kind.clone(),
        Kind::Neg(a) => Kind::Neg(sub(a)?),
        Kind::Not(a) => Kind::Not(sub(a)?),
        Kind::Abs(a) => Kind::Abs(sub(a)?),
        Kind::Length(a) => Kind::Length(sub(a)?),
        Kind::Digits(a) => Kind::Digits(sub(a)?),
        Kind::Changed(how, a) => Kind::Changed(*how, sub(a)?),
        Kind::Concat(a, b) => Kind::Concat(sub(a)?, sub(b)?),
        Kind::Within(at, a, b) => Kind::Within(*at, sub(a)?, sub(b)?),
        Kind::IndexOf(a, b) => Kind::IndexOf(sub(a)?, sub(b)?),
        Kind::Repeat(a, b) => Kind::Repeat(sub(a)?, sub(b)?),
        Kind::Swap(all, a, old, new) => Kind::Swap(*all, sub(a)?, old.clone(), new.clone()),
        Kind::Arith(op, a, b) => Kind::Arith(*op, sub(a)?, sub(b)?),
        Kind::Bits(op, a, b) => Kind::Bits(*op, sub(a)?, sub(b)?),
        Kind::Div(op, a, b) => Kind::Div(*op, sub(a)?, sub(b)?),
        Kind::Real(op, how, v) => Kind::Real(*op, how.clone(), v.iter().map(|e| substitute(e, env)).collect::<Option<_>>()?),
        Kind::Cmp(op, a, b) => Kind::Cmp(*op, sub(a)?, sub(b)?),
        Kind::Needs(_, a) | Kind::Place(a, _) => return substitute(a, env),
        Kind::And(a, b) => Kind::And(sub(a)?, sub(b)?),
        Kind::Or(a, b) => Kind::Or(sub(a)?, sub(b)?),
        Kind::Ite(c, a, b) => Kind::Ite(sub(c)?, sub(a)?, sub(b)?),
        Kind::Pick(key, rows, last) => {
            let rows = rows.iter().map(|(k, v)| Some((k.clone(), substitute(v, env)?))).collect::<Option<_>>()?;
            Kind::Pick(sub(key)?, rows, sub(last)?)
        }
        Kind::Min(v) => Kind::Min(all(v)?),
        Kind::Max(v) => Kind::Max(all(v)?),
        Kind::IsInt(v) => Kind::IsInt(all(v)?),
        // The names in there are only for the list.
        Kind::Call(..) | Kind::At(..) | Kind::Every(..) | Kind::First(..) | Kind::Count(..) | Kind::Sum(_) | Kind::Glue(_) => return None,
        Kind::Item(..) | Kind::Upto(..) | Kind::Letter(Outside::Fails, ..) => return None,
        Kind::Pad(at, a, n, fill) => Kind::Pad(*at, sub(a)?, sub(n)?, fill.clone()),
        Kind::Letter(o, a, i) => Kind::Letter(*o, sub(a)?, sub(i)?),
        Kind::Slice(a, i, j) => Kind::Slice(sub(a)?, sub(i)?, match j {
            Some(j) => Some(sub(j)?),
            None => None,
        }),
    };
    let e = Expr { kind, ty: e.ty, span: Span::default() };
    (size(&e) <= SIZE).then_some(e)
}

impl Walk<'_> {
    fn need(&mut self, fail: Fail, span: Span, guard: &Guard, goal: Option<Expr>) {
        self.out.push(Need { fail, span, guard: guard.clone(), goal });
    }

    /// Records what `e` and its parts need, in the order they are computed.
    fn expr(&mut self, e: &Expr, env: &Env, guard: &Guard) {
        let given = |c: Option<Expr>| {
            let mut g = guard.clone();
            g.extend(c);
            g
        };
        match &e.kind {
            Kind::And(a, b) => {
                self.expr(a, env, guard);
                self.expr(b, env, &given(substitute(a, env)));
                return;
            }
            Kind::Or(a, b) => {
                self.expr(a, env, guard);
                self.expr(b, env, &given(substitute(a, env).map(|a| negate(&a))));
                return;
            }
            Kind::Ite(c, a, b) => {
                self.expr(c, env, guard);
                let c = substitute(c, env);
                self.expr(a, env, &given(c.clone()));
                self.expr(b, env, &given(c.map(|c| negate(&c))));
                return;
            }
            _ => {}
        }
        for c in e.children() {
            self.expr(c, env, guard);
        }
        match &e.kind {
            Kind::Arith(..) => {
                let goal = substitute(e, env).map(|e| boolean(Kind::IsInt(vec![e])));
                self.need(Fail::Overflow, e.span, guard, goal);
            }
            Kind::Div(op, a, b) => {
                let zero = Expr { kind: Kind::Int(0), ty: Ty::Int, span: Span::default() };
                let goal = substitute(b, env)
                    .map(|b| boolean(Kind::Cmp(Cmp::Ne, Box::new(b), Box::new(zero))));
                self.need(Fail::DivByZero, e.span, guard, goal);
                if *op == Div::Round {
                    let two = Expr { kind: Kind::Int(2), ty: Ty::Int, span: Span::default() };
                    let goal = substitute(a, env).map(|a| {
                        let twice = Kind::Arith(Arith::Mul, Box::new(two), Box::new(a));
                        boolean(Kind::IsInt(vec![Expr { kind: twice, ty: Ty::Int, span: Span::default() }]))
                    });
                    self.need(Fail::Round, e.span, guard, goal);
                }
            }
            Kind::Real(_, how, v) => {
                // What is divided by, if it is one number.
                fn divisors(r: &Real, out: &mut Vec<usize>) {
                    if let Real::Step(op, a, b) = r {
                        divisors(a, out);
                        divisors(b, out);
                        if let (Calc::Div, Real::Whole(i)) = (op, &**b) {
                            out.push(*i);
                        }
                    }
                }
                let mut all = vec![];
                divisors(how, &mut all);
                for i in all {
                    let zero = Expr { kind: Kind::Int(0), ty: Ty::Int, span: Span::default() };
                    let goal = substitute(&v[i], env).map(|b| boolean(Kind::Cmp(Cmp::Ne, Box::new(b), Box::new(zero))));
                    self.need(Fail::DivByZero, e.span, guard, goal);
                }
            }
            Kind::Needs(there, _) => self.need(Fail::Missing, e.span, guard, substitute(there, env)),
            Kind::Place(i, all) => {
                let compared = |op, i: &Expr, n| {
                    let n = Expr { kind: Kind::Int(n), ty: Ty::Int, span: Span::default() };
                    boolean(Kind::Cmp(op, Box::new(i.clone()), Box::new(n)))
                };
                let goal = substitute(i, env).map(|i| match all {
                    Entries::First(length) => {
                        boolean(Kind::And(Box::new(compared(Cmp::Ge, &i, 0)), Box::new(compared(Cmp::Lt, &i, *length))))
                    }
                    Entries::These(all) => {
                        let one = all.iter().map(|&n| compared(Cmp::Eq, &i, n));
                        one.reduce(|a, b| boolean(Kind::Or(Box::new(a), Box::new(b)))).expect("at least one")
                    }
                });
                self.need(Fail::Missing, e.span, guard, goal);
            }
            Kind::Letter(Outside::Fails, a, i) => {
                let int = |kind| Box::new(Expr { kind, ty: Ty::Int, span: Span::default() });
                let goal = substitute(a, env).zip(substitute(i, env)).map(|(a, i)| {
                    let first = boolean(Kind::Cmp(Cmp::Ge, Box::new(i.clone()), int(Kind::Int(0))));
                    let last = boolean(Kind::Cmp(Cmp::Lt, Box::new(i), int(Kind::Length(Box::new(a)))));
                    boolean(Kind::And(Box::new(first), Box::new(last)))
                });
                self.need(Fail::Missing, e.span, guard, goal);
            }
            Kind::Repeat(_, n) => {
                let goal = substitute(n, env).map(|n| {
                    let zero = Expr { kind: Kind::Int(0), ty: Ty::Int, span: Span::default() };
                    boolean(Kind::Cmp(Cmp::Ge, Box::new(n), Box::new(zero)))
                });
                self.need(Fail::Repeat, e.span, guard, goal);
            }
            Kind::Item(list, _, i) => {
                let int = |kind| Box::new(Expr { kind, ty: Ty::Int, span: Span::default() });
                let goal = substitute(i, env).zip(env[*list].clone()).map(|(i, length)| {
                    // `list.length > 2` for `list[2]`.
                    if matches!(i.kind, Kind::Int(0..)) {
                        return boolean(Kind::Cmp(Cmp::Gt, Box::new(length), Box::new(i)));
                    }
                    let first = boolean(Kind::Cmp(Cmp::Ge, Box::new(i.clone()), int(Kind::Int(0))));
                    let last = boolean(Kind::Cmp(Cmp::Lt, Box::new(i), Box::new(length)));
                    boolean(Kind::And(Box::new(first), Box::new(last)))
                });
                self.need(Fail::Place, e.span, guard, goal);
            }
            Kind::Call(i, args, _) => {
                let callee = &self.prog.funcs[*i];
                let mut inner: Env = vec![None; callee.vars.len()];
                for (&p, a) in callee.params.iter().zip(args) {
                    inner[p] = substitute(a, env);
                }
                for (n, r) in callee.requires.iter().enumerate() {
                    self.need(Fail::CallRequires(*i, n), e.span, guard, substitute(r, &inner));
                }
                for (n, t) in callee.throws.iter().enumerate() {
                    self.need(Fail::CallThrows(*i, n), e.span, guard, substitute(t, &inner).map(|t| negate(&t)));
                }
            }
            _ => {}
        }
    }

    /// Follows every state through the statements; returns those that get to
    /// the end. Too many paths are cut off, which only makes needs go missing.
    fn exec(&mut self, stmts: &[Stmt], mut states: Vec<(Env, Guard)>) -> Vec<(Env, Guard)> {
        for s in stmts {
            let mut next = vec![];
            for (mut env, guard) in states {
                match s {
                    Stmt::Set(v, e) => {
                        self.expr(e, &env, &guard);
                        env[*v] = substitute(e, &env);
                        next.push((env, guard));
                    }
                    Stmt::Call(all, e) => {
                        self.expr(e, &env, &guard);
                        for &v in all {
                            env[v] = None;
                        }
                        next.push((env, guard));
                    }
                    Stmt::Map(m) => {
                        m.new.iter().for_each(|&v| env[v] = None);
                        next.push((env, guard));
                    }
                    Stmt::Join(j) => {
                        for p in &j.pieces {
                            let mut inside = guard.clone();
                            if let Piece::One(Some(only), _) = p {
                                inside.extend(substitute(only, &env));
                            }
                            p.exprs().into_iter().for_each(|e| self.expr(e, &env, &inside));
                        }
                        j.new.iter().for_each(|&v| env[v] = None);
                        next.push((env, guard));
                    }
                    Stmt::Return(all, _) => all.iter().for_each(|e| self.expr(e, &env, &guard)),
                    // What its `throws` says is for whoever wrote it.
                    Stmt::Throw(_) if self.throws => {}
                    Stmt::Throw(span) => {
                        self.need(Fail::Throw, *span, &guard, Some(boolean(Kind::Bool(false))));
                    }
                    Stmt::Assert(e) => {
                        self.need(Fail::Assert, e.span, &guard, substitute(e, &env));
                        next.push((env, guard));
                    }
                    // What follows the loop starts from unknown values anyway.
                    Stmt::Break(_) | Stmt::Continue(_) => {}
                    Stmt::Block(b) => next.extend(self.exec(b, vec![(env, guard)])),
                    Stmt::If(c, then, other, _) => {
                        self.expr(c, &env, &guard);
                        let c = substitute(c, &env);
                        let (mut yes, mut no) = (guard.clone(), guard);
                        no.extend(c.as_ref().map(negate));
                        yes.extend(c);
                        next.extend(self.exec(then, vec![(env.clone(), yes)]));
                        next.extend(self.exec(other.as_deref().unwrap_or_default(), vec![(env, no)]));
                    }
                    Stmt::While(w) => {
                        let mut inside = guard.clone();
                        // No iteration happens unless the first one does.
                        inside.extend(substitute(&w.cond, &env));
                        for v in w.changed() {
                            env[v] = None;
                        }
                        self.expr(&w.cond, &env, &guard);
                        let end = self.exec(&w.body, vec![(env.clone(), inside)]);
                        self.exec(&w.update, end);
                        next.push((env, guard));
                    }
                }
            }
            next.truncate(PATHS);
            states = next;
        }
        states
    }
}

/// A text as it is written in the source.
pub fn quoted(s: &str) -> String {
    serde_json::to_string(s).expect("a string can always be written")
}

/// Writes an expression over the variables of `f` as source text.
pub fn show(f: &Func, e: &Expr) -> String {
    text(f, e, 0)
}

/// Whether `c` says that everything around the variable `a` is there.
fn is_choice(f: &Func, c: &Expr, a: &Expr) -> bool {
    let Kind::Var(v) = a.kind else { return false };
    let mut asked = vec![];
    let mut todo = vec![c];
    while let Some(e) = todo.pop() {
        match &e.kind {
            Kind::Var(v) => asked.push(*v),
            Kind::And(a, b) => todo.extend([&**a, &**b]),
            _ => return false,
        }
    }
    let around: Vec<_> = f.maybes.iter().filter(|m| m.values.contains(&v)).map(|m| m.there).collect();
    if f.maybes.iter().any(|m| m.kinds.is_some() && m.values.contains(&v)) {
        return false;
    }
    !around.is_empty() && asked.len() == around.len() && around.iter().all(|v| asked.contains(v))
}

/// `x === undefined`, or the opposite.
pub fn presence(f: &Func, m: &Maybe, op: &str) -> String {
    if let Some(kinds) = &m.kinds {
        let tag = crate::ast::in_source(&f.vars[m.there].name).replace('!', "");
        let there = op == "!==";
        if kinds.texts.is_empty() {
            return if kinds.has(1) == there { tag } else { format!("!{tag}") };
        }
        let one = |t: &std::rc::Rc<str>| format!("{tag} {} {}", if there { "===" } else { "!==" }, quoted(t));
        let all: Vec<_> = kinds.texts.iter().map(one).collect();
        return match there && all.len() > 1 {
            true => format!("({})", all.join(" || ")),
            false => all.join(" && "),
        };
    }
    format!("{} {op} {}", crate::ast::in_source(Maybe::path(&f.vars[m.there].name)).replace('!', ""), m.absent.text())
}

/// Adds parentheses when the expression binds weaker than `min`.
fn text(f: &Func, e: &Expr, min: u8) -> String {
    let list = |v: &[Expr]| v.iter().map(|e| text(f, e, 0)).collect::<Vec<_>>().join(", ");
    let binary = |op: &str, level: u8, a: &Expr, b: &Expr| {
        (level, format!("{} {op} {}", text(f, a, level), text(f, b, level + 1)))
    };
    let (level, s) = match &e.kind {
        Kind::Int(n) => (if *n < 0 { 7 } else { 9 }, n.to_string()),
        Kind::Bool(b) => (9, b.to_string()),
        Kind::Text(_, s) => (9, quoted(s)),
        Kind::Var(v) => match f.maybes.iter().find(|m| m.there == *v && m.kinds.is_none()) {
            Some(m) => (3, presence(f, m, "!==")),
            None => (9, crate::ast::in_source(&f.vars[*v].name)),
        },
        Kind::Not(a) if matches!(a.kind, Kind::Var(v) if f.maybes.iter().any(|m| m.there == v && m.kinds.is_none())) => {
            let m = f.maybes.iter().find(|m| matches!(a.kind, Kind::Var(v) if m.there == v && m.kinds.is_none())).expect("just seen");
            (3, presence(f, m, "==="))
        }
        // `x?.y ?? other`, which cannot stand beside `||` without parentheses.
        Kind::Ite(c, a, b) if is_choice(f, c, a) => {
            let Kind::Var(a) = a.kind else { unreachable!("just seen") };
            let path = crate::ast::in_source(f.vars[a].name.trim_end_matches('!')).replace("!.", "?.").replace("![", "?.[");
            (0, format!("{path} ?? {}", text(f, b, 3)))
        }
        Kind::Ite(c, a, b) => {
            (0, format!("{} ? {} : {}", text(f, c, 1), text(f, a, 1), text(f, b, 1)))
        }
        Kind::Pick(key, rows, last) => {
            let asked = &**key;
            let key = text(f, key, 5);
            let row = |(k, v): &(Expr, Expr)| match f.expects.apart(asked, k) {
                false => format!("{key} === {} ? {} : ", text(f, k, 4), text(f, v, 1)),
                true => format!("{key} >= {0} && {key} <= {0} ? {1} : ", text(f, k, 5), text(f, v, 1)),
            };
            // Without rows it is not a choice.
            (if rows.is_empty() { 1 } else { 0 }, rows.iter().map(row).collect::<String>() + &text(f, last, 1))
        }
        Kind::Or(a, b) => binary("||", 1, a, b),
        Kind::And(a, b) => binary("&&", 2, a, b),
        Kind::Cmp(op, a, b) if matches!((&a.kind, &b.kind), (Kind::Int(_), Kind::Int(_))) => {
            let (Kind::Int(a), Kind::Int(b)) = (&a.kind, &b.kind) else { unreachable!("just seen") };
            (9, op.holds(*a, *b).to_string())
        }
        // TypeScript refuses `color !== 0` if no color is 0.
        Kind::Cmp(op @ (Cmp::Eq | Cmp::Ne), a, b) if f.expects.apart(a, b) => {
            let (a, b) = (text(f, a, 5), text(f, b, 5));
            match op {
                Cmp::Eq => (2, format!("{a} >= {b} && {a} <= {b}")),
                _ => (1, format!("{a} < {b} || {a} > {b}")),
            }
        }
        Kind::Cmp(op @ (Cmp::Eq | Cmp::Ne), a, b) => binary(op.text(), 3, a, b),
        Kind::Cmp(op, a, b) => binary(op.text(), 4, a, b),
        Kind::Digits(a) => (9, format!("`${{{}}}`", text(f, a, 0))),
        Kind::Concat(a, b) => binary("+", 5, a, b),
        // Always in brackets: few people know what comes first.
        Kind::Bits(op, a, b) => (9, format!("({} {} {})", text(f, a, 9), op.text(), text(f, b, 9))),
        Kind::Arith(Arith::Add, a, b) => binary("+", 5, a, b),
        Kind::Arith(Arith::Sub, a, b) => binary("-", 5, a, b),
        Kind::Arith(Arith::Mul, a, b) => binary("*", 6, a, b),
        Kind::Div(Div::Rem, a, b) => binary("%", 6, a, b),
        Kind::Neg(a) => (7, format!("-{}", text(f, a, 8))),
        Kind::Not(a) => (7, format!("!{}", text(f, a, 8))),
        Kind::Div(op, a, b) => {
            let name = match op {
                Div::Floor => "floor",
                Div::Ceil => "ceil",
                Div::Round => "round",
                _ => "trunc",
            };
            (9, format!("Math.{name}({} / {})", text(f, a, 6), text(f, b, 7)))
        }
        Kind::Real(op, how, v) => {
            let name = match op {
                Div::Floor => "floor",
                Div::Ceil => "ceil",
                Div::Round => "round",
                _ => "trunc",
            };
            let whole: Vec<_> = v.iter().map(|e| text(f, e, 8)).collect();
            let inside = how.text(&whole);
            // Every step has brackets already.
            (9, if let Real::Step(..) = **how { format!("Math.{name}{inside}") } else { format!("Math.{name}({inside})") })
        }
        Kind::Min(v) => (9, format!("Math.min({})", list(v))),
        Kind::Max(v) => (9, format!("Math.max({})", list(v))),
        Kind::Length(a) => (9, format!("{}.length", text(f, a, 9))),
        Kind::Changed(how, a) => (9, format!("{}.{}()", text(f, a, 9), how.method())),
        Kind::Pad(at, a, n, (_, fill)) => {
            let name = if *at == Where::Start { "padStart" } else { "padEnd" };
            (9, format!("{}.{name}({}, {})", text(f, a, 9), text(f, n, 0), quoted(fill)))
        }
        Kind::Letter(Outside::Empty, a, i) => (9, format!("{}.charAt({})", text(f, a, 9), text(f, i, 0))),
        Kind::Slice(a, i, None) => (9, format!("{}.slice({})", text(f, a, 9), text(f, i, 0))),
        Kind::Slice(a, i, Some(j)) => (9, format!("{}.slice({}, {})", text(f, a, 9), text(f, i, 0), text(f, j, 0))),
        Kind::Repeat(a, b) => (9, format!("{}.repeat({})", text(f, a, 9), text(f, b, 0))),
        Kind::Swap(all, a, (_, old), (_, new)) => (9, format!("{}.{}({}, {})", text(f, a, 9), if *all { "replaceAll" } else { "replace" }, quoted(old), quoted(new))),
        Kind::IndexOf(a, b) => (9, format!("{}.indexOf({})", text(f, a, 9), text(f, b, 0))),
        Kind::Within(at, a, b) => (9, format!("{}.{}({})", text(f, a, 9), at.method(), text(f, b, 0))),
        Kind::Abs(a) => (9, format!("Math.abs({})", text(f, a, 0))),
        Kind::IsInt(v) => (9, format!("isInt({})", list(v))),
        Kind::Needs(_, a) | Kind::Place(a, _) => return text(f, a, min),
        Kind::Call(..) => unreachable!("contracts do not contain calls"),
        Kind::At(..) | Kind::Letter(Outside::Fails, ..) | Kind::Item(..) | Kind::Upto(..) | Kind::Every(..) | Kind::First(..) | Kind::Count(..) | Kind::Sum(_) | Kind::Glue(_) => unreachable!("never part of a condition that is found"),
    };
    if level < min { format!("({s})") } else { s }
}
