//! Turns one function into SMT-LIB queries.
//!
//! The function is executed symbolically once. Every intermediate value gets a
//! name, so queries stay linear in the size of the source. Each obligation sees
//! only the facts established before it.

use crate::ast::*;
use std::collections::HashMap;
use std::fmt::Write;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct Obligation {
    pub fail: Fail,
    pub span: Span,
    /// Unsatisfiable exactly when the obligation holds.
    pub query: String,
    /// The query describes some values by their contract or invariant only, so
    /// a solution need not be something the code can really do.
    pub abstracted: bool,
    /// SMT names of those values that belong to a variable of this function.
    pub state: Vec<(VarId, String)>,
}

pub struct Vcs {
    /// SMT names of the parameters, in order.
    pub params: Vec<String>,
    pub obligations: Vec<Obligation>,
    /// Satisfiable exactly when some input meets every `requires`.
    pub feasible: String,
    /// Branches with a query that is unsatisfiable when the branch is dead.
    pub branches: Vec<(Span, String)>,
    /// Trivial results, by field, with a query that is unsatisfiable when returning just
    /// that value would already satisfy the contract.
    pub trivial: Vec<(Vec<Trivial>, String)>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Trivial {
    Const(i64),
    Bool(bool),
    /// A place in [`Program::texts`].
    Text(usize),
    Param(VarId),
}

type Env = Vec<String>;
/// A path condition, and the values of the variables there.
type Point = (String, Env);

/// Where paths leave the body of a loop early.
#[derive(Default)]
struct Exits {
    breaks: Vec<Point>,
    continues: Vec<Point>,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Program code: overflow and division are obligations.
    Code,
    /// This function's own contract: only definedness is an obligation.
    Spec,
    /// A contract whose definedness is established elsewhere.
    Trusted,
}

struct Gen<'a> {
    prog: &'a Program,
    func: &'a Func,
    text: String,
    next: usize,
    out: Vec<Obligation>,
    branches: Vec<(Span, String)>,
    abstracted: bool,
    state: Vec<(VarId, String)>,
    /// For every loop around the current place, the innermost last.
    loops: Vec<Exits>,
    lists: Lists,
}

/// What is known about lists. Z3 is never asked about all items. Whatever holds
/// for all of them is told to it for each place that matters instead, which can
/// only hide a proof, and never make one up.
#[derive(Clone, Default)]
struct Lists {
    /// Lengths, which tell lists apart, and places in the list.
    places: Vec<(String, String)>,
    all: Vec<Rc<Quantified>>,
    /// The name for what was asked before.
    known: HashMap<String, String>,
}

/// An [`Kind::Every`] or [`Kind::Count`].
struct Quantified {
    every: bool,
    /// The SMT name of the answer.
    name: String,
    length: String,
    place: VarId,
    holds: Expr,
    env: Env,
}

pub fn generate(prog: &Program, index: usize) -> Vcs {
    let func = &prog.funcs[index];
    let mut g = Gen {
        prog,
        func,
        text: String::new(),
        next: 0,
        out: vec![],
        branches: vec![],
        abstracted: false,
        state: vec![],
        loops: vec![],
        lists: Lists::default(),
    };
    let mut env = vec!["unbound".to_string(); func.vars.len()];
    let mut params = vec![];
    for &p in &func.params {
        env[p] = g.fresh(func.vars[p].ty);
        params.push(env[p].clone());
    }
    for l in &func.lists {
        let length = env[l.length].clone();
        writeln!(g.text, "(assert (and (<= 0 {length}) (<= {length} {MAX_LENGTH})))").unwrap();
        // Without any place, nothing would be known about a list that has items.
        g.add_place(&length, "0");
    }
    for r in &func.requires {
        let t = g.eval(r, &env, "true", Mode::Spec);
        g.assume("true", &t);
    }
    let feasible = g.text.clone();
    let (lists, abstracted) = (g.lists.clone(), g.abstracted);

    // Definedness of `ensures` for an arbitrary result; the clauses themselves
    // must not leak into the facts, so the text is rolled back afterwards.
    g.abstracted = true;
    for e in &func.ensures {
        g.state.clear();
        for (&v, (_, ty)) in e.result.iter().zip(&func.results) {
            env[v] = g.fresh(*ty);
            g.state.push((v, env[v].clone()));
        }
        g.eval(&e.pred, &env, "true", Mode::Spec);
    }
    g.abstracted = abstracted;
    g.state.clear();
    g.text.truncate(feasible.len());
    // Names that are gone must not be used again.
    g.lists = lists.clone();

    let trivial = g.trivial(&env);
    g.text.truncate(feasible.len());
    g.lists = lists;
    g.abstracted = abstracted;

    if let Some((pc, _)) = g.exec(&func.body, "true".into(), env) {
        let end = Span::new(func.body_end, func.body_end + 1);
        g.oblige(Fail::MissingReturn, end, &pc, "false");
    }
    Vcs { params, obligations: g.out, feasible, branches: g.branches, trivial }
}

impl Gen<'_> {
    fn declare(&mut self, ty: Ty) -> String {
        let name = format!("v{}", self.next);
        self.next += 1;
        let sort = match ty {
            // Different texts are different numbers, and nothing else is asked.
            Ty::Int | Ty::Text(_) => "Int",
            Ty::Bool => "Bool",
            Ty::Column(item) => {
                let sort = if item.ty() == Ty::Bool { "Bool" } else { "Int" };
                writeln!(self.text, "(declare-fun {name} (Int) {sort})").unwrap();
                return name;
            }
        };
        writeln!(self.text, "(declare-const {name} {sort})").unwrap();
        name
    }

    /// An arbitrary value of the type.
    fn fresh(&mut self, ty: Ty) -> String {
        let name = self.declare(ty);
        self.typed(&name, ty);
        name
    }

    fn typed(&mut self, name: &str, ty: Ty) {
        match ty {
            // Told for each item that is read.
            Ty::Column(_) => {}
            Ty::Int => writeln!(self.text, "(assert {})", safe(name)).unwrap(),
            Ty::Bool => {}
            ANY_TEXT => writeln!(self.text, "(assert (>= {name} 0))").unwrap(),
            Ty::Text(_) => {
                let one: Vec<_> = ty.members().iter().map(|i| format!("(= {name} {i})")).collect();
                writeln!(self.text, "(assert (or false {}))", one.join(" ")).unwrap();
            }
        }
    }

    /// The answer to a question about a whole list.
    fn quantified(&mut self, e: &Expr, env: &Env, pc: &str, mode: Mode) -> String {
        let (Kind::Every(length, place, holds) | Kind::Count(length, place, holds)) = &e.kind else {
            unreachable!("only for lists")
        };
        let every = matches!(e.kind, Kind::Every(..));
        let length = self.eval(length, env, pc, mode);
        if mode != Mode::Trusted {
            // It has to be computed without a failure for any item.
            let w = self.declare(Ty::Int);
            self.add_place(&length, &w);
            let inside = self.define(Ty::Bool, below(&w, &length));
            let pc = self.and(pc, &inside);
            let mut env = env.clone();
            env[*place] = w;
            self.eval(holds, &env, &pc, mode);
        }
        // What is found for a few places need not be true for a real list.
        self.abstracted = true;
        let key = format!("{every} {length} {}", asked(holds, env, *place));
        if let Some(name) = self.lists.known.get(&key) {
            return name.clone();
        }
        let name = self.declare(if every { Ty::Bool } else { Ty::Int });
        self.lists.known.insert(key, name.clone());
        let q = Rc::new(Quantified {
            every,
            name: name.clone(),
            length: length.clone(),
            place: *place,
            holds: (**holds).clone(),
            env: env.clone(),
        });
        for p in self.lists.places.clone() {
            if p.0 == length {
                self.tell(&q, &p.1);
            }
        }
        self.lists.all.push(q.clone());
        if !every {
            writeln!(self.text, "(assert (and (<= 0 {name}) (<= {name} {length})))").unwrap();
        }
        // If it is not so for all of them, there is one that shows it.
        let example = |g: &mut Self, when: String, holds: bool| {
            let w = g.declare(Ty::Int);
            g.add_place(&length, &w);
            let there = g.holds_at(&q, &w);
            let there = if holds { there } else { format!("(not {there})") };
            writeln!(g.text, "(assert (=> {when} (and {} {there})))", below(&w, &length)).unwrap();
        };
        if every {
            example(self, format!("(not {name})"), false);
        } else {
            example(self, format!("(< 0 {name})"), true);
            example(self, format!("(< {name} {length})"), false);
        }
        name
    }

    fn holds_at(&mut self, q: &Quantified, place: &str) -> String {
        let mut env = q.env.clone();
        env[q.place] = place.to_string();
        self.eval(&q.holds, &env, "true", Mode::Trusted)
    }

    /// Whatever is known about a list is told for this place too.
    fn add_place(&mut self, length: &str, place: &str) {
        let new = (length.to_string(), place.to_string());
        if self.lists.places.contains(&new) {
            return;
        }
        self.lists.places.push(new);
        for q in self.lists.all.clone() {
            if q.length == length {
                self.tell(&q, place);
            }
        }
    }

    fn tell(&mut self, q: &Quantified, place: &str) {
        let (holds, inside) = (self.holds_at(q, place), below(place, &q.length));
        let (name, length) = (&q.name, &q.length);
        if q.every {
            writeln!(self.text, "(assert (=> (and {name} {inside}) {holds}))").unwrap();
        } else {
            writeln!(self.text, "(assert (=> (and (= {name} 0) {inside}) (not {holds})))").unwrap();
            writeln!(self.text, "(assert (=> (and (= {name} {length}) {inside}) {holds}))").unwrap();
        }
    }

    /// Names a term, so that later uses do not copy it.
    fn define(&mut self, ty: Ty, term: String) -> String {
        if !term.starts_with('(') {
            return term;
        }
        let name = self.declare(ty);
        writeln!(self.text, "(assert (= {name} {term}))").unwrap();
        name
    }

    fn assume(&mut self, pc: &str, fact: &str) {
        writeln!(self.text, "(assert (=> {pc} {fact}))").unwrap();
    }

    fn and(&mut self, pc: &str, c: &str) -> String {
        if pc == "true" {
            c.to_string()
        } else {
            self.define(Ty::Bool, format!("(and {pc} {c})"))
        }
    }

    /// Records a proof obligation and assumes it from here on, so that one
    /// mistake is reported once.
    fn oblige(&mut self, fail: Fail, span: Span, pc: &str, goal: &str) {
        let query = format!("{}(assert {pc})\n(assert (not {goal}))\n", self.text);
        self.out.push(Obligation {
            fail,
            span,
            query,
            abstracted: self.abstracted,
            state: self.state.clone(),
        });
        self.assume(pc, goal);
    }

    fn eval(&mut self, e: &Expr, env: &Env, pc: &str, mode: Mode) -> String {
        match &e.kind {
            Kind::Int(n) => int(*n),
            Kind::Bool(b) => b.to_string(),
            Kind::Text(i, _) => i.to_string(),
            Kind::Var(v) => env[*v].clone(),
            Kind::Neg(a) => {
                let a = self.eval(a, env, pc, mode);
                self.define(Ty::Int, format!("(- {a})"))
            }
            Kind::Not(a) => {
                let a = self.eval(a, env, pc, mode);
                self.define(Ty::Bool, format!("(not {a})"))
            }
            Kind::Arith(op, a, b) => {
                let a = self.eval(a, env, pc, mode);
                let b = self.eval(b, env, pc, mode);
                let op = match op {
                    Arith::Add => "+",
                    Arith::Sub => "-",
                    Arith::Mul => "*",
                };
                let r = self.define(Ty::Int, format!("({op} {a} {b})"));
                if mode == Mode::Code {
                    self.oblige(Fail::Overflow, e.span, pc, &safe(&r));
                }
                r
            }
            Kind::Div(op, a, b) => {
                let a = self.eval(a, env, pc, mode);
                let b = self.eval(b, env, pc, mode);
                if mode != Mode::Trusted {
                    self.oblige(Fail::DivByZero, e.span, pc, &format!("(not (= {b} 0))"));
                }
                if *op == Div::Round && mode != Mode::Trusted {
                    self.oblige(Fail::Round, e.span, pc, &safe(&format!("(* 2 {a})")));
                }
                let r = self.division(*op, &a, &b);
                if mode == Mode::Code {
                    // No larger than the dividend, which is safe itself. Telling the
                    // solver saves it from reasoning about variable divisors.
                    self.assume(pc, &safe(&r));
                }
                r
            }
            Kind::Cmp(op, a, b) => {
                let a = self.eval(a, env, pc, mode);
                let b = self.eval(b, env, pc, mode);
                let t = match op {
                    Cmp::Eq => format!("(= {a} {b})"),
                    Cmp::Ne => format!("(not (= {a} {b}))"),
                    Cmp::Lt => format!("(< {a} {b})"),
                    Cmp::Le => format!("(<= {a} {b})"),
                    Cmp::Gt => format!("(> {a} {b})"),
                    Cmp::Ge => format!("(>= {a} {b})"),
                };
                self.define(Ty::Bool, t)
            }
            Kind::And(a, b) => {
                let a = self.eval(a, env, pc, mode);
                let rhs = self.and(pc, &a);
                let b = self.eval(b, env, &rhs, mode);
                self.define(Ty::Bool, format!("(and {a} {b})"))
            }
            Kind::Or(a, b) => {
                let a = self.eval(a, env, pc, mode);
                let not_a = self.define(Ty::Bool, format!("(not {a})"));
                let rhs = self.and(pc, &not_a);
                let b = self.eval(b, env, &rhs, mode);
                self.define(Ty::Bool, format!("(or {a} {b})"))
            }
            Kind::Ite(c, a, b) => {
                let c = self.eval(c, env, pc, mode);
                let not_c = self.define(Ty::Bool, format!("(not {c})"));
                let (then_pc, else_pc) = (self.and(pc, &c), self.and(pc, &not_c));
                let a = self.eval(a, env, &then_pc, mode);
                let b = self.eval(b, env, &else_pc, mode);
                self.define(e.ty, format!("(ite {c} {a} {b})"))
            }
            Kind::Pick(key, rows, last) => {
                let key = self.eval(key, env, pc, mode);
                let last = self.eval(last, env, pc, mode);
                let term = rows.iter().rev().fold(last, |rest, (k, v)| {
                    let (k, v) = (self.eval(k, env, pc, mode), self.eval(v, env, pc, mode));
                    format!("(ite (= {key} {k}) {v} {rest})")
                });
                self.define(e.ty, term)
            }
            Kind::Every(..) | Kind::Count(..) => self.quantified(e, env, pc, mode),
            Kind::At(column, place) => {
                let name = self.define(e.ty, format!("({} {})", env[*column], env[*place]));
                self.typed(&name, e.ty);
                name
            }
            Kind::Min(v) | Kind::Max(v) => {
                let op = if matches!(e.kind, Kind::Min(_)) { "<=" } else { ">=" };
                let terms: Vec<_> = v.iter().map(|a| self.eval(a, env, pc, mode)).collect();
                terms
                    .into_iter()
                    .reduce(|x, y| self.define(Ty::Int, format!("(ite ({op} {x} {y}) {x} {y})")))
                    .expect("front end rejects empty Math.min/max")
            }
            Kind::Abs(a) => {
                let a = self.eval(a, env, pc, mode);
                self.define(Ty::Int, format!("(ite (>= {a} 0) {a} (- {a}))"))
            }
            Kind::IsInt(v) => {
                let all: Vec<_> =
                    v.iter().map(|a| safe(&self.eval(a, env, pc, mode))).collect();
                self.define(Ty::Bool, format!("(and true {})", all.join(" ")))
            }
            Kind::Call(_, _, n) => self.call(e, env, pc, mode).swap_remove(*n),
        }
    }

    /// The caller sees the callee's contract only, never its body.
    fn call(&mut self, e: &Expr, env: &Env, pc: &str, mode: Mode) -> Vec<String> {
        let Kind::Call(index, args, _) = &e.kind else { unreachable!("only for calls") };
        let (index, span) = (*index, e.span);
        let args: Vec<_> = args.iter().map(|a| self.eval(a, env, pc, mode)).collect();
        let callee = &self.prog.funcs[index];
        let mut env = vec!["unbound".to_string(); callee.vars.len()];
        for (&p, a) in callee.params.iter().zip(args) {
            env[p] = a;
        }
        for (n, r) in callee.requires.iter().enumerate() {
            let t = self.eval(r, &env, pc, Mode::Trusted);
            self.oblige(Fail::CallRequires(index, n), span, pc, &t);
        }
        self.abstracted = true;
        let results: Vec<_> = callee.results.iter().map(|r| self.fresh(r.1)).collect();
        for e in callee.ensures.iter().filter(|e| !e.draft) {
            store(&mut env, &e.result, &results);
            let t = self.eval(&e.pred, &env, pc, Mode::Trusted);
            self.assume(pc, &t);
        }
        results
    }

    /// SMT-LIB `div`/`mod` round so that the remainder is never negative;
    /// JavaScript does not. Reduce to non-negative dividends.
    fn division(&mut self, op: Div, a: &str, b: &str) -> String {
        let t = match op {
            Div::Trunc => format!("(ite (>= {a} 0) (div {a} {b}) (- (div (- {a}) {b})))"),
            Div::Rem => format!("(ite (>= {a} 0) (mod {a} {b}) (- (mod (- {a}) {b})))"),
            // The floor of a / b + 1 / 2.
            Div::Round => format!(
                "(ite (> {b} 0) (div (+ (* 2 {a}) {b}) (* 2 {b})) (div (- (- (* 2 {a})) {b}) (- (* 2 {b}))))"
            ),
            // With a positive divisor SMT-LIB `div` is exactly floor.
            Div::Floor => format!("(ite (> {b} 0) (div {a} {b}) (div (- {a}) (- {b})))"),
            Div::Ceil => format!("(- (ite (> {b} 0) (div (- {a}) {b}) (div {a} (- {b}))))"),
        };
        self.define(Ty::Int, t)
    }

    /// Returns the path condition and environment at the end of the list, or
    /// `None` when no path gets there.
    fn exec(&mut self, stmts: &[Stmt], pc: String, env: Env) -> Option<(String, Env)> {
        let (mut pc, mut env) = (pc, env);
        for s in stmts {
            match s {
                Stmt::Set(v, e) => env[*v] = self.eval(e, &env, &pc, Mode::Code),
                Stmt::Call(all, e) => {
                    let results = self.call(e, &env, &pc, Mode::Code);
                    store(&mut env, all, &results);
                }
                Stmt::Block(b) => (pc, env) = self.exec(b, pc, env)?,
                Stmt::Assert(e) => {
                    let t = self.eval(e, &env, &pc, Mode::Spec);
                    self.oblige(Fail::Assert, e.span, &pc, &t);
                }
                Stmt::While(w) => (pc, env) = self.while_loop(w, pc, env),
                Stmt::Break(_) => {
                    self.loops.last_mut().expect("in a loop").breaks.push((pc, env));
                    return None;
                }
                Stmt::Continue(_) => {
                    self.loops.last_mut().expect("in a loop").continues.push((pc, env));
                    return None;
                }
                Stmt::Throw(span) => {
                    self.oblige(Fail::Throw, *span, &pc, "false");
                    return None;
                }
                Stmt::Return(all, span) => {
                    let r: Vec<_> = all.iter().map(|e| self.eval(e, &env, &pc, Mode::Code)).collect();
                    let func = self.func;
                    for (i, c) in func.ensures.iter().enumerate() {
                        store(&mut env, &c.result, &r);
                        let t = self.eval(&c.pred, &env, &pc, Mode::Trusted);
                        self.oblige(Fail::Ensures(i), *span, &pc, &t);
                    }
                    return None;
                }
                Stmt::If(c, then, other, _) => {
                    let c = self.eval(c, &env, &pc, Mode::Code);
                    let not_c = self.define(Ty::Bool, format!("(not {c})"));
                    let (then_pc, else_pc) = (self.and(&pc, &c), self.and(&pc, &not_c));
                    self.branch(then, &then_pc);
                    let outside = (self.abstracted, self.state.clone());
                    let a = self.exec(then, then_pc, env.clone());
                    // What `then` abstracted says nothing about `else`.
                    let inside = std::mem::replace(&mut self.state, outside.1);
                    let abstracted = std::mem::replace(&mut self.abstracted, outside.0);
                    let b = match other {
                        Some(o) => {
                            self.branch(o, &else_pc);
                            self.exec(o, else_pc, env)
                        }
                        None => Some((else_pc, env)),
                    };
                    match (&a, &b) {
                        (Some(_), Some(_)) => {
                            self.abstracted |= abstracted;
                            for (v, then) in inside {
                                let other = self.state.iter().find(|s| s.0 == v).map(|s| s.1.clone());
                                let name = match other {
                                    Some(o) if o != then => self
                                        .define(self.func.vars[v].ty, format!("(ite {c} {then} {o})")),
                                    _ => then,
                                };
                                self.remember(v, name);
                            }
                        }
                        (Some(_), None) => (self.state, self.abstracted) = (inside, abstracted),
                        (None, _) => {}
                    }
                    (pc, env) = match (a, b) {
                        (Some(a), Some(b)) => self.merge(&c, a, b),
                        (one, other) => one.or(other)?,
                    };
                }
            }
        }
        Some((pc, env))
    }

    fn remember(&mut self, v: VarId, name: String) {
        self.state.retain(|s| s.0 != v);
        self.state.push((v, name));
    }

    fn invariants(&mut self, w: &While, env: &Env, pc: &str, fail: Fail) {
        for i in &w.invariants {
            let t = self.eval(i, env, pc, Mode::Spec);
            self.oblige(fail, i.span, pc, &t);
        }
    }

    /// Proves one arbitrary iteration instead of all of them.
    fn while_loop(&mut self, w: &While, pc: String, mut env: Env) -> (String, Env) {
        self.invariants(w, &env, &pc, Fail::InvariantInit);

        // From here on the state is that of any iteration: whatever the body can
        // change is unknown except for the invariants. Everything else keeps its
        // value and what is known about it.
        let changed = w.changed();
        for &v in &changed {
            // Variables declared inside the body do not exist yet.
            if env[v] != "unbound" {
                env[v] = self.fresh(self.func.vars[v].ty);
                self.remember(v, env[v].clone());
            }
        }
        self.abstracted = true;
        for i in &w.invariants {
            let t = self.eval(i, &env, &pc, Mode::Trusted);
            self.assume(&pc, &t);
        }

        let c = self.eval(&w.cond, &env, &pc, Mode::Code);
        let not_c = self.define(Ty::Bool, format!("(not {c})"));
        let (inside, after) = (self.and(&pc, &c), self.and(&pc, &not_c));
        self.branch(&w.body, &inside);

        let before = self.eval(&w.decreases, &env, &inside, Mode::Spec);
        let span = w.decreases.span;
        self.oblige(Fail::DecreasesNegative, span, &inside, &format!("(>= {before} 0)"));
        let head = self.state.clone();
        self.loops.push(Exits::default());
        let end = self.exec(&w.body, inside, env.clone());
        let exits = self.loops.pop().expect("just added");
        let end = end.into_iter().chain(exits.continues).reduce(|a, b| self.join(a, b));
        if let Some((end, env)) = end.and_then(|(pc, env)| self.exec(&w.update, pc, env)) {
            self.invariants(w, &env, &end, Fail::InvariantStep);
            let now = self.eval(&w.decreases, &env, &end, Mode::Spec);
            self.oblige(Fail::DecreasesStep, span, &end, &format!("(< {now} {before})"));
        }
        self.state = head;
        let left_early = !exits.breaks.is_empty();
        let (pc, env) = exits.breaks.into_iter().fold((after, env), |a, b| self.join(a, b));
        for v in changed {
            if left_early && env[v] != "unbound" {
                self.remember(v, env[v].clone());
            }
        }
        (pc, env)
    }

    /// Brings two paths together of which at most one is taken.
    fn join(&mut self, a: Point, b: Point) -> Point {
        let taken = b.0.clone();
        self.merge(&taken, b, a)
    }

    fn merge(&mut self, c: &str, a: (String, Env), b: (String, Env)) -> (String, Env) {
        let pc = self.define(Ty::Bool, format!("(or {} {})", a.0, b.0));
        let env = (0..a.1.len())
            .map(|v| {
                let (x, y) = (&a.1[v], &b.1[v]);
                // A variable set on one side only is out of scope after the merge.
                if x == y || x == "unbound" || y == "unbound" {
                    x.clone()
                } else if let Ty::Column(_) = self.func.vars[v].ty {
                    unreachable!("lists are never assigned to")
                } else {
                    self.define(self.func.vars[v].ty, format!("(ite {c} {x} {y})"))
                }
            })
            .collect();
        (pc, env)
    }

    fn branch(&mut self, body: &[Stmt], pc: &str) {
        // `throw` documents a branch that is meant to be impossible.
        if let Some(span) = first_span(body) {
            self.branches.push((span, format!("{}(assert {pc})\n", self.text)));
        }
    }

    fn trivial(&mut self, env: &Env) -> Vec<(Vec<Trivial>, String)> {
        let func = self.func;
        if func.ensures.iter().all(|e| e.draft) {
            return vec![];
        }
        let simple = |ty: Ty| {
            let mut options = match ty {
                Ty::Int => vec![(Trivial::Const(0), "0".to_string())],
                Ty::Bool => vec![
                    (Trivial::Bool(true), "true".to_string()),
                    (Trivial::Bool(false), "false".to_string()),
                ],
                ANY_TEXT | Ty::Column(_) => vec![],
                ty => ty.members().into_iter().map(|i| (Trivial::Text(i), i.to_string())).collect(),
            };
            for &p in func.params.iter().filter(|p| !func.vars[**p].name.contains(' ')) {
                if func.vars[p].ty.fits(ty) {
                    options.push((Trivial::Param(p), env[p].clone()));
                }
            }
            options
        };
        let fields: Vec<_> = func.results.iter().map(|r| simple(r.1)).collect();
        // The first choice for every field, and then another one for a single field.
        let Some(first) = fields.iter().map(|f| f.first().cloned()).collect::<Option<Vec<_>>>() else {
            return vec![];
        };
        let mut options = vec![first.clone()];
        for (n, field) in fields.iter().enumerate() {
            for other in &field[1..] {
                let mut all = first.clone();
                all[n] = other.clone();
                options.push(all);
            }
        }
        if options[0].len() > 1 {
            options.truncate(MAX_TRIVIAL);
        }
        let (start, lists) = (self.text.len(), self.lists.clone());
        options
            .into_iter()
            .map(|all| {
                let (what, terms): (Vec<_>, Vec<_>) = all.into_iter().unzip();
                let mut env = env.clone();
                let all: Vec<_> = func
                    .ensures
                    .iter()
                    .filter(|c| !c.draft)
                    .map(|c| {
                        store(&mut env, &c.result, &terms);
                        self.eval(&c.pred, &env, "true", Mode::Trusted)
                    })
                    .collect();
                let query = format!("{}(assert (not (and true {})))\n", self.text, all.join(" "));
                self.text.truncate(start);
                self.lists = lists.clone();
                (what, query)
            })
            .collect()
    }
}

/// Trivial objects that are tried.
const MAX_TRIVIAL: usize = 20;

fn store(env: &mut Env, vars: &[VarId], values: &[String]) {
    for (&v, x) in vars.iter().zip(values) {
        env[v] = x.clone();
    }
}

fn first_span(body: &[Stmt]) -> Option<Span> {
    match body.first()? {
        Stmt::Set(_, e) | Stmt::Call(_, e) | Stmt::Assert(e) => Some(e.span),
        Stmt::Return(_, s) => Some(*s),
        Stmt::If(_, _, _, s) => Some(*s),
        Stmt::Block(b) => first_span(b),
        Stmt::While(w) => Some(w.span),
        Stmt::Break(s) | Stmt::Continue(s) => Some(*s),
        Stmt::Throw(_) => None,
    }
}

/// Whether a place is in a list of this length.
fn below(place: &str, length: &str) -> String {
    format!("(and (<= 0 {place}) (< {place} {length}))")
}

/// Text that is the same for the same question about the items of a list.
fn asked(e: &Expr, env: &Env, place: VarId) -> String {
    let what = match &e.kind {
        Kind::Var(v) => env[*v].clone(),
        Kind::At(c, p) if *p == place => format!("{}#", env[*c]),
        Kind::At(c, p) => format!("{}#{}", env[*c], env[*p]),
        Kind::Int(n) => n.to_string(),
        Kind::Bool(b) => b.to_string(),
        Kind::Text(i, _) => format!("text {i}"),
        Kind::Arith(op, ..) => format!("{op:?}"),
        Kind::Div(op, ..) => format!("{op:?}"),
        Kind::Cmp(op, ..) => format!("{op:?}"),
        Kind::Neg(_) => "neg".into(),
        Kind::Not(_) => "not".into(),
        Kind::And(..) => "and".into(),
        Kind::Or(..) => "or".into(),
        Kind::Ite(..) => "ite".into(),
        Kind::Pick(..) => "pick".into(),
        Kind::Min(_) => "min".into(),
        Kind::Max(_) => "max".into(),
        Kind::Abs(_) => "abs".into(),
        Kind::IsInt(_) => "isint".into(),
        Kind::Every(..) | Kind::Count(..) | Kind::Call(..) => unreachable!("refused for items"),
    };
    let inside: Vec<_> = e.children().into_iter().map(|c| asked(c, env, place)).collect();
    format!("({what} {})", inside.join(" "))
}

fn int(n: i64) -> String {
    if n < 0 { format!("(- {})", n.unsigned_abs()) } else { n.to_string() }
}

fn safe(t: &str) -> String {
    format!("(and (<= (- {MAX_SAFE}) {t}) (<= {t} {MAX_SAFE}))")
}
