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
    /// Whether a question about all items is being looked at, for one of them.
    about_item: bool,
    ranges: Ranges<'a>,
    /// The list that a column is of, by their SMT names.
    columns: HashMap<String, String>,
    /// See [`Program::measures`].
    measures: bool,
    /// See [`Program::looks_into_texts`].
    looks: bool,
    /// See [`Program::whole_texts`].
    whole: Vec<usize>,
    /// The conditions of [`Func::throws`], and that none of them holds.
    throws: Vec<String>,
    returns: String,
    /// Set while another version is compared.
    beside: Option<Beside<'a>>,
}

/// The older one of two versions of a function.
struct Beside<'a> {
    old: (&'a Program, &'a Func),
    /// What is known about the older one, while the newer one is followed.
    ranges: Option<Ranges<'a>>,
    /// Whether the older one is being followed, and not yet the newer one.
    first: bool,
    /// Where it ends: the condition, and what it returns, or nothing if it throws.
    ends: Vec<(String, Option<Vec<String>>)>,
    /// See [`Gen::each`].
    each: HashMap<String, String>,
    /// What the older one computes for every item.
    steps: Vec<Rc<Step>>,
    /// The lists with only some items, or in another order, that the older one makes.
    made: Vec<Rc<Made>>,
    /// The place for which that is being looked at once more.
    at: Option<String>,
    /// All places for which that was done.
    done: Vec<String>,
}

/// Something that is computed for every item, with the state and the condition there.
enum Step {
    Ask(Expr, Env, String),
    Map(Mapped, Env, String),
    /// A loop that goes through all numbers up to a limit, and the counter.
    Loop(While, VarId, Env, String),
}

/// So many places of the newer version are looked at in the older one.
const MOST_PLACES: usize = 8;

/// How far to follow places that lead to other places.
const DEPTH: usize = 3;

/// What is known about lists. Z3 is never asked about all items. Whatever holds
/// for all of them is told to it for each place that matters instead, which can
/// only hide a proof, and never make one up.
#[derive(Clone, Default)]
struct Lists {
    /// Lengths, which tell lists apart, and places in the list.
    places: Vec<(String, String)>,
    /// Those among them that loops and sums get to, one item after the other.
    steps: Vec<(String, String)>,
    /// The same for places that sums go up to.
    ends: Vec<(String, String)>,
    all: Vec<Rc<Quantified>>,
    /// Lists that were made from others.
    made: Vec<Rc<Made>>,
    joined: Vec<Rc<Parts>>,
    /// What says that two of [`Self::made`] are the same.
    twins: Vec<Rc<(String, Rc<Made>, Rc<Made>)>>,
    /// Texts that were put together, if anybody asks what is in one.
    pieces: Vec<Rc<Pieces>>,
    /// What was asked about texts: where, in which one, and the part that is
    /// written in the source.
    asked: Vec<(Where, String, usize)>,
    /// Parts that were asked for, each with its text if that is written there.
    parts: Vec<(Where, (Option<usize>, String))>,
    /// `a & b` and the like, by their names.
    bits: Vec<(String, Bits, String, String)>,
    /// The last 32 bits of numbers, as Z3 has them, and what numbers are made of.
    words: HashMap<String, String>,
    built: HashMap<String, (&'static str, String, String)>,
    /// Numbers that were compared. Nothing is told about their bits before two
    /// numbers that are not known meet in `a & b`: Z3 is slower with both.
    ordered: Vec<(Cmp, String, String)>,
    bitwise: bool,
    /// How many of the last bits of a number are 0, as far as that can be seen.
    zeros: HashMap<String, u32>,
    /// `text.split(between)`: the number of items, their column, how many are after the
    /// first one, the text and what is between them.
    splits: Vec<Rc<Split>>,
    /// `list.join(between)`: its name, the list, the column, and that it is not too long.
    glued: Vec<(String, String, String, String)>,
    /// `text.slice(from, to)`: its name, the text, and the two places in it.
    slices: Vec<(String, (Option<usize>, String), String, String)>,
    /// `text[i]`: its name, the text and the place.
    letters: Vec<(String, String, String)>,
    /// Places in lists with only some of the items: by the name of the function
    /// that says where they are from. Nothing new comes from a place that was
    /// itself found through one of these functions.
    taken: Vec<(String, String)>,
    derived: Vec<(String, String)>,
    sums: Vec<Rc<Total>>,
    compared: Vec<Rc<Compared>>,
    /// How many places led to the current one, each through a question about all items.
    depth: usize,
    /// The same for every place, so that what is asked later does not start again
    /// from the last one.
    depths: HashMap<(String, String), usize>,
    /// What is a fixed distance from something else: `i - 1 + 1` is `i` again, and
    /// not another place.
    offsets: HashMap<String, (String, i128)>,
    /// The name for what was asked before.
    known: HashMap<String, String>,
    /// Functions that are called, as they were declared.
    functions: Vec<(usize, usize)>,
    /// The names of terms.
    terms: HashMap<String, String>,
}

/// An [`Kind::Every`] or [`Kind::Count`].
struct Quantified {
    every: bool,
    /// The SMT name of the answer.
    name: String,
    list: String,
    upto: String,
    place: VarId,
    holds: Expr,
    env: Env,
}

/// A [`Mapped`] list, by the SMT names of the two lengths.
struct Made {
    from: String,
    to: String,
    columns: Vec<String>,
    place: VarId,
    values: Vec<Expr>,
    env: Env,
    pc: String,
    only: Option<Only>,
    /// See [`Mapped::by`]. Then all items are taken.
    by: Option<Order>,
}

struct Split {
    count: String,
    column: String,
    more: String,
    text: (Option<usize>, String),
    between: (usize, Rc<str>),
}

/// A [`Joined`] list, by its length.
struct Parts {
    to: String,
    columns: Vec<String>,
    /// Each with the place where it starts.
    pieces: Vec<(String, Part)>,
    pc: String,
}

/// So many places in lists are followed to the lists that these are made of.
const MOST_DERIVED: usize = 1000;

enum Part {
    /// Whether it is there, and what is in each column.
    One(String, Vec<String>),
    Of { list: String, columns: Vec<String>, from: String, upto: String },
}

/// Which items are taken, and functions for where an item goes and where it is from.
#[derive(Clone)]
struct Only {
    holds: Expr,
    goes: String,
    from: String,
}

/// A sum over the items of a list, as a function of the place that it goes up to.
struct Total {
    key: String,
    name: String,
    list: String,
    place: VarId,
    term: Expr,
    env: Env,
}

/// What is added up on one side of a comparison.
enum Side {
    /// This number for each item.
    Each(i128),
    Sum(Rc<Total>),
}

/// Two sums. `above` is a condition: there is an item with more on the left.
struct Compared {
    list: String,
    a: Side,
    b: Side,
    above: String,
}

/// Sums of one list that a new one is compared with.
const MOST_COMPARED: usize = 6;

/// Between which numbers variables and items are, going by simple conditions in
/// `requires`. Only used to guess what may be true for sums.
struct Ranges<'a>(&'a Program, HashMap<String, (i128, i128)>);

/// A text that was put together from two, each with its place in
/// [`Program::texts`] if it is written in the source.
struct Pieces {
    whole: String,
    /// That it is not longer than texts can be. Otherwise there is no such text,
    /// and nothing may be said about it: a claim would hold everywhere, also where
    /// the code never puts it together.
    fits: String,
    first: (Option<usize>, String),
    second: (Option<usize>, String),
}

fn known_text(e: &Expr) -> Option<usize> {
    match e.kind {
        Kind::Text(i, _) => Some(i),
        _ => None,
    }
}

fn relation(at: Where) -> &'static str {
    match at {
        Where::Start => "starts",
        Where::End => "ends",
        Where::Anywhere => "inside",
    }
}

fn says_missing(e: &Expr) -> bool {
    match &e.kind {
        Kind::Not(a) => matches!(a.kind, Kind::Var(_) | Kind::At(..) | Kind::Needs(..)),
        Kind::Or(a, b) => says_missing(a) && says_missing(b),
        _ => false,
    }
}

/// For the length of a text that has a place of its own.
fn length_key(text: &Expr, env: &Env) -> Option<String> {
    match &text.kind {
        Kind::Var(v) | Kind::At(v, _) | Kind::Item(_, v, _) => Some(format!("length {}", env[*v])),
        Kind::Needs(_, value) | Kind::Place(value, _) => length_key(value, env),
        _ => None,
    }
}

impl<'a> Ranges<'a> {
    fn new(prog: &'a Program, f: &Func, env: &Env) -> Ranges<'a> {
        let mut out = Ranges(prog, HashMap::new());
        // Twice, so that conditions can use what comes after them.
        for _ in 0..2 {
            f.requires.iter().for_each(|r| out.learn(r, env));
        }
        out
    }

    fn learn(&mut self, e: &Expr, env: &Env) {
        match &e.kind {
            Kind::And(a, b) => {
                self.learn(a, env);
                self.learn(b, env);
            }
            Kind::Every(_, _, _, p) => self.learn(p, env),
            // `x === undefined || x > 0`: a missing value is never used.
            Kind::Or(a, b) if says_missing(a) => {
                self.learn(b, env);
            }
            Kind::Cmp(op, a, b) if a.ty == Ty::Int => {
                self.limit(a, *op, self.of(b, env), env);
                self.limit(b, op.flip(), self.of(a, env), env);
            }
            _ => {}
        }
    }

    fn limit(&mut self, e: &Expr, op: Cmp, by: (i128, i128), env: &Env) {
        if let (Kind::Abs(a), Cmp::Le | Cmp::Lt | Cmp::Eq) = (&e.kind, op) {
            self.limit(a, Cmp::Le, by, env);
            self.limit(a, Cmp::Ge, (-by.1, -by.0), env);
        }
        if let Kind::Needs(_, value) | Kind::Place(value, _) = &e.kind {
            return self.limit(value, op, by, env);
        }
        // `(x ?? 0) >= 0`
        if let Kind::Ite(_, a, b) = &e.kind
            && matches!(b.kind, Kind::Int(_))
        {
            return self.limit(a, op, by, env);
        }
        let known = match &e.kind {
            Kind::Var(v) | Kind::At(v, _) => env[*v].clone(),
            Kind::Length(t) => match length_key(t, env) {
                Some(key) => key,
                None => return,
            },
            _ => return,
        };
        let (mut low, mut high) = self.of(e, env);
        match op {
            Cmp::Eq => (low, high) = (low.max(by.0), high.min(by.1)),
            Cmp::Ne => {}
            Cmp::Lt => high = high.min(by.1 - 1),
            Cmp::Le => high = high.min(by.1),
            Cmp::Gt => low = low.max(by.0 + 1),
            Cmp::Ge => low = low.max(by.0),
        }
        self.1.insert(known, (low, high));
    }

    fn of(&self, e: &Expr, env: &Env) -> (i128, i128) {
        const ALL: i128 = MAX_SAFE as i128;
        const HUGE: i128 = 1 << 100;
        let of = |e: &Expr| self.of(e, env);
        let ends = |v: [i128; 4]| (v.into_iter().min().unwrap_or(0), v.into_iter().max().unwrap_or(0));
        let join = |a: (i128, i128), b: (i128, i128)| (a.0.min(b.0), a.1.max(b.1));
        let (low, high) = match &e.kind {
            Kind::Int(n) => (*n as i128, *n as i128),
            Kind::Var(v) | Kind::At(v, _) | Kind::Item(_, v, _) => self.1.get(&env[*v]).copied().unwrap_or((-ALL, ALL)),
            Kind::Needs(_, value) | Kind::Place(value, _) => of(value),
            Kind::First(..) => (-1, MAX_LENGTH as i128 - 1),
            Kind::Length(t) => {
                let (l, h) = length_key(t, env).and_then(|key| self.1.get(&key).copied()).unwrap_or((0, ALL));
                (l.max(0), h.min(MAX_TEXT as i128))
            }
            Kind::Neg(a) => (-of(a).1, -of(a).0),
            Kind::Abs(a) => {
                let (l, h) = of(a);
                (if l <= 0 && h >= 0 { 0 } else { l.abs().min(h.abs()) }, l.abs().max(h.abs()))
            }
            Kind::Arith(op, a, b) => {
                let (a, b) = (of(a), of(b));
                match op {
                    Arith::Add => (a.0 + b.0, a.1 + b.1),
                    Arith::Sub => (a.0 - b.1, a.1 - b.0),
                    Arith::Mul => {
                        let by = |x: i128, y: i128| x.saturating_mul(y);
                        ends([by(a.0, b.0), by(a.0, b.1), by(a.1, b.0), by(a.1, b.1)])
                    }
                }
            }
            Kind::Real(..) => (-(1 << 50), 1 << 50),
            Kind::Bits(Bits::Unsigned, ..) => (0, (1 << 32) - 1),
            Kind::Bits(Bits::And, a, b) => match (&a.kind, &b.kind) {
                (_, Kind::Int(n)) | (Kind::Int(n), _) if (0..1 << 31).contains(n) => (0, *n as i128),
                _ => (-(1 << 31), (1 << 31) - 1),
            },
            Kind::Bits(..) => (-(1 << 31), (1 << 31) - 1),
            Kind::Div(op, a, b) => match (op, of(a), of(b)) {
                (Div::Rem, (l, h), (d, most)) if d > 0 => {
                    (if l < 0 { 1 - most } else { 0 }, if h > 0 { most - 1 } else { 0 })
                }
                (Div::Rem, ..) => (-ALL, ALL),
                (_, (l, h), (d, e)) if d > 0 && d == e => (l.div_euclid(d), h.div_euclid(d) + (h % d != 0) as i128),
                (_, (l, h), (d, _)) if d > 0 => (l.min(0), h.max(0)),
                _ => (-ALL, ALL),
            },
            Kind::Ite(_, a, b) => join(of(a), of(b)),
            // Going by what the function promises, whatever its arguments are.
            Kind::Call(i, _, n) => {
                let callee = &self.0.funcs[*i];
                let mut inner: Env = (0..callee.vars.len()).map(|v| v.to_string()).collect();
                let mut ranges = Ranges(self.0, HashMap::new());
                for e in callee.ensures.iter().filter(|e| !e.draft) {
                    inner[e.result[*n]] = "result".into();
                    ranges.learn(&e.pred, &inner);
                }
                ranges.1.get("result").copied().unwrap_or((-ALL, ALL))
            }
            Kind::Pick(_, rows, last) => rows.iter().fold(of(last), |r, (_, v)| join(r, of(v))),
            Kind::Min(v) => {
                let all: Vec<_> = v.iter().map(of).collect();
                (all.iter().map(|r| r.0).min().unwrap_or(0), all.iter().map(|r| r.1).min().unwrap_or(0))
            }
            Kind::Max(v) => {
                let all: Vec<_> = v.iter().map(of).collect();
                (all.iter().map(|r| r.0).max().unwrap_or(0), all.iter().map(|r| r.1).max().unwrap_or(0))
            }
            _ => (-ALL, ALL),
        };
        (low.clamp(-HUGE, HUGE), high.clamp(-HUGE, HUGE))
    }
}

/// Between which numbers something about an item seems to be.
pub fn range(prog: &Program, f: &Func, e: &Expr) -> (i128, i128) {
    let env: Env = (0..f.vars.len()).map(|v| v.to_string()).collect();
    Ranges::new(prog, f, &env).of(e, &env)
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
        about_item: false,
        ranges: Ranges(prog, HashMap::new()),
        columns: HashMap::new(),
        measures: prog.measures(),
        looks: prog.looks_into_texts(),
        whole: if prog.measures() { prog.whole_texts() } else { vec![] },
        throws: vec![],
        returns: String::new(),
        beside: None,
    };
    if g.measures {
        g.about_texts();
    }
    let mut env = vec!["unbound".to_string(); func.vars.len()];
    let mut params = vec![];
    for &p in &func.params {
        env[p] = g.fresh(func.vars[p].ty);
        params.push(env[p].clone());
    }
    g.ranges = Ranges::new(prog, func, &env);
    for l in &func.lists {
        let length = env[l.length].clone();
        g.columns.extend(l.columns.iter().map(|&c| (env[c].clone(), length.clone())));
        writeln!(g.text, "(assert (and (<= 0 {length}) (<= {length} {MAX_LENGTH})))").unwrap();
        // Without any place, nothing would be known about a list that has items.
        g.add_example(&length, "0");
    }
    for r in &func.requires {
        let t = g.eval(r, &env, "true", Mode::Spec);
        g.assume("true", &t);
    }
    let feasible = g.text.clone();
    let throws: Vec<_> = func.throws.iter().map(|t| g.eval(t, &env, "true", Mode::Spec)).collect();
    // Nothing is returned if it throws, so `ensures` is not about that.
    g.returns = throws.iter().fold("true".to_string(), |all, t| {
        let not = g.define(Ty::Bool, format!("(not {t})"));
        g.and(&all, &not)
    });
    g.throws = throws;
    let ready = g.text.len();
    let (lists, abstracted) = (g.lists.clone(), g.abstracted);

    // Definedness of `ensures` for an arbitrary result; the clauses themselves
    // must not leak into the facts, so the text is rolled back afterwards.
    g.abstracted = true;
    let result = g.results(func);
    for e in &func.ensures {
        g.state.clear();
        for (&v, name) in e.result.iter().zip(result.clone()) {
            if !matches!(func.vars[v].ty, Ty::Column(_)) {
                g.state.push((v, name.clone()));
            }
            env[v] = name;
        }
        let returns = g.returns.clone();
        let t = g.eval(&e.pred, &env, &returns, Mode::Spec);
        // Each of them is proved, so the next one can rely on it.
        if !e.draft {
            g.assume(&returns, &t);
        }
    }
    g.abstracted = abstracted;
    g.state.clear();
    g.text.truncate(ready);
    // Names that are gone must not be used again.
    g.lists = lists.clone();

    let trivial = g.trivial(&env);
    g.text.truncate(ready);
    g.lists = lists;
    g.abstracted = abstracted;

    if let Some((pc, _)) = g.exec(&func.body, "true".into(), env) {
        let end = Span::new(func.body_end, func.body_end + 1);
        g.oblige(Fail::MissingReturn, end, &pc, "false");
    }
    Vcs { params, obligations: g.out, feasible, branches: g.branches, trivial }
}

/// Asks whether `new` does the same as `old` for all inputs where `old` stays within
/// what is known here: it does not divide by zero, read what is not there or leave
/// the safe range. `from` gives the place among the parameters of `old` for each one
/// of `new`; results have the same places in both. Nothing is known about calls.
///
/// The second part holds if `old` stays within that for every input.
pub fn compare(old: (&Program, usize), new: (&Program, usize), from: &[usize]) -> (Vcs, Vec<Obligation>) {
    let ((old, i), (new, j)) = (old, new);
    let (before, now) = (&old.funcs[i], &new.funcs[j]);
    let mut whole = old.whole_texts();
    new.whole_texts().into_iter().for_each(|t| if !whole.contains(&t) { whole.push(t) });
    let measures = old.measures() || new.measures();
    let mut g = Gen {
        prog: old,
        func: before,
        text: String::new(),
        next: 0,
        out: vec![],
        branches: vec![],
        abstracted: false,
        state: vec![],
        loops: vec![],
        lists: Lists::default(),
        about_item: false,
        ranges: Ranges(old, HashMap::new()),
        columns: HashMap::new(),
        measures,
        looks: old.looks_into_texts() || new.looks_into_texts(),
        whole: if measures { whole } else { vec![] },
        throws: vec![],
        returns: String::new(),
        beside: Some(Beside {
            old: (old, before),
            ranges: None,
            first: true,
            ends: vec![],
            each: HashMap::new(),
            steps: vec![],
            made: vec![],
            at: None,
            done: vec![],
        }),
    };
    if g.measures {
        g.about_texts();
    }
    let mut env = vec!["unbound".to_string(); before.vars.len()];
    for &p in &before.params {
        env[p] = g.fresh(before.vars[p].ty);
    }
    let mut env_now = vec!["unbound".to_string(); now.vars.len()];
    let mut params = vec![];
    for (&p, &n) in now.params.iter().zip(from) {
        env_now[p] = env[before.params[n]].clone();
        params.push(env_now[p].clone());
    }
    g.ranges = Ranges::new(old, before, &env);
    for l in &before.lists {
        let length = env[l.length].clone();
        g.columns.extend(l.columns.iter().map(|&c| (env[c].clone(), length.clone())));
        writeln!(g.text, "(assert (and (<= 0 {length}) (<= {length} {MAX_LENGTH})))").unwrap();
        g.add_example(&length, "0");
    }
    for r in &before.requires[..before.given] {
        let t = g.eval(r, &env, "true", Mode::Spec);
        g.assume("true", &t);
    }
    let pc = g.checks(before, &env);
    if let Some((pc, _)) = g.exec(&before.body, pc, env) {
        g.oblige(Fail::MissingReturn, Span::default(), &pc, "false");
    }
    // What limits the inputs is taken for granted, but not what somebody claimed.
    let (limited, claimed) = std::mem::take(&mut g.out).into_iter().partition(|o| limits(o.fail));
    g.out = claimed;
    let ends = &g.beside.as_ref().expect("just made").ends;
    let feasible = format!("{}(assert (or false {}))\n", g.text, ends.iter().map(|e| e.0.as_str()).collect::<Vec<_>>().join(" "));

    let ranges = std::mem::replace(&mut g.ranges, Ranges::new(new, now, &env_now));
    let beside = g.beside.as_mut().expect("just made");
    (beside.first, beside.ranges) = (false, Some(ranges));
    (g.prog, g.func) = (new, now);
    g.state.clear();
    let pc = g.checks(now, &env_now);
    if let Some((pc, _)) = g.exec(&now.body, pc, env_now) {
        let end = Span::new(now.body_end, now.body_end + 1);
        g.oblige(Fail::MissingReturn, end, &pc, "false");
    }
    (Vcs { params, obligations: g.out, feasible, branches: vec![], trivial: vec![] }, limited)
}

/// Whether this is about inputs for which JavaScript computes something else than
/// is known here.
pub fn limits(fail: Fail) -> bool {
    matches!(fail, Fail::DivByZero | Fail::Place | Fail::Missing | Fail::Overflow | Fail::Round | Fail::Repeat)
}

impl Gen<'_> {
    /// What is written with `requires` runs first and throws. Gives the condition for
    /// getting past all of them.
    fn checks(&mut self, func: &Func, env: &Env) -> String {
        let mut pc = "true".to_string();
        for r in &func.requires[func.given..] {
            // It is the running code that counts here, with its limits for numbers.
            let holds = self.eval(r, env, &pc, Mode::Code);
            let not = self.define(Ty::Bool, format!("(not {holds})"));
            let throws = self.and(&pc, &not);
            self.ends(None, &throws, r.span);
            pc = self.and(&pc, &holds);
        }
        pc
    }

    /// One version gets to its end here.
    fn ends(&mut self, what: Option<Vec<String>>, pc: &str, span: Span) {
        let beside = self.beside.as_mut().expect("asked before");
        if beside.first {
            beside.ends.push((pc.to_string(), what));
            return;
        }
        for (there, before) in std::mem::take(&mut beside.ends) {
            let same = match (&before, &what) {
                (None, None) => "true".to_string(),
                (Some(a), Some(b)) => self.equal(a, b),
                _ => "false".to_string(),
            };
            let both = self.and(pc, &there);
            self.oblige(Fail::Same, span, &both, &same);
            self.beside.as_mut().expect("as before").ends.push((there, before));
        }
    }

    /// Whether these results are the same: lists have the same items, and what is
    /// missing is missing in both.
    fn equal(&mut self, a: &[String], b: &[String]) -> String {
        let func = self.func;
        let mut parts = vec![];
        let inside = |n: usize| func.made.iter().find(|l| l.columns.contains(&n));
        let mut places = HashMap::new();
        for l in &func.made {
            let k = self.declare(Ty::Int);
            self.add_example(&a[l.length], &k);
            self.add_example(&b[l.length], &k);
            places.insert(l.length, k);
        }
        for (n, (_, ty)) in func.results.iter().enumerate() {
            let list = inside(n);
            let of = |all: &[String], n: usize| match list {
                Some(l) => format!("({} {})", all[n], places[&l.length]),
                None => all[n].clone(),
            };
            let mut only: Vec<String> = list.iter().map(|l| below(&places[&l.length], &a[l.length])).collect();
            for m in func.absent_results.iter().filter(|m| m.values.contains(&n)) {
                let there = of(a, m.there);
                only.push(match &m.kinds {
                    None => there,
                    Some(k) if k.texts.is_empty() => format!("(or (and {} {there}) (and {} (not {there})))", k.has(1), k.has(0)),
                    Some(k) => format!("(or false {})", (0..128).filter(|&i| k.has(i)).map(|i| format!("(= {there} {i})")).collect::<Vec<_>>().join(" ")),
                });
            }
            let _ = ty;
            parts.push(format!("(=> (and true {}) (= {} {}))", only.join(" "), of(a, n), of(b, n)));
        }
        self.define(Ty::Bool, format!("(and true {})", parts.join(" ")))
    }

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
            // Numbers between the two would stand for very long texts.
            ANY_TEXT if self.measures => {
                writeln!(self.text, "(assert (or (and (<= 0 {name}) (< {name} {})) (<= {MAX_TEXTS} {name})))", self.prog.texts.len()).unwrap();
            }
            ANY_TEXT => writeln!(self.text, "(assert (>= {name} 0))").unwrap(),
            Ty::Text(_) => {
                let one: Vec<_> = ty.members().iter().map(|i| format!("(= {name} {i})")).collect();
                writeln!(self.text, "(assert (or false {}))", one.join(" ")).unwrap();
            }
        }
    }

    /// A place in the list that could be any.
    fn anywhere(&mut self, list: &str) -> String {
        let w = self.declare(Ty::Int);
        self.add_example(list, &w);
        w
    }

    /// The same, to ask for something that every item needs. The newer version gets the
    /// place that the older one had: what that one needs there is taken for granted, and
    /// so it is for every place. Nothing else may be said about it.
    fn each(&mut self, list: &str) -> String {
        // A question inside of another one, maybe about the same list, needs its own.
        if self.about_item {
            return self.anywhere(list);
        }
        let known = self.beside.as_ref().and_then(|b| b.at.as_ref().or(b.each.get(list)).cloned());
        let w = known.unwrap_or_else(|| self.anywhere(list));
        self.add_example(list, &w);
        if let Some(b) = &mut self.beside
            && b.at.is_none()
        {
            b.each.insert(list.to_string(), w.clone());
        }
        self.look_back(&w);
        w
    }

    /// Notes what the older version computes for every item.
    fn note(&mut self, step: impl FnOnce() -> Step) {
        if let Some(b) = &mut self.beside
            && b.first
            && b.at.is_none()
            && !self.about_item
        {
            b.steps.push(Rc::new(step()));
        }
    }

    /// The newer version computes something for this place. All steps of the older one
    /// worked, so the one for this place did as well.
    fn look_back(&mut self, place: &str) {
        let Some(b) = &mut self.beside else { return };
        if b.first || b.done.len() == MOST_PLACES || b.done.iter().any(|p| p == place) {
            return;
        }
        b.done.push(place.to_string());
        let steps = b.steps.clone();
        (b.first, b.at) = (true, Some(place.to_string()));
        let ranges = b.ranges.take().expect("set with the newer version");
        let now = (self.prog, self.func);
        (self.prog, self.func) = b.old;
        let ranges = std::mem::replace(&mut self.ranges, ranges);
        let state = (std::mem::take(&mut self.state), self.abstracted, std::mem::take(&mut self.about_item));
        let loops = std::mem::take(&mut self.loops);
        // What was claimed there was asked for any place before.
        let out = std::mem::take(&mut self.out);
        for step in steps {
            match &*step {
                Step::Ask(e, env, pc) => {
                    self.eval(e, env, pc, Mode::Code);
                }
                Step::Map(m, env, pc) => self.map(m, &mut env.clone(), pc),
                Step::Loop(w, counter, env, pc) => {
                    let mut env = env.clone();
                    for v in w.changed() {
                        if env[v] != "unbound" {
                            env[v] = if v == *counter { place.to_string() } else { self.fresh(self.func.vars[v].ty) };
                        }
                    }
                    let from = self.define(Ty::Bool, format!("(<= 0 {place})"));
                    let pc = self.and(pc, &from);
                    let c = self.eval(&w.cond, &env, &pc, Mode::Trusted);
                    let pc = self.and(&pc, &c);
                    for i in &w.invariants {
                        let t = self.eval(i, &env, &pc, Mode::Trusted);
                        self.assume(&pc, &t);
                    }
                    self.loops.push(Exits::default());
                    self.exec(&w.body, pc, env);
                    self.loops.pop();
                }
            }
        }
        self.out = out;
        self.loops = loops;
        (self.state, self.abstracted, self.about_item) = state;
        (self.prog, self.func) = now;
        let ranges = std::mem::replace(&mut self.ranges, ranges);
        let b = self.beside.as_mut().expect("as before");
        (b.first, b.at, b.ranges) = (false, None, Some(ranges));
    }

    /// The answer to a question about the items of a list before a place.
    fn quantified(&mut self, e: &Expr, env: &Env, pc: &str, mode: Mode) -> String {
        let (Kind::Every(list, upto, place, holds)
        | Kind::Count(list, upto, place, holds)
        | Kind::First(list, upto, place, holds)) = &e.kind
        else {
            unreachable!("only for lists")
        };
        let list = env[*list].clone();
        let upto = self.eval(upto, env, pc, mode);
        // What is found for a few places need not be true for a real list, and the
        // code may stop before it gets to an item that fails.
        self.abstracted = true;
        if mode != Mode::Trusted {
            // It has to be computed without a failure for any item.
            let w = self.each(&list);
            let inside = self.define(Ty::Bool, below(&w, &upto));
            let pc = self.and(pc, &inside);
            let mut env = env.clone();
            env[*place] = w;
            let outside = std::mem::replace(&mut self.about_item, true);
            let asked = self.out.len();
            self.eval(holds, &env, &pc, mode);
            self.about_item = outside;
            // JavaScript may never get to the item that fails. So this has to be proved
            // for the older version too, where failures are left out otherwise.
            if self.beside.as_ref().is_some_and(|b| b.first) && !matches!(e.kind, Kind::Count(..)) {
                self.out[asked..].iter_mut().filter(|o| limits(o.fail)).for_each(|o| o.fail = Fail::Assert);
            }
        }
        // A question for an item asks about the places that show the answer, and that
        // can lead back to the first list. Nothing is known about the answer then. They
        // are told about every such place, so they count for more than one.
        let deeper = if self.about_item { 2 } else { 0 };
        if self.lists.depth + deeper > DEPTH {
            return self.declare(e.ty);
        }
        self.lists.depth += deeper;
        let answer = match e.kind {
            Kind::First(..) => self.first(&list, &upto, *place, holds, env),
            _ => self.ask(matches!(e.kind, Kind::Every(..)), &list, &upto, *place, holds, env),
        };
        self.lists.depth -= deeper;
        answer
    }

    /// The first item for which something holds: there is one unless it holds for
    /// none, and it does not hold for those before it.
    fn first(&mut self, list: &str, upto: &str, place: VarId, holds: &Expr, env: &Env) -> String {
        let key = format!("first {list} {upto} {}", asked(holds, env, &[place]));
        if let Some(name) = self.lists.known.get(&key) {
            return name.clone();
        }
        let not = Expr { kind: Kind::Not(Box::new(holds.clone())), ty: Ty::Bool, span: holds.span };
        let none = self.ask(true, list, upto, place, &not, env);
        let name = self.anywhere(list);
        self.lists.known.insert(key, name.clone());
        let there = self.item(holds, env, place, &name);
        let before = self.ask(true, list, &name, place, &not, env);
        let inside = below(&name, upto);
        writeln!(
            self.text,
            "(assert (=> {none} (= {name} (- 1))))\n(assert (=> (not {none}) (and {inside} {there} {before})))"
        )
        .unwrap();
        if is_extreme(list, upto, place, holds, env) {
            writeln!(self.text, "(assert (=> (< 0 {upto}) (not {none})))").unwrap();
        }
        name
    }

    fn ask(&mut self, every: bool, list: &str, upto: &str, place: VarId, holds: &Expr, env: &Env) -> String {
        let key = format!("{every} {list} {upto} {}", asked(holds, env, &[place]));
        if let Some(name) = self.lists.known.get(&key) {
            return name.clone();
        }
        let name = if every {
            self.declare(Ty::Bool)
        } else {
            let one = |n| Box::new(Expr { kind: Kind::Int(n), ty: Ty::Int, span: holds.span });
            let term = Expr { kind: Kind::Ite(Box::new(holds.clone()), one(1), one(0)), ty: Ty::Int, span: holds.span };
            self.sum(list, upto, place, &term, env)
        };
        self.lists.known.insert(key, name.clone());
        let q = Rc::new(Quantified {
            every,
            name: name.clone(),
            list: list.to_string(),
            upto: upto.to_string(),
            place,
            holds: holds.clone(),
            env: env.clone(),
        });
        self.lists.all.push(q.clone());
        for p in self.lists.places.clone() {
            if p.0 == list {
                self.at_place(&p, |g| g.tell(&q, &p.1));
            }
        }
        // If it is not so for all of them, there is one that shows it.
        let example = |g: &mut Self, when: String, holds: bool| {
            let w = g.anywhere(list);
            let there = g.holds_at(&q, &w);
            let there = if holds { there } else { format!("(not {there})") };
            writeln!(g.text, "(assert (=> {when} (and {} {there})))", below(&w, upto)).unwrap();
        };
        if every {
            example(self, format!("(not {name})"), false);
        } else {
            writeln!(self.text, "(assert (=> (<= 0 {upto}) (and (<= 0 {name}) (<= {name} {upto}))))").unwrap();
            example(self, format!("(and (<= 0 {upto}) (< 0 {name}))"), true);
            example(self, format!("(and (<= 0 {upto}) (< {name} {upto}))"), false);
        }
        name
    }

    fn holds_at(&mut self, q: &Quantified, place: &str) -> String {
        self.item(&q.holds, &q.env, q.place, place)
    }

    /// The value of something about an item, for the item at this place.
    fn item(&mut self, e: &Expr, env: &Env, var: VarId, place: &str) -> String {
        let mut env = env.clone();
        env[var] = place.to_string();
        let outside = std::mem::replace(&mut self.about_item, true);
        let t = self.eval(e, &env, "true", Mode::Trusted);
        self.about_item = outside;
        t
    }

    /// Tells something new about a place that was there before.
    fn at_place(&mut self, p: &(String, String), tell: impl FnOnce(&mut Self)) {
        let depth = self.lists.depths.get(p).copied().unwrap_or(0);
        // Never less than now, or two questions could call each other without end.
        let outside = self.lists.depth;
        self.lists.depth = outside.max(depth);
        tell(self);
        self.lists.depth = outside;
    }

    /// Whatever is known about a list is told for this place too.
    fn add_example(&mut self, list: &str, place: &str) {
        let new = (list.to_string(), place.to_string());
        if self.lists.places.contains(&new) {
            return;
        }
        self.lists.depths.insert(new.clone(), self.lists.depth);
        self.lists.places.push(new);
        for q in self.lists.all.clone() {
            if q.list == list {
                self.tell(&q, place);
            }
        }
        for m in self.lists.made.clone() {
            if m.from == list || m.to == list {
                self.tell_made(&m, list, place);
            }
        }
        for t in self.lists.twins.clone() {
            let (same, a, b) = &*t;
            if list == a.to || list == b.to {
                for (x, y) in a.columns.iter().zip(&b.columns) {
                    writeln!(self.text, "(assert (=> (and {same} {}) (= ({x} {place}) ({y} {place}))))", below(place, &a.to)).unwrap();
                }
            }
        }
        for s in self.lists.splits.clone() {
            if s.count == list {
                self.tell_split(&s, place);
            }
        }
        for (glued, of, column, fits) in self.lists.glued.clone() {
            if of == list {
                writeln!(self.text, "(assert (=> (and {fits} {}) (inside ({column} {place}) {glued})))", below(place, list)).unwrap();
            }
        }
        for j in self.lists.joined.clone() {
            if j.to == list || j.pieces.iter().any(|p| matches!(&p.1, Part::Of { list: of, .. } if of == list)) {
                self.tell_joined(&j, list, place);
            }
        }
    }

    fn tell_joined(&mut self, j: &Parts, list: &str, place: &str) {
        // A list that is made of itself twice has twice as many places each time. What
        // is not told is only not known.
        if self.lists.derived.len() > MOST_DERIVED || self.lists.derived.contains(&(j.to.clone(), place.to_string())) {
            return;
        }
        for (start, part) in &j.pieces {
            match part {
                Part::One(only, values) => {
                    if list == j.to {
                        for (c, v) in j.columns.iter().zip(values) {
                            writeln!(self.text, "(assert (=> (and {} {only} (= {place} {start})) (= ({c} {place}) {v})))", j.pc).unwrap();
                        }
                    }
                }
                Part::Of { list: of, columns, from, upto } => {
                    // The same item in either list.
                    let same = |g: &mut Self, new: &str, old: &str| {
                        for (c, d) in j.columns.iter().zip(columns) {
                            writeln!(g.text, "(assert (=> (and {} (<= {from} {old}) (< {old} {upto})) (= ({c} {new}) ({d} {old}))))", j.pc).unwrap();
                        }
                    };
                    if list == j.to {
                        let old = self.define(Ty::Int, format!("(+ {from} (- {place} {start}))"));
                        same(self, place, &old);
                        self.lists.derived.push((j.to.clone(), old.clone()));
                        self.add_example(of, &old);
                    }
                    if list == of {
                        let new = self.define(Ty::Int, format!("(+ {start} (- {place} {from}))"));
                        same(self, &new, place);
                        self.lists.derived.push((j.to.clone(), new.clone()));
                        self.add_example(&j.to, &new);
                    }
                }
            }
        }
    }

    fn lay_out(&mut self, j: &Joined, env: &mut Env, pc: &str) {
        self.abstracted = true;
        if let [Piece::Split(text, between)] = j.pieces.as_slice() {
            let x = self.eval(text, env, pc, Mode::Code);
            let s = self.split((known_text(text), x), between, pc);
            store(env, &j.new, &[s.count.clone(), s.column.clone()]);
            return;
        }
        let mut length = "0".to_string();
        let mut pieces = vec![];
        for p in &j.pieces {
            let start = length.clone();
            let (size, part) = match p {
                Piece::Split(..) => unreachable!("never beside others"),
                Piece::One(only, all) => {
                    let (only, pc) = match only {
                        None => ("true".to_string(), pc.to_string()),
                        Some(only) => {
                            let only = self.eval(only, env, pc, Mode::Code);
                            let pc = self.and(pc, &only);
                            (only, pc)
                        }
                    };
                    let size = if only == "true" { "1".to_string() } else { format!("(ite {only} 1 0)") };
                    (size, Part::One(only, all.iter().map(|e| self.eval(e, env, &pc, Mode::Code)).collect()))
                }
                Piece::Part { list, columns, from, upto } => {
                    let mut e = |e: &Expr| self.eval(e, env, pc, Mode::Code);
                    let (list, from, upto) = (e(list), e(from), e(upto));
                    let columns = columns.iter().map(e).collect();
                    (format!("(- {upto} {from})"), Part::Of { list, columns, from, upto })
                }
            };
            length = self.define(Ty::Int, format!("(+ {start} {size})"));
            pieces.push((start, part));
        }
        let to = self.declare(Ty::Int);
        writeln!(self.text, "(assert (= {to} {length}))").unwrap();
        let columns: Vec<_> = j.new[1..].iter().map(|&v| self.declare(self.func.vars[v].ty)).collect();
        let parts = Rc::new(Parts { to: to.clone(), columns: columns.clone(), pieces, pc: pc.to_string() });
        self.lists.joined.push(parts.clone());
        // Longer lists than there can be make the code stop before it gets further.
        self.columns.extend(columns.iter().map(|c| (c.clone(), to.clone())));
        self.assume(pc, &format!("(<= {to} {MAX_LENGTH})"));
        self.add_example(&to, "0");
        for (start, part) in &parts.pieces {
            match part {
                Part::One(..) => self.add_example(&to, start),
                Part::Of { list, .. } => {
                    for p in self.lists.places.clone() {
                        if p.0 == *list {
                            self.at_place(&p, |g| g.tell_joined(&parts, list, &p.1));
                        }
                    }
                }
            }
        }
        store(env, &j.new, &[vec![to], columns].concat());
    }

    /// Two versions may choose the same items of the same list, each in its words. If
    /// they differ, there is an item that shows it.
    fn find_twins(&mut self, new: &Rc<Made>) {
        // Not while the older one is looked at once more: those lists were there before.
        let Some(b) = self.beside.as_mut().filter(|b| b.at.is_none() && new.only.is_some()) else { return };
        if b.first {
            b.made.push(new.clone());
            return;
        }
        for old in b.made.clone() {
            let (Some(a), Some(b)) = (&old.only, &new.only) else { continue };
            let keys = match (&old.by, &new.by) {
                (None, None) | (Some(Order::Reversed), Some(Order::Reversed)) => None,
                (Some(Order::By(x, i)), Some(Order::By(y, j))) if i == j => Some((x, y)),
                _ => continue,
            };
            if old.to == new.to || old.from != new.from || old.columns.len() != new.columns.len() {
                continue;
            }
            let pairs: Vec<_> = [(&a.holds, &b.holds)].into_iter().chain(old.values.iter().zip(&new.values)).chain(keys).collect();
            // The answers to questions in there may be unknown, which is no difference.
            let mut asks = false;
            pairs.iter().for_each(|(x, y)| [x, y].iter().for_each(|e| e.walk(&mut |e| asks |= e.kind.goes_through().is_some() || matches!(e.kind, Kind::Call(..)))));
            if asks || pairs.iter().any(|(x, y)| x.ty.or(y.ty).is_none()) {
                continue;
            }
            let w = self.anywhere(&new.from);
            let mut both = pairs.into_iter().map(|(x, y)| {
                let (x, y) = (self.item(x, &old.env, old.place, &w), self.item(y, &new.env, new.place, &w));
                (x.clone(), format!("(= {x} {y})"))
            });
            let (taken, chosen) = both.next().expect("whether it is taken");
            let rest: Vec<_> = both.map(|x| x.1).collect();
            let inside = below(&w, &new.from);
            let same = self.declare(Ty::Bool);
            writeln!(self.text, "(assert (=> (and {} {} (=> {inside} (and {chosen} (=> {taken} (and true {}))))) (and {same} (= {} {}))))", old.pc, new.pc, rest.join(" "), old.to, new.to).unwrap();
            self.lists.twins.push(Rc::new((same, old.clone(), new.clone())));
        }
    }

    /// What is at a place of a new list. Only where it is made: elsewhere its
    /// items could be numbers that there are none of.
    fn tell_made(&mut self, m: &Made, list: &str, place: &str) {
        if let Some(only) = &m.only {
            return if let Some(Order::Reversed) = &m.by { self.tell_reversed(m, only, list, place) } else { self.tell_taken(m, only, list, place) };
        }
        for (column, value) in m.columns.iter().zip(&m.values) {
            let value = self.item(value, &m.env, m.place, place);
            writeln!(self.text, "(assert (=> (and {} {}) (= ({column} {place}) {value})))", m.pc, below(place, &m.to)).unwrap();
        }
        // They have the same places.
        self.add_example(&m.from, place);
        self.add_example(&m.to, place);
    }

    /// The item at the other end.
    fn tell_reversed(&mut self, m: &Made, only: &Only, list: &str, place: &str) {
        if self.lists.derived.contains(&(only.from.clone(), place.to_string())) {
            return;
        }
        let there = self.define(Ty::Int, format!("(- {} 1 {place})", m.from));
        self.lists.derived.push((only.from.clone(), there.clone()));
        let (new, old) = if list == m.to { (place, &*there) } else { (&*there, place) };
        self.same_item(m, &below(place, &m.from), new, old);
        self.add_example(if list == m.to { &m.from } else { &m.to }, &there);
    }

    fn tell_taken(&mut self, m: &Made, only: &Only, list: &str, place: &str) {
        let (goes, from, pc) = (&only.goes, &only.from, &m.pc);
        if self.lists.derived.contains(&(from.clone(), place.to_string())) {
            return;
        }
        let derive = |g: &mut Self, function: &str| {
            let there = format!("({function} {place})");
            g.lists.derived.push((from.clone(), there.clone()));
            there
        };
        // Taking some of the items can only move one towards the start.
        let before = |new: &str, old: &str| if m.by.is_some() { "true".to_string() } else { format!("(<= {new} {old})") };
        if list == m.from {
            let there = derive(self, goes);
            let holds = self.item(&only.holds, &m.env, m.place, place);
            let inside = below(place, &m.from);
            writeln!(self.text, "(assert (=> (and {pc} {inside} {holds}) (and {} {} (= ({from} {there}) {place}))))", below(&there, &m.to), before(&there, place)).unwrap();
            self.same_item(m, &format!("(and {inside} {holds})"), &there, place);
            self.in_order(m, from, &there);
            self.add_example(&m.to, &there);
        } else {
            let there = derive(self, from);
            let holds = self.item(&only.holds, &m.env, m.place, &there);
            let inside = below(place, &m.to);
            writeln!(self.text, "(assert (=> (and {pc} {inside}) (and {} {holds} {} (= ({goes} {there}) {place}))))", below(&there, &m.from), before(place, &there)).unwrap();
            self.same_item(m, &inside, place, &there);
            self.in_order(m, from, place);
            self.add_example(&m.from, &there);
        }
    }

    fn same_item(&mut self, m: &Made, when: &str, new: &str, old: &str) {
        for (column, value) in m.columns.iter().zip(&m.values) {
            let value = self.item(value, &m.env, m.place, old);
            writeln!(self.text, "(assert (=> (and {} {when}) (= ({column} {new}) {value})))", m.pc).unwrap();
        }
    }

    /// The items keep their order, or are sorted.
    fn in_order(&mut self, m: &Made, from: &str, place: &str) {
        let key = match &m.by {
            Some(Order::By(key, down)) => Some((self.item(key, &m.env, m.place, &format!("({from} {place})")), key, *down)),
            _ => None,
        };
        let others: Vec<_> = self.lists.taken.iter().filter(|t| t.0 == from).map(|t| t.1.clone()).collect();
        for o in others {
            let both = format!("{} {} {}", m.pc, below(place, &m.to), below(&o, &m.to));
            if let Some((here, key, down)) = &key {
                let there = self.item(key, &m.env, m.place, &format!("({from} {o})"));
                let (first, second) = if *down { (">=", "<=") } else { ("<=", ">=") };
                writeln!(self.text, "(assert (=> (and {both}) (and (=> (<= {place} {o}) ({first} {here} {there})) (=> (<= {o} {place}) ({second} {here} {there})))))").unwrap();
                continue;
            }
            writeln!(self.text, "(assert (=> (and {both}) (= (< {place} {o}) (< ({from} {place}) ({from} {o})))))").unwrap();
        }
        self.lists.taken.push((from.to_string(), place.to_string()));
    }

    /// A list that nothing is known about but that it is one.
    ///
    /// Its length can be computed from others, so it says something about them, and
    /// that is only true if the code gets there.
    fn list(&mut self, length: &str, columns: &[String], pc: &str) {
        self.assume(pc, &format!("(and (<= 0 {length}) (<= {length} {MAX_LENGTH}))"));
        self.columns.extend(columns.iter().map(|c| (c.clone(), length.to_string())));
        self.add_example(length, "0");
    }

    /// New values for the results of a function.
    fn results(&mut self, func: &Func) -> Vec<String> {
        let all: Vec<_> = func.results.iter().map(|r| self.fresh(r.1)).collect();
        for l in &func.made {
            let columns: Vec<_> = l.columns.iter().map(|&c| all[c].clone()).collect();
            self.list(&all[l.length], &columns, "true");
        }
        all
    }

    fn map(&mut self, m: &Mapped, env: &mut Env, pc: &str) {
        self.abstracted = true;
        let from = env[m.list].clone();
        self.note(|| Step::Map(m.clone(), env.clone(), pc.to_string()));
        // Every item has to be computed without a failure.
        let w = self.each(&from);
        let inside = self.define(Ty::Bool, below(&w, &from));
        let here = self.and(pc, &inside);
        let mut one = env.clone();
        one[m.place] = w;
        let outside = std::mem::replace(&mut self.about_item, true);
        let here = match &m.only {
            Some(only) => {
                let holds = self.eval(only, &one, &here, Mode::Code);
                self.and(&here, &holds)
            }
            None => here,
        };
        for e in &m.values {
            self.eval(e, &one, &here, Mode::Code);
        }
        if let Some(Order::By(key, _)) = &m.by {
            // A single item is not compared with anything.
            let two = self.define(Ty::Bool, format!("(<= 2 {from})"));
            let here = self.and(&here, &two);
            self.eval(key, &one, &here, Mode::Code);
        }
        self.about_item = outside;
        let to = self.declare(Ty::Int);
        let length = match &m.only {
            Some(only) => self.ask(false, &from, &from, m.place, only, env),
            None => from.clone(),
        };
        writeln!(self.text, "(assert (= {to} {length}))").unwrap();
        let all = Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: m.span };
        let only = m.only.as_ref().or(m.by.as_ref().map(|_| &all)).map(|holds| {
            let (goes, from) = (self.declare(Ty::Column(Item::Int)), self.declare(Ty::Column(Item::Int)));
            Only { holds: holds.clone(), goes, from }
        });
        let columns: Vec<_> = m.values.iter().zip(&m.new[1..]).map(|(_, &v)| self.declare(self.func.vars[v].ty)).collect();
        let made = Rc::new(Made { from: from.clone(), to: to.clone(), columns: columns.clone(), place: m.place, values: m.values.clone(), env: env.clone(), pc: pc.to_string(), only, by: m.by.clone() });
        self.lists.made.push(made.clone());
        self.list(&to, &columns, pc);
        self.find_twins(&made);
        for p in self.lists.places.clone() {
            if p.0 == from {
                self.at_place(&p, |g| g.tell_made(&made, &from, &p.1));
            }
        }
        store(env, &m.new, &[vec![to], columns].concat());
    }

    /// The same, and what sums get there.
    fn add_place(&mut self, list: &str, place: &str) {
        self.add_example(list, place);
        let new = (list.to_string(), place.to_string());
        if self.lists.steps.contains(&new) {
            return;
        }
        self.lists.steps.push(new);
        for s in self.lists.sums.clone() {
            if s.list == list {
                self.next_sum(&s, place);
            }
        }
        self.add_end(list, place);
        self.add_end(list, &format!("(+ {place} 1)"));
    }

    fn tell(&mut self, q: &Quantified, place: &str) {
        let (holds, inside) = (self.holds_at(q, place), below(place, &q.upto));
        let (name, upto) = (&q.name, &q.upto);
        if q.every {
            writeln!(self.text, "(assert (=> (and {name} {inside}) {holds}))").unwrap();
        } else {
            writeln!(self.text, "(assert (=> (and (= {name} 0) {inside}) (not {holds})))").unwrap();
            writeln!(self.text, "(assert (=> (and (= {name} {upto}) {inside}) {holds}))").unwrap();
        }
    }

    /// The sum of `term` over the items of a list before `upto`.
    fn sum(&mut self, list: &str, upto: &str, place: VarId, term: &Expr, env: &Env) -> String {
        self.abstracted = true;
        // The next item comes from here, even if nothing about it is read.
        self.add_place(list, upto);
        let key = format!("{list} {}", asked(term, env, &[place]));
        let known = self.lists.sums.iter().find(|s| s.key == key).map(|s| s.name.clone());
        let name = known.unwrap_or_else(|| self.new_sum(list, key, place, term, env));
        self.define(Ty::Int, format!("({name} {upto})"))
    }

    fn new_sum(&mut self, list: &str, key: String, place: VarId, term: &Expr, env: &Env) -> String {
        let name = format!("s{}", self.next);
        self.next += 1;
        writeln!(self.text, "(declare-fun {name} (Int) Int)\n(assert (= ({name} 0) 0))").unwrap();
        let s = Rc::new(Total { key, name: name.clone(), list: list.into(), place, term: term.clone(), env: env.clone() });
        let others: Vec<_> = self.lists.sums.iter().filter(|o| o.list == list).cloned().collect();
        self.lists.sums.push(s.clone());
        for p in self.lists.steps.clone() {
            if p.0 == list {
                self.at_place(&p, |g| g.next_sum(&s, &p.1));
            }
        }
        // No item adds less than `low`, or there is one that does. The second is
        // for Z3 to rule out, so a wrong guess for `low` does no harm.
        let (low, high) = self.ranges.of(term, env);
        self.compare(list, Side::Each(low), Side::Sum(s.clone()));
        self.compare(list, Side::Sum(s.clone()), Side::Each(high));
        for o in others.into_iter().take(MOST_COMPARED) {
            self.compare(list, Side::Sum(o.clone()), Side::Sum(s.clone()));
            self.compare(list, Side::Sum(s.clone()), Side::Sum(o));
        }
        name
    }

    fn next_sum(&mut self, s: &Total, place: &str) {
        let t = self.item(&s.term, &s.env, s.place, place);
        let n = &s.name;
        writeln!(self.text, "(assert (=> (<= 0 {place}) (= ({n} (+ {place} 1)) (+ ({n} {place}) {t}))))").unwrap();
    }

    /// If `a` is not above `b` for any item, it is not for their sums either.
    fn compare(&mut self, list: &str, a: Side, b: Side) {
        let w = self.anywhere(list);
        let (x, y) = (self.side(&a, &w), self.side(&b, &w));
        let above = self.define(Ty::Bool, format!("(and {} (> {x} {y}))", below(&w, list)));
        let c = Rc::new(Compared { list: list.into(), a, b, above });
        self.lists.compared.push(c.clone());
        for e in self.lists.ends.clone() {
            if e.0 == list {
                self.compared_at(&c, &e.1);
            }
        }
    }

    fn side(&mut self, s: &Side, place: &str) -> String {
        match s {
            Side::Each(n) => big(*n),
            Side::Sum(s) => self.item(&s.term, &s.env, s.place, place),
        }
    }

    /// Sums up to this place are of interest.
    fn add_end(&mut self, list: &str, end: &str) {
        let new = (list.to_string(), end.to_string());
        if self.lists.ends.contains(&new) {
            return;
        }
        self.lists.ends.push(new);
        for c in self.lists.compared.clone() {
            if c.list == list {
                self.compared_at(&c, end);
            }
        }
    }

    fn compared_at(&mut self, c: &Compared, end: &str) {
        let total = |s: &Side| match s {
            Side::Each(n) => format!("(* {} {end})", big(*n)),
            Side::Sum(s) => format!("({} {end})", s.name),
        };
        let (list, above) = (&c.list, &c.above);
        writeln!(
            self.text,
            "(assert (=> (and (<= 0 {end}) (<= {end} {list})) (or {above} (<= {} {}))))",
            total(&c.a),
            total(&c.b)
        )
        .unwrap();
    }

    /// Names a term, so that later uses do not copy it.
    /// What is this far from something.
    fn away(&mut self, from: String, far: i128) -> String {
        let (from, before) = self.lists.offsets.get(&from).cloned().unwrap_or((from, 0));
        let far = before + far;
        if far == 0 {
            return from;
        }
        let name = self.define(Ty::Int, format!("(+ {from} {})", big(far)));
        self.lists.offsets.insert(name.clone(), (from, far));
        name
    }

    /// What is true about the texts of the program, whatever else is asked.
    fn about_texts(&mut self) {
        for f in ["concat (Int Int)", "after (Int Int)", "before (Int Int)", "digits (Int)", "number (Int)", "length (Int)"] {
            writeln!(self.text, "(declare-fun {f} Int)").unwrap();
        }
        for how in Change::ALL {
            writeln!(self.text, "(declare-fun {} (Int) Int)", how.method()).unwrap();
        }
        writeln!(self.text, "(declare-fun letter (Int Int) Int)\n(declare-fun slice (Int Int Int) Int)\n(declare-fun index-of (Int Int) Int)\n(declare-fun repeat (Int Int) Int)\n(declare-fun swap (Int Int Int) Int)\n(declare-fun swaps (Int Int) Int)").unwrap();
        writeln!(self.text, "(declare-fun pad-start (Int Int Int) Int)\n(declare-fun pad-end (Int Int Int) Int)").unwrap();
        for f in ["starts (Int Int)", "ends (Int Int)", "inside (Int Int)", "is-number (Int)"] {
            writeln!(self.text, "(declare-fun {f} Bool)").unwrap();
        }
        for (i, t) in self.prog.texts.iter().enumerate() {
            writeln!(self.text, "(assert (= (length {i}) {}))", length_of(t)).unwrap();
            match t.parse::<i64>().ok().filter(|n| **t == *n.to_string()) {
                Some(n) => {
                    let n = if n < 0 { format!("(- {})", n.unsigned_abs()) } else { n.to_string() };
                    writeln!(self.text, "(assert (and (= (digits {n}) {i}) (= (number {i}) {n})))").unwrap();
                }
                None => writeln!(self.text, "(assert (not (is-number {i})))").unwrap(),
            }
        }
    }

    /// `made` is for texts that are put together: which number they have says nothing.
    fn length(&mut self, text: &str, made: bool) -> String {
        let term = format!("(length {text})");
        let new = !self.lists.terms.contains_key(&term);
        let length = self.define(Ty::Int, term);
        if new && text.parse::<usize>().is_err() {
            let known = self.prog.texts.len();
            let longest = self.prog.texts.iter().map(|t| length_of(t)).max().unwrap_or(0);
            writeln!(self.text, "(assert (=> (< {text} {known}) (<= 0 {length} {longest})))").unwrap();
            let is = if made { format!("(<= 1 {length} {MAX_TEXT})") } else { format!("(= {length} (+ 1 (mod (- {text} {MAX_TEXTS}) {MAX_TEXT})))") };
            writeln!(self.text, "(assert (=> (<= {known} {text}) {is}))").unwrap();
            writeln!(self.text, "(assert (= (= {length} 0) (= {text} {})))", self.empty()).unwrap();
        }
        length
    }

    fn empty(&self) -> usize {
        self.prog.texts.iter().position(|t| t.is_empty()).expect("the front end asks for it")
    }

    /// Which texts of the program two texts can be together, where one of the two
    /// is written there.
    fn told_by_ends(&mut self, r: &str, a: (Option<usize>, &str), b: (Option<usize>, &str)) {
        let prog = self.prog;
        for (at_start, (e, of)) in [(true, a), (false, b)] {
            let Some(end) = e else { continue };
            let does = if at_start { "starts" } else { "ends" };
            writeln!(self.text, "(assert ({does} {of} {r}))").unwrap();
            // Once for each end.
            if self.lists.terms.insert(format!("{does} {end}"), String::new()).is_some() {
                continue;
            }
            for i in self.whole.clone() {
                let t = &prog.texts[i];
                let rest = if at_start { t.strip_prefix(&*prog.texts[end]) } else { t.strip_suffix(&*prog.texts[end]) };
                let Some(rest) = rest else {
                    writeln!(self.text, "(assert (not ({does} {end} {i})))").unwrap();
                    continue;
                };
                // Otherwise that text is not in the program.
                if let Some(n) = prog.texts.iter().position(|t| **t == *rest) {
                    let (both, part) = if at_start { (format!("(concat {end} {n})"), "after") } else { (format!("(concat {n} {end})"), "before") };
                    writeln!(self.text, "(assert (and (= {both} {i}) (= ({part} {end} {i}) {n})))").unwrap();
                }
            }
        }
    }

    /// Whether this part is there in that text, as far as it can be said without
    /// asking for more. Either can be written in the source.
    fn has(&self, at: Where, whole: &(Option<usize>, String), part: &(Option<usize>, String)) -> String {
        let texts = &self.prog.texts;
        match (whole.0, part.0) {
            (Some(w), Some(p)) => at.holds(&texts[w], &texts[p]).to_string(),
            _ => format!("({} {} {})", relation(at), part.1, whole.1),
        }
    }

    fn within(&mut self, at: Where, whole: (Option<usize>, String), part: (Option<usize>, String)) -> String {
        let term = self.has(at, &whole, &part);
        let new = !self.lists.terms.contains_key(&term);
        let r = self.define(Ty::Bool, term);
        if !new || r == "true" || r == "false" {
            return r;
        }
        let (long, short) = (self.length(&whole.1, false), self.length(&part.1, false));
        let empty = self.empty();
        let (x, y) = (&whole.1, &part.1);
        writeln!(self.text, "(assert (=> {r} (and (<= {short} {long}) (=> (= {short} {long}) (= {x} {y})))))").unwrap();
        writeln!(self.text, "(assert (=> (or (= {x} {y}) (= {y} {empty})) {r}))").unwrap();
        if at != Where::Anywhere {
            writeln!(self.text, "(assert (=> {r} (inside {y} {x})))").unwrap();
        }
        // The texts of the program that one of the two can be.
        for i in self.whole.clone() {
            let text = (Some(i), i.to_string());
            if part.0.is_some() && whole.0.is_none() {
                let is = self.has(at, &text, &part);
                writeln!(self.text, "(assert (= ({} {y} {i}) {is}))", relation(at)).unwrap();
            }
            if whole.0.is_some() && part.0.is_none() {
                let is = self.has(at, &whole, &text);
                writeln!(self.text, "(assert (= ({} {i} {x}) {is}))", relation(at)).unwrap();
            }
        }
        if let Some(p) = part.0 {
            self.compare_parts(at, x, p);
        }
        if !self.lists.parts.iter().any(|q| q.0 == at && q.1.1 == part.1) {
            self.lists.parts.push((at, part.clone()));
            for (letter, _, _) in self.lists.letters.clone() {
                self.edge_letter(&letter, at, &part);
            }
            for made in self.lists.pieces.clone() {
                self.part_of(&made, at, &part);
            }
            for s in self.lists.slices.clone() {
                self.part_of_slice(&s, at, &part);
            }
        }
        r
    }

    /// Two parts of one text, both written in the source: one can say that the
    /// other is there as well, or that it is not.
    fn compare_parts(&mut self, at: Where, x: &str, p: usize) {
        let prog = self.prog;
        let texts = &prog.texts;
        // Every question takes these along, so a long chain only looks at the last ones.
        for (other, _, q) in self.lists.asked.iter().rev().filter(|a| a.1 == x).take(16).cloned().collect::<Vec<_>>() {
            for ((at1, p1), (at2, p2)) in [((at, p), (other, q)), ((other, q), (at, p))] {
                let (one, two) = (format!("({} {p1} {x})", relation(at1)), format!("({} {p2} {x})", relation(at2)));
                if (at1 == at2 || at2 == Where::Anywhere) && at2.holds(&texts[p1], &texts[p2]) {
                    writeln!(self.text, "(assert (=> {one} {two}))").unwrap();
                }
            }
            if at == other && at != Where::Anywhere && !at.holds(&texts[p], &texts[q]) && !at.holds(&texts[q], &texts[p]) {
                let both = [p, q].map(|p| format!("({} {p} {x})", relation(at)));
                writeln!(self.text, "(assert (not (and {} {})))", both[0], both[1]).unwrap();
            }
        }
        self.lists.asked.push((at, x.to_string(), p));
    }

    /// A text of the length 1 at the start or the end is the first or last letter.
    fn edge_letter(&mut self, letter: &str, at: Where, part: &(Option<usize>, String)) {
        let Some(p) = part.0.filter(|p| length_of(&self.prog.texts[*p]) == 1) else { return };
        let Some((_, x, i)) = self.lists.letters.iter().find(|l| l.0 == letter).cloned() else { return };
        let edge = match at {
            Where::Start => format!("(= {i} 0)"),
            Where::End => format!("(= {i} (- (length {x}) 1))"),
            Where::Anywhere => return,
        };
        writeln!(self.text, "(assert (=> (and {edge} ({} {p} {x})) (= {letter} {p})))", relation(at)).unwrap();
    }

    /// `text[i]`, which is only used where the place is in the text.
    fn letter(&mut self, whole: (Option<usize>, String), i: &str) -> String {
        let prog = self.prog;
        let x = &whole.1;
        let term = format!("(letter {x} {i})");
        if let Some(name) = self.lists.terms.get(&term) {
            return name.clone();
        }
        let length = self.length(x, false);
        let r = self.define(ANY_TEXT, term);
        self.typed(&r, ANY_TEXT);
        let one = self.length(&r, true);
        let there = format!("(and (<= 0 {i}) (< {i} {length}))");
        writeln!(self.text, "(assert (=> {there} (and (= {one} 1) (inside {r} {x}) (=> (= {length} 1) (= {r} {x})))))").unwrap();
        writeln!(self.text, "(assert (=> (and {there} (= {i} 0)) (starts {r} {x})))").unwrap();
        writeln!(self.text, "(assert (=> (and {there} (= {i} (- {length} 1))) (ends {r} {x})))").unwrap();
        // What the texts of the program have there.
        let place = i.parse::<i128>().ok();
        let texts = match whole.0 {
            Some(w) => vec![w],
            None if place.is_some() => self.whole.clone(),
            None => vec![],
        };
        for t in texts {
            let count = length_of(&prog.texts[t]).min(64) as i128;
            let places = match place {
                Some(p) => p..(p + 1).min(count).max(p),
                None => 0..count,
            };
            for p in places {
                let is = match crate::ast::letter(&prog.texts[t], p).and_then(|l| prog.texts.iter().position(|t| **t == *l)) {
                    Some(l) => format!("(= (letter {t} {p}) {l})"),
                    None => format!("(<= {MAX_TEXTS} (letter {t} {p}))"),
                };
                writeln!(self.text, "(assert {is})").unwrap();
            }
        }
        self.lists.letters.push((r.clone(), x.clone(), i.to_string()));
        for (at, part) in self.lists.parts.clone() {
            self.edge_letter(&r, at, &part);
        }
        // A letter of a slice is one of the whole text.
        if let Some((_, whole, from, _)) = self.lists.slices.iter().find(|s| s.0 == *x).cloned() {
            let place = if from == "0" { i.to_string() } else { self.define(Ty::Int, format!("(+ {from} {i})")) };
            let same = self.letter(whole, &place);
            writeln!(self.text, "(assert (=> {there} (= {r} {same})))").unwrap();
        }
        r
    }

    /// `text.slice(from, to)`. The places are also given as they are in the source.
    fn slice(&mut self, whole: (Option<usize>, String), from: (Option<i64>, String), to: Option<(Option<i64>, String)>) -> String {
        let prog = self.prog;
        let x = whole.1.clone();
        let length = self.length(&x, false);
        let place = |g: &mut Self, (known, n): &(Option<i64>, String)| match known {
            Some(0) => "0".to_string(),
            _ => g.define(Ty::Int, format!("(ite (< {n} 0) (ite (< (+ {length} {n}) 0) 0 (+ {length} {n})) (ite (< {n} {length}) {n} {length}))")),
        };
        let first = place(self, &from);
        let last = to.as_ref().map_or(length.clone(), |to| place(self, to));
        let term = format!("(slice {x} {first} {last})");
        if let Some(name) = self.lists.terms.get(&term) {
            return name.clone();
        }
        let r = self.define(ANY_TEXT, term);
        self.typed(&r, ANY_TEXT);
        let count = self.length(&r, true);
        writeln!(self.text, "(assert (= {count} (ite (< {first} {last}) (- {last} {first}) 0)))").unwrap();
        writeln!(self.text, "(assert (and (inside {r} {x}) (=> (and (= {first} 0) (= {last} {length})) (= {r} {x}))))").unwrap();
        writeln!(self.text, "(assert (and (=> (= {first} 0) (starts {r} {x})) (=> (= {last} {length}) (ends {r} {x}))))").unwrap();
        // What the texts of the program have there.
        if let (Some(from), to) = (from.0, to.map(|to| to.0))
            && to != Some(None)
        {
            for t in whole.0.map_or(self.whole.clone(), |t| vec![t]) {
                let is = match crate::ast::sliced(&prog.texts[t], from.into(), to.flatten().map(i128::from)).and_then(|new| prog.texts.iter().position(|t| **t == *new)) {
                    Some(n) => format!("(= {r} {n})"),
                    None => format!("(<= {MAX_TEXTS} {r})"),
                };
                writeln!(self.text, "(assert (=> (= {x} {t}) {is}))").unwrap();
            }
        }
        // Where the text was put together, one of its two parts may come out again.
        for made in self.lists.pieces.clone() {
            if made.whole == x {
                let (a, b) = (&made.first.1, &made.second.1);
                let middle = self.length(a, false);
                writeln!(self.text, "(assert (=> (and {} (= {first} 0) (= {last} {middle})) (= {r} {a})))", made.fits).unwrap();
                writeln!(self.text, "(assert (=> (and {} (= {first} {middle}) (= {last} {length})) (= {r} {b})))", made.fits).unwrap();
            }
        }
        let new = (r.clone(), whole.clone(), first.clone(), last);
        self.lists.slices.push(new.clone());
        for (at, part) in self.lists.parts.clone() {
            self.part_of_slice(&new, at, &part);
        }
        let letter = self.letter(whole, &first);
        writeln!(self.text, "(assert (=> (= {count} 1) (= {r} {letter})))").unwrap();
        r
    }

    /// Two texts together, and how long that is.
    fn concat(&mut self, a: (Option<usize>, String), b: (Option<usize>, String)) -> (String, String) {
        let (x, y) = (&a.1, &b.1);
        let term = format!("(concat {x} {y})");
        let new = !self.lists.terms.contains_key(&term);
        let r = self.define(ANY_TEXT, term);
        let lengths = [(&r, true), (x, false), (y, false)].map(|(t, made)| self.length(t, made));
        let [whole, first, second] = lengths;
        let all = format!("(+ {first} {second})");
        if new {
            self.typed(&r, ANY_TEXT);
            let empty = self.empty();
            writeln!(self.text, "(assert (=> (<= {all} {MAX_TEXT}) (= {whole} {all})))").unwrap();
            writeln!(self.text, "(assert (and (=> (= {x} {empty}) (= {r} {y})) (=> (= {y} {empty}) (= {r} {x}))))").unwrap();
            // Either part and the whole say what the other part is.
            writeln!(self.text, "(assert (and (= (after {x} {r}) {y}) (= (before {y} {r}) {x})))").unwrap();
            self.told_by_ends(&r, (a.0, x), (b.0, y));
            if self.looks {
                let fits = self.define(Ty::Bool, format!("(<= {all} {MAX_TEXT})"));
                self.put_together(Pieces { whole: r.clone(), fits, first: a.clone(), second: b.clone() });
            }
        }
        (r, all)
    }

    /// `text.split(between)`. The same text gives the same list.
    fn split(&mut self, text: (Option<usize>, String), between: &(usize, Rc<str>), pc: &str) -> Rc<Split> {
        let known = self.lists.splits.iter().find(|s| s.text.1 == text.1 && s.between.0 == between.0).cloned();
        if let Some(s) = known {
            return s;
        }
        let prog = self.prog;
        let x = text.1.clone();
        let part = (Some(between.0), between.0.to_string());
        let there = self.within(Where::Anywhere, text.clone(), part.clone());
        let long = self.length(&x, false);
        let more = self.occurrences(&x, between, &there, &long);
        let count = self.define(Ty::Int, format!("(+ {more} 1)"));
        let column = self.declare(Ty::Column(Item::Text(u128::MAX)));
        let s = Rc::new(Split { count: count.clone(), column: column.clone(), more: more.clone(), text: text.clone(), between: between.clone() });
        self.lists.splits.push(s.clone());
        // The first item is what comes before the first one of these.
        let place = self.index_of(text.clone(), part);
        let first = self.slice(text.clone(), (Some(0), "0".into()), Some((None, place.clone())));
        let start = self.define(Ty::Int, format!("(+ {place} {})", length_of(&between.1)));
        let rest = self.slice(text.clone(), (None, start), None);
        writeln!(self.text, "(assert (= ({column} 0) (ite {there} {first} {x})))").unwrap();
        writeln!(self.text, "(assert (=> (= {more} 1) (= ({column} 1) {rest})))").unwrap();
        writeln!(self.text, "(assert (and (starts ({column} 0) {x}) (ends ({column} {more}) {x})))").unwrap();
        for t in text.0.map_or(self.whole.clone(), |t| vec![t]) {
            let parts: Vec<_> = prog.texts[t].split(&*between.1).collect();
            let mut is = format!("(= {count} {})", parts.len());
            for (n, p) in parts.iter().enumerate().take(16) {
                match prog.texts.iter().position(|t| **t == **p) {
                    Some(i) => write!(is, " (= ({column} {n}) {i})").unwrap(),
                    None => write!(is, " (<= {MAX_TEXTS} ({column} {n}))").unwrap(),
                }
            }
            writeln!(self.text, "(assert (=> (= {x} {t}) (and {is})))").unwrap();
        }
        self.list(&count, &[column], pc);
        self.add_example(&count, &more);
        s
    }

    /// What is known about an item of a text that was split.
    fn tell_split(&mut self, s: &Split, place: &str) {
        let item = self.define(ANY_TEXT, format!("({} {place})", s.column));
        self.typed(&item, ANY_TEXT);
        let (mine, long) = (self.length(&item, true), self.length(&s.text.1, false));
        let has = self.within(Where::Anywhere, (None, item.clone()), (Some(s.between.0), s.between.0.to_string()));
        let used = length_of(&s.between.1);
        writeln!(self.text, "(assert (=> {} (and (not {has}) (inside {item} {}) (<= (+ {mine} (* {used} {})) {long}))))", below(place, &s.count), s.text.1, s.more).unwrap();
    }

    /// How often a text is in another one, from left to right and not over each other.
    fn occurrences(&mut self, x: &str, part: &(usize, Rc<str>), there: &str, long: &str) -> String {
        let term = format!("(swaps {x} {})", part.0);
        let new = !self.lists.terms.contains_key(&term);
        let count = self.define(Ty::Int, term);
        if new {
            writeln!(self.text, "(assert (and (<= 0 {count}) (<= (* {} {count}) {long}) (= (< 0 {count}) {there})))", length_of(&part.1)).unwrap();
        }
        count
    }

    /// All items of a list that was put together one by one, also with `push`, if they
    /// are not many.
    fn items_of(&self, list: &str, column: &str) -> Option<Vec<String>> {
        let made = self.lists.joined.iter().find(|j| j.to == list)?;
        let at = made.columns.iter().position(|c| *c == column)?;
        let mut items = vec![];
        for p in &made.pieces {
            match &p.1 {
                Part::One(only, all) if only == "true" => items.push(all[at].clone()),
                Part::Of { list, columns, from, upto } if from == "0" && upto == list => items.extend(self.items_of(list, &columns[at])?),
                _ => return None,
            }
            if items.len() > 16 {
                return None;
            }
        }
        Some(items)
    }

    /// `list.join(between)`, and how long that is.
    fn glue(&mut self, g: &Glue, env: &Env) -> (String, String) {
        let (list, column) = (env[g.list].clone(), env[g.column].clone());
        // The parts of a text together again, maybe with something else between them.
        if let Some(s) = self.lists.splits.iter().find(|s| s.count == list && s.column == column).cloned() {
            if s.between.0 == g.between.0 {
                let long = self.length(&s.text.1, false);
                return (s.text.1.clone(), long);
            }
            return self.swapped(true, s.text.clone(), &s.between, &g.between);
        }
        // `[a, b].join(" ")` is `a + " " + b`.
        if let Some(items) = self.items_of(&list, &column)
            && !items.is_empty()
        {
            let known = |t: String| (t.parse::<usize>().ok(), t);
            let mut items = items.into_iter().map(known);
            let mut whole = items.next().expect("asked before");
            let mut long = self.length(&whole.1, false);
            for item in items {
                for next in [known(g.between.0.to_string()), item] {
                    if next.0.is_some_and(|t| self.prog.texts[t].is_empty()) {
                        continue;
                    }
                    let (both, all) = self.concat(whole, next);
                    (whole, long) = ((None, both), all);
                }
            }
            return (whole.1, long);
        }
        let int = |kind| Expr { kind, ty: Ty::Int, span: Span::default() };
        let item = Expr { kind: Kind::At(g.column, g.place), ty: ANY_TEXT, span: Span::default() };
        let items = self.sum(&list, &list, g.place, &int(Kind::Length(Box::new(item))), env);
        let used = length_of(&g.between.1);
        let all = self.define(Ty::Int, format!("(+ {items} (ite (< 0 {list}) (* {used} (- {list} 1)) 0))"));
        let key = format!("glue {list} {column} {}", g.between.0);
        if let Some(name) = self.lists.known.get(&key) {
            return (name.clone(), all);
        }
        let r = self.fresh(ANY_TEXT);
        self.lists.known.insert(key, r.clone());
        let long = self.length(&r, true);
        // Nothing is said about longer ones, which make the code stop.
        let fits = self.define(Ty::Bool, format!("(<= {all} {MAX_TEXT})"));
        writeln!(self.text, "(assert (=> {fits} (= {long} {all})))").unwrap();
        writeln!(self.text, "(assert (=> (= {list} 1) (= {r} ({column} 0))))").unwrap();
        writeln!(self.text, "(assert (=> (and {fits} (< 0 {list})) (and (starts ({column} 0) {r}) (ends ({column} (- {list} 1)) {r}))))").unwrap();
        writeln!(self.text, "(assert (=> (and {fits} (< 1 {list})) (inside {} {r})))", g.between.0).unwrap();
        self.lists.glued.push((r.clone(), list.clone(), column.clone(), fits.clone()));
        for p in self.lists.places.clone() {
            if p.0 == list {
                writeln!(self.text, "(assert (=> (and {fits} {}) (inside ({column} {}) {r})))", below(&p.1, &list), p.1).unwrap();
            }
        }
        self.add_example(&list, "0");
        (r, all)
    }

    /// `text.repeat(n)`, and how long that is.
    fn repeat(&mut self, whole: (Option<usize>, String), n: &str) -> (String, String) {
        let prog = self.prog;
        let x = whole.1.clone();
        let one = match whole.0 {
            Some(t) => length_of(&prog.texts[t]).to_string(),
            None => self.length(&x, false),
        };
        let all = self.define(Ty::Int, format!("(* {one} {n})"));
        let term = format!("(repeat {x} {n})");
        let new = !self.lists.terms.contains_key(&term);
        let r = self.define(ANY_TEXT, term);
        if !new {
            return (r, all);
        }
        self.typed(&r, ANY_TEXT);
        let (long, empty) = (self.length(&r, true), self.empty());
        // Nothing is said about longer ones, which make the code stop.
        let fits = self.define(Ty::Bool, format!("(and (<= 0 {n}) (<= {all} {MAX_TEXT}))"));
        writeln!(self.text, "(assert (=> {fits} (and (= {long} {all}) (=> (= {n} 0) (= {r} {empty})) (=> (= {n} 1) (= {r} {x})))))").unwrap();
        let (starts, ends) = (self.within(Where::Start, (None, r.clone()), whole.clone()), self.within(Where::End, (None, r.clone()), whole.clone()));
        writeln!(self.text, "(assert (=> (and {fits} (< 0 {n})) (and {starts} {ends})))").unwrap();
        for t in whole.0.map_or(self.whole.clone(), |t| vec![t]) {
            let Some(n) = n.parse::<usize>().ok().filter(|n| n * prog.texts[t].len() <= 200) else { break };
            let is = match prog.texts.iter().position(|x| **x == prog.texts[t].repeat(n)) {
                Some(i) => format!("(= {r} {i})"),
                None => format!("(<= {MAX_TEXTS} {r})"),
            };
            writeln!(self.text, "(assert (=> (= {x} {t}) {is}))").unwrap();
        }
        (r, all)
    }

    /// `text.replaceAll(old, new)` or `replace`, and how long that is.
    fn swapped(&mut self, every: bool, whole: (Option<usize>, String), old: &(usize, Rc<str>), new: &(usize, Rc<str>)) -> (String, String) {
        let prog = self.prog;
        let x = whole.1.clone();
        let (short, more) = (length_of(&old.1), length_of(&new.1) - length_of(&old.1));
        let part = (Some(old.0), old.0.to_string());
        let there = self.within(Where::Anywhere, whole.clone(), part.clone());
        let long = self.length(&x, false);
        let r = if every {
            let known = format!("(swap {x} {} {})", old.0, new.0);
            let first = !self.lists.terms.contains_key(&known);
            let r = self.define(ANY_TEXT, known);
            let count = self.occurrences(&x, old, &there, &long);
            let all = format!("(+ {long} (* {} {count}))", int(more));
            if first {
                self.typed(&r, ANY_TEXT);
                let after = self.length(&r, true);
                writeln!(self.text, "(assert (and (=> (not {there}) (= {r} {x})) (=> (<= {all} {MAX_TEXT}) (= {after} {all}))))").unwrap();
                let made = (Some(new.0), new.0.to_string());
                let has = self.within(Where::Anywhere, (None, r.clone()), made);
                writeln!(self.text, "(assert (=> (and {there} (<= {all} {MAX_TEXT})) {has}))").unwrap();
                if short == 1 && !new.1.contains(&*old.1) {
                    let left = self.within(Where::Anywhere, (None, r.clone()), part);
                    writeln!(self.text, "(assert (=> (<= {all} {MAX_TEXT}) (not {left})))").unwrap();
                }
            }
            (r, all)
        } else {
            let place = self.index_of(whole.clone(), part);
            let end = self.define(Ty::Int, format!("(+ {place} {short})"));
            let (before, after) = (self.slice(whole.clone(), (Some(0), "0".into()), Some((None, place))), self.slice(whole.clone(), (None, end), None));
            let (first, _) = self.concat((None, before), (Some(new.0), new.0.to_string()));
            let (made, _) = self.concat((None, first), (None, after));
            let r = self.define(ANY_TEXT, format!("(ite {there} {made} {x})"));
            (r, format!("(+ {long} (ite {there} {} 0))", int(more)))
        };
        for t in whole.0.map_or(self.whole.clone(), |t| vec![t]) {
            let made = crate::ast::swapped(every, &prog.texts[t], &old.1, &new.1);
            let is = match prog.texts.iter().position(|x| **x == *made) {
                Some(i) => format!("(= {} {i})", r.0),
                None => format!("(<= {MAX_TEXTS} {})", r.0),
            };
            writeln!(self.text, "(assert (=> (= {x} {t}) {is}))").unwrap();
        }
        r
    }

    /// `text.indexOf(part)`
    fn index_of(&mut self, whole: (Option<usize>, String), part: (Option<usize>, String)) -> String {
        let prog = self.prog;
        let (x, p) = (whole.1.clone(), part.1.clone());
        let term = format!("(index-of {x} {p})");
        if let Some(name) = self.lists.terms.get(&term) {
            return name.clone();
        }
        let r = self.define(Ty::Int, term);
        let there = self.within(Where::Anywhere, whole.clone(), part.clone());
        let first = self.within(Where::Start, whole.clone(), part.clone());
        let last = self.within(Where::End, whole.clone(), part.clone());
        let (long, short) = (self.length(&x, false), self.length(&p, false));
        let end = self.define(Ty::Int, format!("(+ {r} {short})"));
        writeln!(self.text, "(assert (and (<= (- 1) {r}) (= (= {r} (- 1)) (not {there})) (=> {there} (<= {end} {long})) (= (= {r} 0) {first})))").unwrap();
        writeln!(self.text, "(assert (=> (and {there} (= {end} {long})) {last}))").unwrap();
        if let Some(p) = part.0 {
            for t in whole.0.map_or(self.whole.clone(), |t| vec![t]) {
                writeln!(self.text, "(assert (=> (= {x} {t}) (= {r} {})))", int(crate::ast::index_of(&prog.texts[t], &prog.texts[p]))).unwrap();
            }
        }
        // What is there, and that it is not before.
        let here = self.slice(whole.clone(), (None, r.clone()), Some((None, end)));
        writeln!(self.text, "(assert (=> {there} (= {here} {p})))").unwrap();
        let before = self.slice(whole, (Some(0), "0".into()), Some((None, r.clone())));
        let again = self.within(Where::Anywhere, (None, before), part);
        writeln!(self.text, "(assert (=> (and {there} (< 0 {short})) (not {again})))").unwrap();
        r
    }

    /// Whether a slice starts or ends with something, going by the whole text.
    fn part_of_slice(&mut self, s: &(String, (Option<usize>, String), String, String), at: Where, part: &(Option<usize>, String)) {
        let (r, whole, first, last) = s;
        let (mine, all) = (self.has(at, &(None, r.clone()), part), self.has(at, whole, part));
        let (long, short) = (self.length(r, true), self.length(&part.1, false));
        let edge = match at {
            Where::Anywhere => return writeln!(self.text, "(assert (=> {mine} {all}))").unwrap(),
            Where::Start => format!("(= {first} 0)"),
            Where::End => format!("(= {last} {})", self.length(&whole.1, false)),
        };
        writeln!(self.text, "(assert (=> {edge} (= {mine} (and {all} (<= {short} {long})))))").unwrap();
        // One that is as long as the slice is all of it.
        writeln!(self.text, "(assert (= (and {mine} (= {short} {long})) (= {r} {})))", part.1).unwrap();
    }

    /// `text.trim()` and the like.
    fn changed(&mut self, how: Change, x: &str) -> String {
        let prog = self.prog;
        let f = how.method();
        let term = format!("({f} {x})");
        if let Some(name) = self.lists.terms.get(&term) {
            return name.clone();
        }
        let r = self.define(ANY_TEXT, term);
        self.typed(&r, ANY_TEXT);
        let (before, after) = (self.length(x, false), self.length(&r, true));
        let empty = self.empty();
        writeln!(self.text, "(assert (= ({f} {r}) {r}))").unwrap();
        if how.trims() {
            writeln!(self.text, "(assert (and (<= {after} {before}) (=> (= {after} {before}) (= {r} {x})) (inside {r} {x})))").unwrap();
            match how {
                Change::TrimStart => writeln!(self.text, "(assert (ends {r} {x}))").unwrap(),
                Change::TrimEnd => writeln!(self.text, "(assert (starts {r} {x}))").unwrap(),
                _ => {}
            }
        } else {
            // Some letters become up to three, and none gets lost.
            writeln!(self.text, "(assert (and (<= {before} {after}) (<= {after} (* 3 {before})) (= (= {r} {empty}) (= {x} {empty}))))").unwrap();
        }
        if self.lists.terms.insert(format!("all {f}"), String::new()).is_none() {
            for t in 0..prog.texts.len() {
                let Some(new) = how.of(&prog.texts[t]) else { continue };
                let is = match prog.texts.iter().position(|t| **t == *new) {
                    Some(n) => format!("(= ({f} {t}) {n})"),
                    None => format!("(and (<= {MAX_TEXTS} ({f} {t})) (= (length ({f} {t})) {}))", length_of(&new)),
                };
                writeln!(self.text, "(assert {is})").unwrap();
            }
        }
        r
    }

    fn put_together(&mut self, made: Pieces) {
        let (r, x, y, fits) = (&made.whole, &made.first.1, &made.second.1, &made.fits);
        writeln!(self.text, "(assert (=> {fits} (and (starts {x} {r}) (ends {y} {r}) (inside {x} {r}) (inside {y} {r}))))").unwrap();
        // Two slices that belong together.
        let slice = |g: &Self, name: &str| g.lists.slices.iter().find(|s| s.0 == name).cloned();
        if let (Some(a), Some(b)) = (slice(self, x), slice(self, y))
            && a.1.1 == b.1.1
        {
            let (whole, length) = (&a.1.1, self.length(&a.1.1, false));
            writeln!(self.text, "(assert (=> (and (= {} 0) (= {} {}) (= {} {length})) (= {r} {whole})))", a.2, a.3, b.2, b.3).unwrap();
        }
        let made = Rc::new(made);
        self.lists.pieces.push(made.clone());
        for (at, part) in self.lists.parts.clone() {
            self.part_of(&made, at, &part);
        }
    }

    /// What the two pieces say about a part of the whole.
    fn part_of(&mut self, made: &Pieces, at: Where, part: &(Option<usize>, String)) {
        let prog = self.prog;
        let r = self.has(at, &(None, made.whole.clone()), part);
        let [first, second] = [&made.first, &made.second].map(|t| self.has(at, t, part));
        let one = part.0.is_some_and(|p| length_of(&prog.texts[p]) == 1);
        let empty = self.empty();
        let fits = &made.fits;
        match at {
            Where::Anywhere if one => writeln!(self.text, "(assert (=> {fits} (= {r} (or {first} {second}))))"),
            Where::Anywhere => writeln!(self.text, "(assert (=> (and {fits} (or {first} {second})) {r}))"),
            Where::Start | Where::End => {
                let (edge, other) = if at == Where::Start { (&made.first, first) } else { (&made.second, second) };
                writeln!(self.text, "(assert (=> (and {fits} {other}) {r}))").unwrap();
                // Neither starts with the other one, so the whole does not either.
                if let (Some(e), Some(p)) = (edge.0, part.0)
                    && !at.holds(&prog.texts[p], &prog.texts[e])
                    && !at.holds(&prog.texts[e], &prog.texts[p])
                {
                    writeln!(self.text, "(assert (=> {fits} (not {r})))").unwrap();
                }
                if one {
                    writeln!(self.text, "(assert (=> (and {fits} (not (= {} {empty}))) (= {r} {other})))", edge.1).unwrap();
                }
                Ok(())
            }
        }
        .unwrap();
    }

    fn define(&mut self, ty: Ty, term: String) -> String {
        if !term.starts_with('(') {
            return term;
        }
        // One name for one term: Z3 then sees at once that two of them are equal,
        // which it can take very long to find out about products.
        if let Some(name) = self.lists.terms.get(&term) {
            return name.clone();
        }
        let name = self.declare(ty);
        writeln!(self.text, "(assert (= {name} {term}))").unwrap();
        self.lists.terms.insert(term, name.clone());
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
                let far = match (op, &a.kind, &b.kind) {
                    (Arith::Add, _, Kind::Int(n)) => Some((a, *n as i128)),
                    (Arith::Sub, _, Kind::Int(n)) => Some((a, -(*n as i128))),
                    (Arith::Add, Kind::Int(n), _) => Some((b, *n as i128)),
                    _ => None,
                };
                let r = if let Some((from, far)) = far {
                    let from = self.eval(from, env, pc, mode);
                    let r = self.away(from.clone(), far);
                    self.consists(&r, "bvadd", &from, &int(far as i64));
                    r
                } else {
                    let a = self.eval(a, env, pc, mode);
                    let b = self.eval(b, env, pc, mode);
                    let (op, how) = match op {
                        Arith::Add => ("+", "bvadd"),
                        Arith::Sub => ("-", "bvsub"),
                        Arith::Mul => ("*", "bvmul"),
                    };
                    let r = self.define(Ty::Int, format!("({op} {a} {b})"));
                    self.consists(&r, how, &a, &b);
                    r
                };
                if mode == Mode::Code {
                    self.oblige(Fail::Overflow, e.span, pc, &safe(&r));
                }
                r
            }
            Kind::Bits(op, a, b) => {
                let known = |e: &Expr| crate::ast::place_in_source(e);
                let (m, n) = (known(a), known(b));
                let (a, b) = (self.eval(a, env, pc, mode), self.eval(b, env, pc, mode));
                let (x, y) = (a.clone(), b.clone());
                let r = self.bits(*op, (m, a), (n, b));
                let how = match op {
                    Bits::And => "bvand",
                    Bits::Or => "bvor",
                    Bits::Xor => "bvxor",
                    Bits::Left => "bvshl",
                    Bits::Right => "bvashr",
                    Bits::Unsigned => "bvlshr",
                };
                self.consists(&r, how, &x, &y);
                if (m.is_none() && n.is_none() || matches!(op, Bits::Left | Bits::Right | Bits::Unsigned) && n.is_none()) && !self.lists.bitwise {
                    self.lists.bitwise = true;
                    for (op, a, b) in std::mem::take(&mut self.lists.ordered) {
                        self.compare_words(op, &a, &b);
                    }
                }
                r
            }
            Kind::Real(op, how, v) => {
                let whole: Vec<_> = v.iter().map(|e| self.eval(e, env, pc, mode)).collect();
                self.real(*op, how, &whole, e.span, pc, mode)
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
                let whole = a.ty == Ty::Int && b.ty == Ty::Int;
                let a = self.eval(a, env, pc, mode);
                let b = self.eval(b, env, pc, mode);
                if whole && self.lists.bitwise {
                    self.compare_words(*op, &a, &b);
                } else if whole {
                    self.lists.ordered.push((*op, a.clone(), b.clone()));
                }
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
                // Only the entry that the key leads to is computed, and what is told
                // meanwhile only holds then.
                let plain = |e: &Expr| matches!(e.kind, Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) | Kind::Var(_));
                let all_plain = rows.iter().all(|r| plain(&r.1)) && plain(last);
                let mut rest = pc.to_string();
                let mut done = vec![];
                for (k, v) in rows {
                    let k = self.eval(k, env, pc, mode);
                    if all_plain {
                        done.push((k, self.eval(v, env, pc, mode)));
                        continue;
                    }
                    let is = self.define(Ty::Bool, format!("(= {key} {k})"));
                    let not = self.define(Ty::Bool, format!("(not {is})"));
                    let here = self.and(&rest, &is);
                    done.push((k, self.eval(v, env, &here, mode)));
                    rest = self.and(&rest, &not);
                }
                let last = self.eval(last, env, &rest, mode);
                let term = done.into_iter().rev().fold(last, |rest, (k, v)| format!("(ite (= {key} {k}) {v} {rest})"));
                self.define(e.ty, term)
            }
            Kind::Every(..) | Kind::Count(..) | Kind::First(..) => {
                if mode == Mode::Code {
                    self.note(|| Step::Ask(e.clone(), env.clone(), pc.to_string()));
                }
                self.quantified(e, env, pc, mode)
            }
            Kind::Sum(s) => {
                if mode == Mode::Code {
                    self.note(|| Step::Ask(e.clone(), env.clone(), pc.to_string()));
                }
                let list = env[s.list].clone();
                let upto = self.eval(&s.upto, env, pc, mode);
                let start = s.step.as_ref().map(|step| self.eval(&step.start, env, pc, mode));
                if mode != Mode::Trusted {
                    // Every step has to work, whatever the item is.
                    self.abstracted = true;
                    let w = self.each(&list);
                    self.add_place(&list, &w);
                    let inside = self.define(Ty::Bool, below(&w, &upto));
                    let pc = self.and(pc, &inside);
                    let mut inner = env.clone();
                    inner[s.place] = w.clone();
                    match (&s.step, &start) {
                        (Some(step), Some(start)) => {
                            let before = self.sum(&list, &w, s.place, &s.term, env);
                            inner[step.sum] = self.define(Ty::Int, format!("(+ {start} {before})"));
                            self.eval(&step.value, &inner, &pc, mode)
                        }
                        _ => self.eval(&s.term, &inner, &pc, mode),
                    };
                }
                let sum = self.sum(&list, &upto, s.place, &s.term, env);
                let Some(start) = start else { return sum };
                let r = self.define(Ty::Int, format!("(+ {start} {sum})"));
                if mode == Mode::Code {
                    // It is the start, or what the last step gave.
                    self.assume(pc, &safe(&r));
                }
                r
            }
            Kind::Item(list, column, place) => {
                let (list, i) = (env[*list].clone(), self.eval(place, env, pc, mode));
                if mode != Mode::Trusted {
                    self.oblige(Fail::Place, e.span, pc, &below(&i, &list));
                }
                // What holds for all items holds for this one. In something about all
                // items, as in `xs.every((x, i) => i === 0 || xs[i - 1] <= x)`, each
                // place leads to the next one, without end.
                let deeper = usize::from(self.about_item);
                if self.lists.depth + deeper <= DEPTH {
                    self.lists.depth += deeper;
                    self.add_place(&list, &i);
                    self.lists.depth -= deeper;
                }
                let name = self.define(e.ty, format!("({} {i})", env[*column]));
                self.typed(&name, e.ty);
                name
            }
            Kind::Needs(there, value) => {
                let always = matches!(there.kind, Kind::Bool(true));
                let there = self.eval(there, env, pc, mode);
                if mode != Mode::Trusted && !always {
                    self.oblige(Fail::Missing, e.span, pc, &there);
                }
                self.eval(value, env, pc, mode)
            }
            Kind::Place(place, all) => {
                let i = self.eval(place, env, pc, mode);
                if mode != Mode::Trusted {
                    let goal = match all {
                        Entries::First(length) => format!("(and (<= 0 {i}) (< {i} {length}))"),
                        Entries::These(all) => {
                            format!("(or false{})", all.iter().map(|&n| format!(" (= {i} {})", int(n))).collect::<String>())
                        }
                    };
                    self.oblige(Fail::Missing, e.span, pc, &goal);
                }
                i
            }
            Kind::Upto(list, place) => {
                let i = self.eval(place, env, pc, mode);
                if mode != Mode::Trusted {
                    let goal = format!("(and (<= 0 {i}) (<= {i} {}))", env[*list]);
                    self.oblige(Fail::Upto, e.span, pc, &goal);
                }
                i
            }
            Kind::At(column, place) => {
                if !self.about_item
                    && let Some(list) = self.columns.get(&env[*column]).cloned()
                {
                    self.add_place(&list, &env[*place]);
                }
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
            Kind::Digits(a) => {
                self.abstracted = true;
                let n = self.eval(a, env, pc, mode);
                let new = !self.lists.terms.contains_key(&format!("(digits {n})"));
                let r = self.define(ANY_TEXT, format!("(digits {n})"));
                if new {
                    self.typed(&r, ANY_TEXT);
                    let length = self.length(&r, true);
                    // Further away from zero there are exponents.
                    writeln!(self.text, "(assert (=> {} (and (is-number {r}) (= (number {r}) {n}) (<= 1 {length} 17))))", safe(&n)).unwrap();
                    for digits in 1..=4u32 {
                        let next = 10i64.pow(digits);
                        writeln!(self.text, "(assert (and (=> (and (<= 0 {n}) (< {n} {next})) (<= {length} {digits})) (=> (and (<= {next} {n}) (<= {n} {MAX_SAFE})) (< {digits} {length}))))").unwrap();
                    }
                }
                r
            }
            Kind::Concat(a, b) => {
                self.abstracted = true;
                let (x, y) = (self.eval(a, env, pc, mode), self.eval(b, env, pc, mode));
                let (r, all) = self.concat((known_text(a), x), (known_text(b), y));
                // Longer texts than there can be make the code stop.
                if mode == Mode::Code {
                    self.assume(pc, &format!("(<= {all} {MAX_TEXT})"));
                }
                r
            }
            Kind::Repeat(a, n) => {
                self.abstracted = true;
                let (x, n) = (self.eval(a, env, pc, mode), self.eval(n, env, pc, mode));
                if mode != Mode::Trusted {
                    self.oblige(Fail::Repeat, e.span, pc, &format!("(<= 0 {n})"));
                }
                let (r, all) = self.repeat((known_text(a), x), &n);
                if mode == Mode::Code {
                    self.assume(pc, &format!("(<= {all} {MAX_TEXT})"));
                }
                r
            }
            Kind::Glue(g) => {
                self.abstracted = true;
                let (r, all) = self.glue(g, env);
                if mode == Mode::Code {
                    self.assume(pc, &format!("(<= {all} {MAX_TEXT})"));
                }
                r
            }
            Kind::Swap(every, a, old, new) => {
                self.abstracted = true;
                let x = self.eval(a, env, pc, mode);
                let (r, all) = self.swapped(*every, (known_text(a), x), old, new);
                if mode == Mode::Code {
                    self.assume(pc, &format!("(<= {all} {MAX_TEXT})"));
                }
                r
            }
            Kind::Changed(how, a) => {
                self.abstracted = true;
                let a = self.eval(a, env, pc, mode);
                self.changed(*how, &a)
            }
            Kind::Pad(at, a, n, (fill, letters)) => {
                self.abstracted = true;
                let (x, n) = (self.eval(a, env, pc, mode), self.eval(n, env, pc, mode));
                let prog = self.prog;
                let f = if *at == Where::Start { "pad-start" } else { "pad-end" };
                let term = format!("({f} {x} {n} {fill})");
                let new = !self.lists.terms.contains_key(&term);
                let r = self.define(ANY_TEXT, term);
                if new {
                    self.typed(&r, ANY_TEXT);
                    let (before, after) = (self.length(&x, false), self.length(&r, true));
                    // Nothing is said about longer ones, which make the code stop.
                    let fits = format!("(<= {n} {MAX_TEXT})");
                    let other = if *at == Where::Start { "ends" } else { "starts" };
                    writeln!(self.text, "(assert (=> (<= {n} {before}) (= {r} {x})))").unwrap();
                    writeln!(self.text, "(assert (=> (and {fits} (< {before} {n})) (= {after} {n})))").unwrap();
                    writeln!(self.text, "(assert (=> {fits} (and ({other} {x} {r}) (inside {x} {r}))))").unwrap();
                    if let Ok(n) = n.parse::<usize>().map_err(|_| ()).and_then(|n| if n <= 64 { Ok(n) } else { Err(()) }) {
                        for t in self.whole.clone() {
                            let new = crate::ast::padded(*at, &prog.texts[t], n, letters);
                            if let Some(i) = prog.texts.iter().position(|t| **t == *new) {
                                writeln!(self.text, "(assert (= ({f} {t} {n} {fill}) {i}))").unwrap();
                            }
                        }
                    }
                }
                if mode == Mode::Code {
                    self.assume(pc, &format!("(<= {n} {MAX_TEXT})"));
                }
                r
            }
            Kind::Letter(outside, a, i) => {
                self.abstracted = true;
                let (x, i) = (self.eval(a, env, pc, mode), self.eval(i, env, pc, mode));
                let length = self.length(&x, false);
                let there = format!("(and (<= 0 {i}) (< {i} {length}))");
                if *outside == Outside::Fails && mode != Mode::Trusted {
                    self.oblige(Fail::Missing, e.span, pc, &there);
                }
                let letter = self.letter((known_text(a), x), &i);
                match outside {
                    Outside::Fails => letter,
                    Outside::Empty => {
                        let empty = self.empty();
                        self.define(ANY_TEXT, format!("(ite {there} {letter} {empty})"))
                    }
                }
            }
            Kind::Slice(a, from, to) => {
                self.abstracted = true;
                let x = self.eval(a, env, pc, mode);
                let mut place = |e: &Expr| (crate::ast::place_in_source(e), self.eval(e, env, pc, mode));
                let (from, to) = (place(from), to.as_ref().map(|e| place(e)));
                self.slice((known_text(a), x), from, to)
            }
            Kind::IndexOf(a, b) => {
                self.abstracted = true;
                let (x, y) = (self.eval(a, env, pc, mode), self.eval(b, env, pc, mode));
                self.index_of((known_text(a), x), (known_text(b), y))
            }
            Kind::Within(at, a, b) => {
                self.abstracted = true;
                let (x, y) = (self.eval(a, env, pc, mode), self.eval(b, env, pc, mode));
                self.within(*at, (known_text(a), x), (known_text(b), y))
            }
            Kind::Length(a) => {
                let a = self.eval(a, env, pc, mode);
                self.length(&a, false)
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

    /// A result of a function. Verified functions only depend on their arguments,
    /// so the same call gives the same.
    fn result(&mut self, func: usize, n: usize, args: &[String]) -> String {
        let callee = &self.prog.funcs[func];
        let ty = callee.results[n].1;
        let sort = |ty| if ty == Ty::Bool { "Bool" } else { "Int" };
        let known = self.lists.functions.iter().position(|f| *f == (func, n));
        // Numbered as they come, so that it does not matter where they are written.
        let name = format!("f{}", known.unwrap_or(self.lists.functions.len()));
        if known.is_none() {
            let sorts: Vec<_> = callee.params.iter().map(|&p| sort(callee.vars[p].ty)).collect();
            writeln!(self.text, "(declare-fun {name} ({}) {})", sorts.join(" "), sort(ty)).unwrap();
            self.lists.functions.push((func, n));
        }
        let r = if args.is_empty() {
            name
        } else {
            self.define(ty, format!("({name} {})", args.join(" ")))
        };
        self.typed(&r, ty);
        r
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
        // Without an obligation, nothing is known about calls that are not allowed.
        // That goes for numbers beyond the safe range too: the function was never
        // proved for them, and its promises may be impossible to keep there.
        let mut allowed = "true".to_string();
        for &p in callee.params.iter().filter(|p| callee.vars[**p].ty == Ty::Int) {
            allowed = self.and(&allowed, &safe(&env[p]));
        }
        for (n, r) in callee.requires.iter().enumerate() {
            let t = self.eval(r, &env, pc, Mode::Trusted);
            if mode == Mode::Trusted {
                allowed = self.and(&allowed, &t);
            } else {
                self.oblige(Fail::CallRequires(index, n), span, pc, &t);
            }
        }
        for (n, t) in callee.throws.iter().enumerate() {
            let t = self.eval(t, &env, pc, Mode::Trusted);
            let not = self.define(Ty::Bool, format!("(not {t})"));
            if mode == Mode::Trusted {
                allowed = self.and(&allowed, &not);
            } else {
                self.oblige(Fail::CallThrows(index, n), span, pc, &not);
            }
        }
        self.abstracted = true;
        // The same lists give the same result.
        let key = format!("call {index} {}", callee.params.iter().map(|&p| env[p].as_str()).collect::<Vec<_>>().join(" "));
        let results: Vec<_> = if let Some(known) = self.lists.known.get(&key) {
            known.split(' ').map(String::from).collect()
        } else if callee.lists.is_empty() && callee.made.is_empty() {
            let args: Vec<_> = callee.params.iter().map(|&p| env[p].clone()).collect();
            (0..callee.results.len()).map(|n| self.result(index, n, &args)).collect()
        } else {
            let new = self.results(callee);
            self.lists.known.insert(key, new.join(" "));
            new
        };
        let pc = self.and(pc, &allowed);
        for e in callee.ensures.iter().filter(|e| !e.draft) {
            store(&mut env, &e.result, &results);
            let t = self.eval(&e.pred, &env, &pc, Mode::Trusted);
            self.assume(&pc, &t);
        }
        results
    }

    /// Remembers how a number is made, for [`Self::word`]. What it is made of has to
    /// be older: `x + 1 - 1` is `x` again.
    fn consists(&mut self, r: &str, how: &'static str, a: &str, b: &str) {
        let age = |x: &str| x.strip_prefix('v').and_then(|n| n.parse::<usize>().ok());
        if age(r).is_some_and(|new| [a, b].iter().all(|x| age(x).is_none_or(|old| old < new))) {
            self.lists.built.entry(r.to_string()).or_insert_with(|| (how, a.to_string(), b.to_string()));
        }
    }

    /// The last 32 bits of a whole number of any size.
    fn word(&mut self, x: &str) -> String {
        self.word_from(x, 200)
    }

    /// So many steps back are followed; what is older is a number like any other.
    fn word_from(&mut self, x: &str, left: usize) -> String {
        if let Some(n) = number(x) {
            return format!("(_ bv{} 32)", n as u32);
        }
        if let Some(word) = self.lists.words.get(x) {
            return word.clone();
        }
        let term = self.lists.built.get(x).cloned().filter(|_| left > 0).map(|(how, a, b)| {
            let (a, mut b) = (self.word_from(&a, left - 1), self.word_from(&b, left - 1));
            if matches!(how, "bvshl" | "bvashr" | "bvlshr") {
                b = format!("(bvand {b} (_ bv31 32))");
            }
            format!("({how} {a} {b})")
        });
        let name = format!("w{}", self.next);
        self.next += 1;
        writeln!(self.text, "(declare-const {name} (_ BitVec 32))").unwrap();
        if let Some(term) = term {
            writeln!(self.text, "(assert (= {name} {term}))").unwrap();
        }
        self.lists.words.insert(x.to_string(), name.clone());
        name
    }

    /// Two numbers compare as their last 32 bits do, if they have no more than these.
    fn compare_words(&mut self, op: Cmp, a: &str, b: &str) {
        const HALF: i64 = 1 << 31;
        let (x, y) = (self.word(a), self.word(b));
        let fit = format!("(<= (- {HALF}) {a}) (< {a} {HALF}) (<= (- {HALF}) {b}) (< {b} {HALF})");
        let (same, how) = match op {
            Cmp::Eq | Cmp::Ne => {
                writeln!(self.text, "(assert (=> (= {a} {b}) (= {x} {y})))").unwrap();
                ("=", "=")
            }
            Cmp::Lt => ("<", "bvslt"),
            Cmp::Le => ("<=", "bvsle"),
            Cmp::Gt => (">", "bvsgt"),
            Cmp::Ge => (">=", "bvsge"),
        };
        writeln!(self.text, "(assert (=> (and {fit}) (= ({same} {a} {b}) ({how} {x} {y}))))").unwrap();
    }

    /// `a & b` and the like. A division that rounds down gives the bits of negative
    /// numbers as well, as JavaScript has them.
    fn bits(&mut self, op: Bits, a: (Option<i64>, String), b: (Option<i64>, String)) -> String {
        const HALF: i64 = 1 << 31;
        let low = |g: &mut Self, x: &str| {
            let whole = HALF * 2;
            g.define(Ty::Int, format!("(ite (and (<= (- {HALF}) {x}) (< {x} {HALF})) {x} (- (mod (+ {x} {HALF}) {whole}) {HALF}))"))
        };
        // The number that has only these bits of `x`, none of them the sign: one part
        // for all that are side by side.
        let masked = |x: &str, bits: i64| {
            let mut parts = vec!["0".to_string()];
            let mut at = 0;
            while bits >> at != 0 {
                let from = at + (bits >> at).trailing_zeros();
                let many = (bits >> from).trailing_ones();
                parts.push(format!("(* {} (mod (div {x} {}) {}))", 1i64 << from, 1i64 << from, 1i64 << many));
                at = from + many;
            }
            format!("(+ {})", parts.join(" "))
        };
        // The one that is written there comes second, if it does not matter.
        let (a, b) = if matches!(op, Bits::And | Bits::Or | Bits::Xor) && a.0.is_some() { (b, a) } else { (a, b) };
        let (x, y) = (a.1, b.1);
        if let Bits::Left | Bits::Right | Bits::Unsigned = op {
            let shifted = |g: &mut Self, far: i64| {
                let by = 1i64 << far;
                match op {
                    Bits::Left => {
                        let term = g.define(Ty::Int, format!("(* {x} {by})"));
                        low(g, &term)
                    }
                    Bits::Right => {
                        let x = low(g, &x);
                        g.define(Ty::Int, format!("(div {x} {by})"))
                    }
                    _ => g.define(Ty::Int, format!("(div (mod {x} {}) {by})", HALF * 2)),
                }
            };
            if let Some(far) = b.0 {
                let r = shifted(self, far & 31);
                if op == Bits::Left {
                    let zeros = self.lists.zeros.get(&x).copied().unwrap_or(0) + (far & 31) as u32;
                    self.lists.zeros.insert(r.clone(), zeros.min(31));
                }
                return r;
            }
            let key = format!("bits {op:?} {x} {y}");
            if let Some(name) = self.lists.known.get(&key) {
                return name.clone();
            }
            let r = self.fresh(Ty::Int);
            self.lists.known.insert(key, r.clone());
            for far in 0..32 {
                let is = shifted(self, far);
                writeln!(self.text, "(assert (=> (= {y} {far}) (= {r} {is})))").unwrap();
            }
            writeln!(self.text, "(assert (and (<= (- {HALF}) {r}) (< {r} {})))", HALF * 2).unwrap();
            self.abstracted = true;
            return r;
        }
        let left = low(self, &x);
        if let Some(c) = b.0 {
            let c = c as i32 as i64;
            let term = match op {
                Bits::And if c >= 0 => masked(&x, c),
                Bits::And => format!("(- {left} {})", masked(&x, !c)),
                Bits::Or if c >= 0 => format!("(- (+ {left} {c}) {})", masked(&x, c)),
                Bits::Or => format!("(+ {} {})", int(c), masked(&x, !c)),
                _ if c >= 0 => format!("(- (+ {left} {c}) (* 2 {}))", masked(&x, c)),
                _ => format!("(- (+ {} (* 2 {})) {left})", int(c), masked(&x, !c)),
            };
            let r = self.define(Ty::Int, term);
            self.lists.bits.push((r.clone(), op, x, y));
            return r;
        }
        self.abstracted = true;
        let right = low(self, &y);
        let (one, two) = if x <= y { (&x, &y) } else { (&y, &x) };
        let key = format!("bits {one} {two}");
        // The others follow from this one: `a + b` counts twice what both have.
        let both = match self.lists.known.get(&key) {
            Some(name) => name.clone(),
            None => {
                let both = self.fresh(Ty::Int);
                self.lists.known.insert(key, both.clone());
                writeln!(self.text, "(assert (and (<= (- {HALF}) {both}) (<= {both} (ite (< {left} 0) (ite (< {right} 0) (ite (< {left} {right}) {left} {right}) {right}) (ite (< {right} 0) {left} (ite (< {left} {right}) {left} {right})))) (=> (or (<= 0 {left}) (<= 0 {right})) (<= 0 {both}))))").unwrap();
                writeln!(self.text, "(assert (and (=> (= {left} {right}) (= {both} {left})) (=> (= {left} (- 1)) (= {both} {right})) (=> (= {right} (- 1)) (= {both} {left}))))").unwrap();
                // One ends where the other begins, as in `r << 8 | g`.
                for (high, low) in [(&x, &right), (&y, &left)] {
                    if let Some(zeros) = self.lists.zeros.get(high) {
                        writeln!(self.text, "(assert (=> (and (<= 0 {low}) (< {low} {})) (= {both} 0)))", 1i64 << zeros).unwrap();
                    }
                }
                // What is made of one of them and something else.
                for (made, how, p, q) in self.lists.bits.clone() {
                    for (whole, other, value) in [(&x, &y, &right), (&y, &x, &left)] {
                        if made != *whole {
                            continue;
                        }
                        let has = p == *other || q == *other;
                        let without = |name: &str| self.lists.bits.iter().any(|b| b.0 == name && b.1 == Bits::Xor && b.2 == *other && b.3 == "(- 1)");
                        match how {
                            Bits::Or if has => writeln!(self.text, "(assert (= {both} {value}))").unwrap(),
                            Bits::And if has => writeln!(self.text, "(assert (= {both} {made}))").unwrap(),
                            Bits::And if without(&p) || without(&q) => writeln!(self.text, "(assert (= {both} 0))").unwrap(),
                            _ => {}
                        }
                    }
                }
                both
            }
        };
        let r = match op {
            Bits::And => both,
            Bits::Or => self.define(Ty::Int, format!("(- (+ {left} {right}) {both})")),
            _ => self.define(Ty::Int, format!("(- (+ {left} {right}) (* 2 {both}))")),
        };
        writeln!(self.text, "(assert (and (<= (- {HALF}) {r}) (< {r} {HALF})))").unwrap();
        if let (Some(m), Some(n)) = (self.lists.zeros.get(&x), self.lists.zeros.get(&y)) {
            let zeros = *m.min(n);
            self.lists.zeros.insert(r.clone(), zeros);
        }
        self.lists.bits.push((r.clone(), op, x, y));
        r
    }

    /// SMT-LIB `div`/`mod` round so that the remainder is never negative;
    /// JavaScript does not. Reduce to non-negative dividends.
    /// `Math.round((a / b) * 100)`. Each step gives the nearest number that JavaScript
    /// has, so the result is the exact one, unless that is right at the place where the
    /// rounding changes: then it can be on either side. `(29 / 100) * 100` is
    /// 28.999999999999996.
    fn real(&mut self, op: Div, how: &Real, whole: &[String], span: Span, pc: &str, mode: Mode) -> String {
        let this = std::cell::RefCell::new(self);
        let mut zero = vec![];
        let one = |x: &str| x == "1";
        let [n, most, d] = how.exact(
            whole,
            &int,
            &mut |op, a: &String, b: &String| match op {
                Calc::Mul if one(a) => b.clone(),
                Calc::Mul if one(b) => a.clone(),
                Calc::Add => this.borrow_mut().define(Ty::Int, format!("(+ {a} {b})")),
                Calc::Sub => this.borrow_mut().define(Ty::Int, format!("(- {a} {b})")),
                _ => this.borrow_mut().define(Ty::Int, format!("(* {a} {b})")),
            },
            &mut |a| match number(a) {
                Some(n) => int(n.abs()),
                None => this.borrow_mut().define(Ty::Int, format!("(ite (< {a} 0) (- {a}) {a})")),
            },
            &mut |b| zero.push(b.clone()),
        );
        let this = this.into_inner();
        let exact = format!("(<= {most} {})", largest_exact(how.steps()));
        if mode != Mode::Trusted {
            for b in zero {
                this.oblige(Fail::DivByZero, span, pc, &format!("(not (= {b} 0))"));
            }
            this.oblige(Fail::Round, span, pc, &exact);
        }
        let key = format!("real {op:?} {how:?} {}", whole.join(" "));
        if let Some(r) = this.lists.known.get(&key) {
            return r.clone();
        }
        let near = this.division(op, &n, &d);
        let r = this.declare(Ty::Int);
        this.lists.known.insert(key, r.clone());
        this.abstracted = true;
        let (at, other) = match op {
            // A half more than a whole number.
            Div::Round => (format!("(= (mod (+ (* 2 {n}) {d}) (* 2 {d})) 0)"), format!("(- {near} 1)")),
            Div::Ceil => (format!("(= (mod {n} {d}) 0)"), format!("(+ {near} 1)")),
            Div::Floor => (format!("(= (mod {n} {d}) 0)"), format!("(- {near} 1)")),
            _ => (format!("(= (mod {n} {d}) 0)"), format!("(ite (= {near} 0) 0 (ite (< {near} 0) (+ {near} 1) (- {near} 1)))")),
        };
        // Outside of it, and for a division by 0, nothing is said.
        writeln!(this.text, "(assert (=> (and {exact} (not (= {d} 0))) (or (= {r} {near}) (and {at} (not (= {most} 0)) (= {r} {other})))))").unwrap();
        writeln!(this.text, "(assert (=> (and {exact} (not (= {d} 0))) (and (<= (- {near} 1) {r}) (<= {r} (+ {near} 1)))))").unwrap();
        if mode == Mode::Code {
            this.assume(pc, &safe(&r));
        }
        r
    }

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
                Stmt::Map(m) => self.map(m, &mut env, &pc),
                Stmt::Join(j) => self.lay_out(j, &mut env, &pc),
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
                Stmt::Throw(span) if self.beside.is_some() => {
                    self.ends(None, &pc, *span);
                    return None;
                }
                Stmt::Throw(span) => {
                    let any = self.define(Ty::Bool, format!("(or false {})", self.throws.join(" ")));
                    self.oblige(Fail::Throw, *span, &pc, if self.throws.is_empty() { "false" } else { &any });
                    return None;
                }
                Stmt::Return(all, span) => {
                    let r: Vec<_> = all.iter().map(|e| self.eval(e, &env, &pc, Mode::Code)).collect();
                    if self.beside.is_some() {
                        self.ends(Some(r), &pc, *span);
                        return None;
                    }
                    let func = self.func;
                    for (n, t) in self.throws.clone().iter().enumerate() {
                        let not = self.define(Ty::Bool, format!("(not {t})"));
                        self.oblige(Fail::NotThrown(n), *span, &pc, &not);
                    }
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
        // A list that was made in the code is not shown.
        if matches!(self.func.vars[v].ty, Ty::Column(_)) {
            return;
        }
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
        let counter = counter(w).filter(|&(v, whole)| env[v] == "0" && (whole || self.beside.as_ref().is_some_and(|b| !b.first))).map(|c| c.0);
        if let Some(v) = counter {
            self.note(|| Step::Loop(w.clone(), v, env.clone(), pc.clone()));
        }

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
        if let Some(v) = counter {
            self.look_back(&env[v].clone());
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
            for &p in func.params.iter().filter(|p| !func.vars[**p].name.contains([' ', '!'])) {
                if func.vars[p].ty.fits(ty) {
                    options.push((Trivial::Param(p), env[p].clone()));
                }
            }
            options
        };
        // Whether something is there is no question for a parameter.
        let there = |n: usize| func.absent_results.iter().any(|m| m.there == n);
        let fields: Vec<_> = func
            .results
            .iter()
            .enumerate()
            .map(|(n, r)| {
                let mut all = simple(r.1);
                all.retain(|o| !there(n) || matches!(o.0, Trivial::Bool(_)));
                all
            })
            .collect();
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
        Stmt::Map(m) => Some(m.span),
        Stmt::Join(j) => Some(j.span),
        Stmt::Return(_, s) => Some(*s),
        Stmt::If(_, _, _, s) => Some(*s),
        Stmt::Block(b) => first_span(b),
        Stmt::While(w) => Some(w.span),
        Stmt::Break(s) | Stmt::Continue(s) => Some(*s),
        Stmt::Throw(_) => None,
    }
}

/// The variable of a loop that counts one by one up to a limit that stays the same,
/// and whether nothing leaves the loop before it gets there.
fn counter(w: &While) -> Option<(VarId, bool)> {
    let Kind::Cmp(Cmp::Lt, a, limit) = &w.cond.kind else { return None };
    let Kind::Var(v) = a.kind else { return None };
    let [Stmt::Set(x, Expr { kind: Kind::Arith(Arith::Add, b, one), .. })] = w.update.as_slice() else { return None };
    let counts = *x == v && matches!(b.kind, Kind::Var(y) if y == v) && matches!(one.kind, Kind::Int(1));
    let changed = w.changed();
    let mut fixed = true;
    limit.walk(&mut |e| fixed &= !matches!(e.kind, Kind::Var(x) if changed.contains(&x)) && !matches!(e.kind, Kind::Call(..)));
    let mut inside = vec![];
    assigned(&w.body, &mut inside);
    fn leaves(all: &[Stmt], inner: bool) -> bool {
        all.iter().any(|s| match s {
            Stmt::Break(_) => !inner,
            Stmt::Return(..) | Stmt::Throw(_) => true,
            Stmt::If(_, a, b, _) => leaves(a, inner) || leaves(b.as_deref().unwrap_or_default(), inner),
            Stmt::Block(b) => leaves(b, inner),
            Stmt::While(w) => leaves(&w.body, true),
            _ => false,
        })
    }
    (counts && fixed && !inside.contains(&v)).then(|| (v, !leaves(&w.body, false)))
}

/// Whether a place is in a list of this length.
fn below(place: &str, length: &str) -> String {
    format!("(and (<= 0 {place}) (< {place} {length}))")
}

/// Whether it asks for an item whose value no other one of the same list is above,
/// or below: there is one, unless the list is empty.
fn is_extreme(list: &str, upto: &str, place: VarId, holds: &Expr, env: &Env) -> bool {
    let Kind::Every(l, u, other, e) = &holds.kind else { return false };
    let (Kind::Cmp(Cmp::Le | Cmp::Ge, a, b), Kind::Var(u)) = (&e.kind, &u.kind) else { return false };
    let mentions = |e: &Expr, v: VarId| {
        let mut found = false;
        e.walk(&mut |e| found |= matches!(e.kind, Kind::Var(x) | Kind::At(_, x) if x == v));
        found
    };
    env[*l] == list
        && env[*u] == upto
        && a.ty == Ty::Int
        && !mentions(a, place)
        && !mentions(b, *other)
        && asked(a, env, &[*other]) == asked(b, env, &[place])
}

/// Text that is the same for the same question about the items of a list.
/// The places are those that the questions around it go through. They have no
/// value, so they are told apart by which question they belong to.
fn asked(e: &Expr, env: &Env, places: &[VarId]) -> String {
    // Whether it is there is asked elsewhere.
    if let Kind::Needs(_, value) | Kind::Place(value, _) = &e.kind {
        return asked(value, env, places);
    }
    let of = |v: &VarId| match places.iter().position(|p| p == v) {
        Some(n) => format!("#{n}"),
        None => env[*v].clone(),
    };
    if let Kind::Glue(g) = &e.kind {
        return format!("(glue {} {} {})", env[g.list], env[g.column], g.between.0);
    }
    if let Kind::Every(list, upto, place, holds) = &e.kind {
        let inner = [places, &[*place]].concat();
        return format!("(every {} {} {})", env[*list], asked(upto, env, places), asked(holds, env, &inner));
    }
    let what = match &e.kind {
        Kind::Var(v) => of(v),
        Kind::At(c, p) => format!("{} at {}", env[*c], of(p)),
        Kind::Item(_, c, _) => format!("{}[]", env[*c]),
        Kind::Upto(..) => "upto".into(),
        Kind::Needs(..) | Kind::Place(..) => unreachable!("seen before"),
        Kind::Int(n) => n.to_string(),
        Kind::Bool(b) => b.to_string(),
        Kind::Text(i, _) => format!("text {i}"),
        Kind::Arith(op, ..) => format!("{op:?}"),
        Kind::Bits(op, ..) => format!("bits {op:?}"),
        Kind::Div(op, ..) => format!("{op:?}"),
        Kind::Real(op, how, _) => format!("real {op:?} {how:?}"),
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
        Kind::Length(_) => "length".into(),
        Kind::Concat(..) => "concat".into(),
        Kind::Within(at, ..) => at.method().into(),
        Kind::Changed(how, _) => how.method().into(),
        Kind::Letter(o, ..) => format!("letter {o:?}"),
        Kind::Slice(..) => "slice".into(),
        Kind::IndexOf(..) => "index".into(),
        Kind::Repeat(..) => "repeat".into(),
        Kind::Swap(every, _, (old, _), (new, _)) => format!("swap {every} {old} {new}"),
        Kind::Pad(at, _, _, (fill, _)) => format!("pad {at:?} {fill}"),
        Kind::Digits(_) => "digits".into(),
        Kind::IsInt(_) => "isint".into(),
        Kind::Call(i, _, n) => format!("call {i} {n}"),
        Kind::Every(..) | Kind::Count(..) | Kind::First(..) | Kind::Sum(_) | Kind::Glue(_) => unreachable!("refused for items"),
    };
    let inside: Vec<_> = e.children().into_iter().map(|c| asked(c, env, places)).collect();
    format!("({what} {})", inside.join(" "))
}

fn int(n: i64) -> String {
    if n < 0 { format!("(- {})", n.unsigned_abs()) } else { n.to_string() }
}

fn big(n: i128) -> String {
    if n < 0 { format!("(- {})", n.unsigned_abs()) } else { n.to_string() }
}

fn safe(t: &str) -> String {
    format!("(and (<= (- {MAX_SAFE}) {t}) (<= {t} {MAX_SAFE}))")
}

/// The number that is written there, as [`int`] writes them.
fn number(x: &str) -> Option<i64> {
    match x.strip_prefix("(- ") {
        Some(n) => n.strip_suffix(')')?.parse().ok().map(|n: i64| -n),
        None => x.parse().ok(),
    }
}
