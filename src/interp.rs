//! Concrete execution with JavaScript semantics. Used to replay solver
//! counterexamples and to compare repair candidates; it never proves anything.

use crate::ast::*;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

/// Integers are `i128`; booleans are 0 and 1; texts are places in
/// [`Program::texts`], or a number beyond them for a text that is not in there;
/// columns are numbers that [`column`] gives.
pub type Value = i128;

thread_local! {
    /// Columns that were used in this thread. Equal ones have the same number.
    static COLUMNS: RefCell<Vec<Rc<[Value]>>> = const { RefCell::new(vec![]) };
}

/// The number that stands for a column.
pub fn column(items: &[Value]) -> Value {
    COLUMNS.with_borrow_mut(|all| {
        let i = all.iter().position(|c| **c == *items).unwrap_or_else(|| {
            all.push(items.into());
            all.len() - 1
        });
        i as Value
    })
}

/// What is at a place of a column. The last item is there again after the end.
pub fn item(column: Value, place: usize) -> Value {
    COLUMNS.with_borrow(|all| {
        let c = usize::try_from(column).ok().and_then(|i| all.get(i));
        c.and_then(|c| c.get(place).or(c.last()).copied()).unwrap_or(0)
    })
}

thread_local! {
    /// Texts that were put together in this thread, and their places.
    static MADE: RefCell<(Vec<Rc<str>>, HashMap<Rc<str>, usize>)> = RefCell::default();
}

const LONGEST_IN_NODE: i64 = (1 << 29) - 24;
/// Longer texts are not put together here.
const LONGEST: usize = 10_000;

/// What a text says, if that is known.
pub fn content(prog: &Program, text: Value) -> Option<Rc<str>> {
    if let Some(known) = usize::try_from(text).ok().and_then(|i| prog.texts.get(i)) {
        return Some(known.clone());
    }
    let which = (text - MAX_TEXTS as Value).div_euclid(MAX_TEXT as Value) - MADE_TEXTS as Value;
    match usize::try_from(which) {
        Ok(i) => MADE.with_borrow(|made| made.0.get(i).cloned()),
        Err(_) => prog.other_text(text).map(Rc::from),
    }
}

/// The number that stands for this text. There is only one.
fn number_of(prog: &Program, text: &str) -> Value {
    if let Some(i) = prog.texts.iter().position(|t| **t == *text) {
        return i as Value;
    }
    prog.number_of_other(text).unwrap_or_else(|| {
        let i = MADE.with_borrow_mut(|(all, places)| {
            *places.entry(text.into()).or_insert_with_key(|text| {
                all.push(text.clone());
                all.len() - 1
            })
        });
        MAX_TEXTS as Value + length_of(text) as Value - 1 + (MADE_TEXTS as Value + i as Value) * MAX_TEXT as Value
    })
}

/// Items that are looked at in one run, by [`QUICK`] ones and others.
const ITEMS: [i64; 2] = [20_000, 1_000_000];

#[derive(Clone, Debug, PartialEq)]
pub enum Stop {
    Fail(Fail, Span),
    /// The arguments do not satisfy the function's own `requires`.
    Precondition,
    /// It threw, as its `throws` says.
    Thrown,
    /// A contract computed something beyond `i128`; no conclusion possible.
    TooBig,
    /// The loops ran longer than allowed; no conclusion possible.
    TooLong,
}

type Res<T> = Result<T, Stop>;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Program code: machine limits apply.
    Code,
    /// Contract: mathematical integers.
    Spec,
}

/// Loop iterations allowed when trying many inputs.
pub const QUICK: u32 = 300;
/// Loop iterations allowed for one input that matters.
pub const PATIENT: u32 = 1_000_000;

struct Machine<'p> {
    prog: &'p Program,
    /// Loop iterations left, shared with every function called.
    fuel: Cell<u32>,
    /// The same for items of lists that conditions and sums look at.
    items: Cell<i64>,
}

impl<'p> Machine<'p> {
    fn new(prog: &'p Program, iterations: u32) -> Self {
        Machine { prog, fuel: Cell::new(iterations), items: Cell::new(ITEMS[(iterations > QUICK) as usize]) }
    }

    fn look(&self, items: Value) -> Res<()> {
        let left = self.items.get() as Value - items.max(0);
        self.items.set(left.max(0) as i64);
        if left < 0 { Err(Stop::TooLong) } else { Ok(()) }
    }
}

/// Runs `func` and checks its contract on the way in and out. Gives a value for
/// each of [`Func::results`].
pub fn run(prog: &Program, func: usize, args: &[Value], iterations: u32) -> Res<Vec<Value>> {
    enter(&Machine::new(prog, iterations), func, args)
}

fn enter(m: &Machine, func: usize, args: &[Value]) -> Res<Vec<Value>> {
    let f = &m.prog.funcs[func];
    let mut env = vec![0; f.vars.len()];
    for (&p, &a) in f.params.iter().zip(args) {
        env[p] = a;
    }
    if repeats(f, &env) {
        return Err(Stop::Precondition);
    }
    for r in &f.requires {
        if eval(m, r, &env, Mode::Spec)? == 0 {
            return Err(Stop::Precondition);
        }
    }
    let end = Span::new(f.body_end, f.body_end + 1);
    let mut throws = None;
    for (n, t) in f.throws.iter().enumerate() {
        if throws.is_none() && eval(m, t, &env, Mode::Spec)? != 0 {
            throws = Some(n);
        }
    }
    let (v, at) = match (exec(m, &f.body, &mut env)?, throws) {
        (Flow::Return(v, at), None) => (v, at),
        (Flow::Return(_, at), Some(n)) => return Err(Stop::Fail(Fail::NotThrown(n), at)),
        (Flow::Throw(_), Some(_)) => return Err(Stop::Thrown),
        (Flow::Throw(at), None) => return Err(Stop::Fail(Fail::Throw, at)),
        _ => return Err(Stop::Fail(Fail::MissingReturn, end)),
    };
    for (i, e) in f.ensures.iter().enumerate() {
        for (&var, &v) in e.result.iter().zip(&v) {
            env[var] = v;
        }
        if eval(m, &e.pred, &env, Mode::Spec)? == 0 {
            return Err(Stop::Fail(Fail::Ensures(i), at));
        }
    }
    Ok(v)
}

/// Whether a key is in a `Map` or `Set` twice, which none can have.
fn repeats(f: &Func, env: &[Value]) -> bool {
    f.lists.iter().filter(|l| l.keyed.is_some()).any(|l| {
        // Only the first ones are known of longer ones.
        let keys: Vec<_> = (0..env[l.length].clamp(0, 64) as usize).map(|i| item(env[l.columns[0]], i)).collect();
        keys.iter().enumerate().any(|(i, k)| keys[..i].contains(k))
    })
}

/// The same for the arguments of a function.
pub fn impossible(f: &Func, args: &[Value]) -> bool {
    let mut env = vec![0; f.vars.len()];
    f.params.iter().zip(args).for_each(|(&p, &a)| env[p] = a);
    repeats(f, &env)
}

/// How a list of statements ends.
enum Flow {
    /// It goes on with what follows.
    Next,
    Return(Vec<Value>, Span),
    Throw(Span),
    Break,
    Continue,
}

fn exec(m: &Machine, stmts: &[Stmt], env: &mut Vec<Value>) -> Res<Flow> {
    for s in stmts {
        let flow = match s {
            Stmt::Set(v, e) => {
                env[*v] = eval(m, e, env, Mode::Code)?;
                Flow::Next
            }
            Stmt::If(c, t, e, _) => {
                let taken = eval(m, c, env, Mode::Code)? != 0;
                exec(m, if taken { t } else { e.as_deref().unwrap_or_default() }, env)?
            }
            Stmt::Block(b) => exec(m, b, env)?,
            Stmt::Call(all, e) => {
                for (&v, x) in all.iter().zip(call(m, e, env, Mode::Code)?) {
                    env[v] = x;
                }
                Flow::Next
            }
            Stmt::Map(map) => {
                let length = env[map.list];
                m.look(length)?;
                let mut columns = vec![vec![]; map.values.len()];
                let mut inside = env.clone();
                let mut taken = 0;
                let mut keys = vec![];
                for i in 0..length {
                    inside[map.place] = i;
                    if let Some(only) = &map.only
                        && eval(m, only, &inside, Mode::Code)? == 0
                    {
                        continue;
                    }
                    taken += 1;
                    for (c, e) in columns.iter_mut().zip(&map.values) {
                        c.push(eval(m, e, &inside, Mode::Code)?);
                    }
                    // A single item is not compared with anything.
                    if let Some(Order::By(key, down)) = map.by.as_ref().filter(|_| length > 1) {
                        let key = eval(m, key, &inside, Mode::Code)?;
                        keys.push(if *down { -key } else { key });
                    }
                }
                if let Some(by) = &map.by {
                    let mut order: Vec<usize> = (0..taken as usize).collect();
                    match by {
                        // Items with the same number keep their order, as in JavaScript.
                        Order::By(..) if length > 1 => order.sort_by_key(|&i| keys[i]),
                        Order::By(..) => {}
                        Order::Reversed => order.reverse(),
                    }
                    columns.iter_mut().for_each(|c| *c = order.iter().map(|&i| c[i]).collect());
                }
                env[map.new[0]] = taken;
                for (&v, c) in map.new[1..].iter().zip(&columns) {
                    env[v] = column(c);
                }
                Flow::Next
            }
            Stmt::Join(j) => {
                let mut columns = vec![vec![]; j.new.len() - 1];
                for p in &j.pieces {
                    match p {
                        Piece::One(Some(only), _) if eval(m, only, env, Mode::Code)? == 0 => {}
                        Piece::One(_, all) => {
                            for (c, e) in columns.iter_mut().zip(all) {
                                c.push(eval(m, e, env, Mode::Code)?);
                            }
                        }
                        Piece::Split(text, (_, between)) => {
                            let text = content(m.prog, eval(m, text, env, Mode::Code)?).ok_or(Stop::TooBig)?;
                            m.look(text.len() as Value)?;
                            columns[0].extend(text.split(&**between).map(|t| number_of(m.prog, t)));
                        }
                        Piece::Part { columns: of, from, upto, .. } => {
                            let (from, upto) = (eval(m, from, env, Mode::Code)?, eval(m, upto, env, Mode::Code)?);
                            m.look(upto - from)?;
                            for (c, e) in columns.iter_mut().zip(of) {
                                let of = eval(m, e, env, Mode::Code)?;
                                c.extend((from..upto).map(|i| item(of, i as usize)));
                            }
                        }
                    }
                }
                env[j.new[0]] = columns[0].len() as Value;
                for (&v, c) in j.new[1..].iter().zip(&columns) {
                    env[v] = column(c);
                }
                Flow::Next
            }
            Stmt::Return(all, span) => {
                let values = all.iter().map(|e| eval(m, e, env, Mode::Code)).collect::<Res<_>>()?;
                Flow::Return(values, *span)
            }
            Stmt::Throw(span) => Flow::Throw(*span),
            Stmt::Assert(e) => {
                if eval(m, e, env, Mode::Spec)? == 0 {
                    return Err(Stop::Fail(Fail::Assert, e.span));
                }
                Flow::Next
            }
            Stmt::Break(_) => Flow::Break,
            Stmt::Continue(_) => Flow::Continue,
            Stmt::While(w) => run_loop(m, w, env)?,
        };
        if !matches!(flow, Flow::Next) {
            return Ok(flow);
        }
    }
    Ok(Flow::Next)
}

/// Checks the annotations in the same places and order as the proof does.
fn run_loop(m: &Machine, w: &While, env: &mut Vec<Value>) -> Res<Flow> {
    let invariants = |env: &[Value], fail| {
        for i in &w.invariants {
            if eval(m, i, env, Mode::Spec)? == 0 {
                return Err(Stop::Fail(fail, i.span));
            }
        }
        Ok(())
    };
    invariants(env, Fail::InvariantInit)?;
    while eval(m, &w.cond, env, Mode::Code)? != 0 {
        let before = eval(m, &w.decreases, env, Mode::Spec)?;
        if before < 0 {
            return Err(Stop::Fail(Fail::DecreasesNegative, w.decreases.span));
        }
        m.fuel.set(m.fuel.get().checked_sub(1).ok_or(Stop::TooLong)?);
        match exec(m, &w.body, env)? {
            Flow::Next | Flow::Continue => {}
            Flow::Break => break,
            end @ (Flow::Return(..) | Flow::Throw(_)) => return Ok(end),
        }
        exec(m, &w.update, env)?;
        invariants(env, Fail::InvariantStep)?;
        if eval(m, &w.decreases, env, Mode::Spec)? >= before {
            return Err(Stop::Fail(Fail::DecreasesStep, w.decreases.span));
        }
    }
    Ok(Flow::Next)
}

fn eval(m: &Machine, e: &Expr, env: &[Value], mode: Mode) -> Res<Value> {
    let ev = |e: &Expr| eval(m, e, env, mode);
    Ok(match &e.kind {
        Kind::Int(n) => *n as Value,
        Kind::Bool(b) => *b as Value,
        Kind::Text(i, _) => *i as Value,
        Kind::Var(v) => env[*v],
        Kind::Neg(a) => ev(a)?.checked_neg().ok_or(Stop::TooBig)?,
        Kind::Not(a) => (ev(a)? == 0) as Value,
        Kind::Bits(op, a, b) => op.of(ev(a)?, ev(b)?) as Value,
        Kind::Arith(op, a, b) => {
            let (a, b) = (ev(a)?, ev(b)?);
            let r = match op {
                Arith::Add => a.checked_add(b),
                Arith::Sub => a.checked_sub(b),
                Arith::Mul => a.checked_mul(b),
            }
            .ok_or(Stop::TooBig)?;
            if mode == Mode::Code && r.abs() > MAX_SAFE as Value {
                return Err(Stop::Fail(Fail::Overflow, e.span));
            }
            r
        }
        Kind::Real(op, how, v) => {
            let whole = v.iter().map(&ev).collect::<Result<Vec<_>, _>>()?;
            let mut zero = false;
            // What is too large for `i128` is too large for the result as well, or only
            // divided by.
            let mut step = |op: Calc, a: &Value, b: &Value| match op {
                Calc::Add => a.saturating_add(*b),
                Calc::Sub => a.saturating_sub(*b),
                _ => a.saturating_mul(*b),
            };
            let [_, most, _] = how.exact(&whole, &|n| n as Value, &mut step, &mut |n| n.saturating_abs(), &mut |n| zero |= *n == 0);
            if zero {
                return Err(Stop::Fail(Fail::DivByZero, e.span));
            }
            if most > largest_exact(how.steps()) as Value {
                return Err(Stop::Fail(Fail::Round, e.span));
            }
            let floats: Vec<f64> = whole.iter().map(|n| *n as f64).collect();
            let x = how.value(&floats);
            (match op {
                Div::Floor => x.floor(),
                Div::Ceil => x.ceil(),
                Div::Round => x.floor() + if x - x.floor() >= 0.5 { 1.0 } else { 0.0 },
                _ => x.trunc(),
            }) as Value
        }
        Kind::Div(op, a, b) => {
            let (a, b) = (ev(a)?, ev(b)?);
            if b == 0 {
                return Err(Stop::Fail(Fail::DivByZero, e.span));
            }
            let (a, b) = match op {
                Div::Round => {
                    let twice = a.checked_mul(2).ok_or(Stop::TooBig)?;
                    if twice.abs() > MAX_SAFE as Value {
                        return Err(Stop::Fail(Fail::Round, e.span));
                    }
                    let up = twice.checked_add(b).ok_or(Stop::TooBig)?;
                    (up, b.checked_mul(2).ok_or(Stop::TooBig)?)
                }
                _ => (a, b),
            };
            let (q, r) = (
                a.checked_div(b).ok_or(Stop::TooBig)?,
                a.checked_rem(b).ok_or(Stop::TooBig)?,
            );
            let negative = (a < 0) != (b < 0);
            match op {
                Div::Trunc => q,
                Div::Rem => r,
                Div::Floor | Div::Round => q - (r != 0 && negative) as Value,
                Div::Ceil => q + (r != 0 && !negative) as Value,
            }
        }
        Kind::Cmp(op, a, b) => {
            let (a, b) = (ev(a)?, ev(b)?);
            op.holds(a, b) as Value
        }
        Kind::And(a, b) => {
            if ev(a)? == 0 {
                0
            } else {
                ev(b)?
            }
        }
        Kind::Or(a, b) => {
            if ev(a)? != 0 {
                1
            } else {
                ev(b)?
            }
        }
        Kind::Ite(c, a, b) => {
            if ev(c)? != 0 {
                ev(a)?
            } else {
                ev(b)?
            }
        }
        Kind::Pick(key, rows, last) => {
            let key = ev(key)?;
            for (k, v) in rows {
                if ev(k)? == key {
                    return ev(v);
                }
            }
            ev(last)?
        }
        Kind::Item(list, column, place) => {
            let i = ev(place)?;
            if i < 0 || i >= env[*list] {
                return Err(Stop::Fail(Fail::Place, e.span));
            }
            item(env[*column], i as usize)
        }
        Kind::Needs(there, value) => {
            if ev(there)? == 0 {
                return Err(Stop::Fail(Fail::Missing, e.span));
            }
            ev(value)?
        }
        Kind::Place(place, all) => match ev(place)? {
            i if i64::try_from(i).is_ok_and(|i| all.has(i)) => i,
            _ => return Err(Stop::Fail(Fail::Missing, e.span)),
        },
        Kind::Upto(list, place) => {
            let i = ev(place)?;
            if i < 0 || i > env[*list] {
                return Err(Stop::Fail(Fail::Upto, e.span));
            }
            i
        }
        Kind::At(column, place) => item(env[*column], env[*place] as usize),
        Kind::Sum(s) => {
            let upto = ev(&s.upto)?;
            m.look(upto)?;
            let mut env = env.to_vec();
            let mut sum = match &s.step {
                Some(step) => ev(&step.start)?,
                None => 0,
            };
            for i in 0..upto {
                env[s.place] = i;
                sum = match &s.step {
                    Some(step) => {
                        env[step.sum] = sum;
                        eval(m, &step.value, &env, mode)?
                    }
                    None => sum.checked_add(eval(m, &s.term, &env, mode)?).ok_or(Stop::TooBig)?,
                };
            }
            sum
        }
        Kind::First(_, length, place, holds) => {
            let length = ev(length)?;
            m.look(length)?;
            let mut env = env.to_vec();
            for i in 0..length {
                env[*place] = i;
                if eval(m, holds, &env, mode)? != 0 {
                    return Ok(i);
                }
            }
            -1
        }
        Kind::Every(_, length, place, holds) | Kind::Count(_, length, place, holds) => {
            let length = ev(length)?;
            m.look(length)?;
            let every = matches!(e.kind, Kind::Every(..));
            let (mut env, mut count) = (env.to_vec(), 0);
            for i in 0..length {
                env[*place] = i;
                if eval(m, holds, &env, mode)? != 0 {
                    count += 1;
                } else if every {
                    return Ok(0);
                }
            }
            if every { 1 } else { count }
        }
        Kind::Min(v) | Kind::Max(v) => {
            let vals = v.iter().map(ev).collect::<Res<Vec<_>>>()?;
            let it = vals.into_iter();
            if matches!(e.kind, Kind::Min(_)) { it.min() } else { it.max() }
                .expect("front end rejects empty Math.min/max")
        }
        Kind::Digits(a) => match ev(a)? {
            // Others would be written with an exponent.
            n if n.abs() > MAX_SAFE as Value => return Err(Stop::TooBig),
            n => number_of(m.prog, &n.to_string()),
        },
        Kind::Concat(a, b) => {
            let (a, b) = (content(m.prog, ev(a)?), content(m.prog, ev(b)?));
            match (a, b) {
                (Some(a), Some(b)) if a.len() + b.len() <= LONGEST => number_of(m.prog, &format!("{a}{b}")),
                _ => return Err(Stop::TooBig),
            }
        }
        Kind::Changed(how, a) => match content(m.prog, ev(a)?).and_then(|t| how.of(&t)) {
            Some(t) => number_of(m.prog, &t),
            None => return Err(Stop::TooBig),
        },
        Kind::Pad(at, a, n, (_, fill)) => {
            let (a, n) = (content(m.prog, ev(a)?), ev(n)?);
            match a {
                Some(a) if n <= LONGEST as Value => number_of(m.prog, &crate::ast::padded(*at, &a, n.max(0) as usize, fill)),
                _ => return Err(Stop::TooBig),
            }
        }
        Kind::Slice(a, from, to) => {
            let (a, from) = (content(m.prog, ev(a)?), ev(from)?);
            let to = to.as_ref().map(|e| ev(e)).transpose()?;
            match a.and_then(|a| crate::ast::sliced(&a, from, to)) {
                Some(t) => number_of(m.prog, &t),
                None => return Err(Stop::TooBig),
            }
        }
        Kind::Letter(outside, a, place) => {
            let (a, place) = (ev(a)?, ev(place)?);
            if !(0..m.prog.text_length(a) as Value).contains(&place) {
                return match outside {
                    Outside::Fails => Err(Stop::Fail(Fail::Missing, e.span)),
                    Outside::Empty => Ok(number_of(m.prog, "")),
                };
            }
            match content(m.prog, a).and_then(|t| crate::ast::letter(&t, place)) {
                Some(t) => number_of(m.prog, &t),
                None => return Err(Stop::TooBig),
            }
        }
        Kind::Within(at, a, b) => {
            let (a, b) = (content(m.prog, ev(a)?), content(m.prog, ev(b)?));
            match (a, b) {
                (Some(a), Some(b)) => at.holds(&a, &b) as Value,
                _ => return Err(Stop::TooBig),
            }
        }
        Kind::Glue(g) => {
            m.look(env[g.list])?;
            let mut out = String::new();
            for i in 0..env[g.list] as usize {
                if i > 0 {
                    out += &g.between.1;
                }
                out += &content(m.prog, item(env[g.column], i)).ok_or(Stop::TooBig)?;
                if out.len() > LONGEST {
                    return Err(Stop::TooBig);
                }
            }
            number_of(m.prog, &out)
        }
        Kind::Repeat(a, n) => {
            let (a, n) = (content(m.prog, ev(a)?), ev(n)?);
            if n < 0 {
                return Err(Stop::Fail(Fail::Repeat, e.span));
            }
            match a {
                Some(a) if a.is_empty() || n == 0 => number_of(m.prog, ""),
                Some(a) if n <= LONGEST as Value && a.len() * n as usize <= LONGEST => number_of(m.prog, &a.repeat(n as usize)),
                _ => return Err(Stop::TooBig),
            }
        }
        Kind::Swap(all, a, (_, old), (_, new)) => match content(m.prog, ev(a)?) {
            Some(a) if a.len() <= LONGEST => number_of(m.prog, &crate::ast::swapped(*all, &a, old, new)),
            _ => return Err(Stop::TooBig),
        },
        Kind::IndexOf(a, b) => match (content(m.prog, ev(a)?), content(m.prog, ev(b)?)) {
            (Some(a), Some(b)) => crate::ast::index_of(&a, &b) as Value,
            _ => return Err(Stop::TooBig),
        },
        Kind::Length(a) => match m.prog.text_length(ev(a)?) {
            // Node cannot make that one.
            n if n > LONGEST_IN_NODE => return Err(Stop::TooBig),
            n => n as Value,
        },
        Kind::Abs(a) => ev(a)?.checked_abs().ok_or(Stop::TooBig)?,
        Kind::IsInt(v) => {
            let vals = v.iter().map(ev).collect::<Res<Vec<_>>>()?;
            let max = MAX_SAFE as Value;
            vals.iter().all(|v| (-max..=max).contains(v)) as Value
        }
        Kind::Call(_, _, n) => call(m, e, env, mode)?[*n],
    })
}

fn call(m: &Machine, e: &Expr, env: &[Value], mode: Mode) -> Res<Vec<Value>> {
    let Kind::Call(i, args, _) = &e.kind else { unreachable!("only for calls") };
    let args = args.iter().map(|a| eval(m, a, env, mode)).collect::<Res<Vec<_>>>()?;
    match first_broken_requires(m, *i, &args)? {
        Some(fail) => Err(Stop::Fail(fail, e.span)),
        None => enter(m, *i, &args),
    }
}

/// Why a function must not be called with these.
fn first_broken_requires(m: &Machine, func: usize, args: &[Value]) -> Res<Option<Fail>> {
    let f = &m.prog.funcs[func];
    let mut env = vec![0; f.vars.len()];
    for (&p, &a) in f.params.iter().zip(args) {
        env[p] = a;
    }
    for (n, r) in f.requires.iter().enumerate() {
        if eval(m, r, &env, Mode::Spec)? == 0 {
            return Ok(Some(Fail::CallRequires(func, n)));
        }
    }
    for (n, t) in f.throws.iter().enumerate() {
        if eval(m, t, &env, Mode::Spec)? != 0 {
            return Ok(Some(Fail::CallThrows(func, n)));
        }
    }
    Ok(None)
}

/// Texts with these parts somewhere in them, or only a piece of one.
fn around(parts: &[Rc<str>]) -> Vec<String> {
    let mut out = vec![];
    for p in parts.iter().take(6) {
        let c = ["a", "b", "c"].into_iter().find(|c| !p.contains(c)).unwrap_or("-");
        out.extend([format!("{p}{c}"), format!("{c}{p}"), format!("{c}{p}{c}")]);
        let half = p.char_indices().nth(p.chars().count() / 2).map_or(0, |(i, _)| i);
        if half > 0 {
            out.extend([p[..half].to_string(), p[half..].to_string()]);
        }
        out.extend(parts.iter().take(6).map(|q| format!("{p}{q}")));
    }
    out
}

/// Values of a type that are worth trying.
fn values(prog: &Program, ty: Ty, pool: &[Value]) -> Vec<Value> {
    match ty {
        Ty::Bool => vec![0, 1],
        Ty::Int => pool.to_vec(),
        ANY_TEXT => {
            let mut all: Vec<Value> = (0..prog.texts.len()).chain([MAX_TEXTS, MAX_TEXTS + 1, MAX_TEXTS + 11]).map(|i| i as Value).collect();
            let spaces = if prog.changes_texts() { &[" ", " a", "a ", "Ab", " aB c "][..] } else { &[] };
            // Texts that are a little shorter and longer than where they are cut.
            let cut = prog.cut_lengths();
            if !cut.is_empty() {
                all.push(number_of(prog, "a😀b"));
            }
            for n in cut.into_iter().map(|n| (MAX_TEXTS as i64 + n - 1) as Value) {
                if !all.contains(&n) {
                    all.push(n);
                }
            }
            for t in around(&prog.parts_asked_for()).into_iter().chain(spaces.iter().map(|t| t.to_string())) {
                let t = number_of(prog, &t);
                if !all.contains(&t) {
                    all.push(t);
                }
            }
            all
        }
        Ty::Text(_) => ty.members().into_iter().map(|i| i as Value).collect(),
        Ty::Column(_) => unreachable!("lists have no lists in them"),
    }
}

/// Columns with the same value everywhere, and mixed ones.
fn columns(values: &[Value]) -> Vec<Value> {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut any = |most: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        values[(seed >> 11) as usize % values.len().min(most).max(1)]
    };
    let mut out: Vec<Value> = values.iter().take(8).map(|v| column(&[*v])).collect();
    for n in 0..16 {
        let most = if n < 8 { 5 } else { usize::MAX };
        out.push(column(&(0..12).map(|_| any(most)).collect::<Vec<_>>()));
    }
    out
}

/// Calls `f` with arguments where fractions go wrong for a few numbers in between, such
/// as 29 of 100, until it says that this is one.
pub fn nearby(prog: &Program, func: usize, from: &[Vec<Value>], f: &mut dyn FnMut(&[Value]) -> bool) -> Option<Vec<Value>> {
    let of = &prog.funcs[func];
    let ok = |a: &&Vec<Value>| run(prog, func, a, QUICK) != Err(Stop::Precondition);
    for from in from.iter().filter(ok).take(12) {
        for (i, p) in of.params.iter().enumerate() {
            if of.vars[*p].ty != Ty::Int || of.lists.iter().any(|l| l.length == *p) {
                continue;
            }
            let mut args = from.clone();
            for n in (0..1500).flat_map(|n| [n, -n]) {
                args[i] = n;
                if f(&args) {
                    return Some(args);
                }
            }
        }
    }
    None
}

/// Deterministic inputs that satisfy `requires`: boundary values, the constants
/// the function mentions and their neighbours, then pseudo-random mixes.
pub fn samples(prog: &Program, func: usize, limit: usize) -> Vec<Vec<Value>> {
    let f = &prog.funcs[func];
    let max = MAX_SAFE as Value;
    let mut pool: Vec<Value> = vec![0, 1, -1, 2, -2, 3, 7, -7, 10, 100, 1000, max, -max];
    let mut add = |e: &Expr| {
        if let Kind::Int(n) = e.kind {
            for d in [0, -1, 1] {
                let v = n as Value + d;
                if v.abs() <= max && !pool.contains(&v) {
                    pool.push(v);
                }
            }
        }
    };
    for r in &f.requires {
        r.walk(&mut add);
    }
    for e in &f.ensures {
        e.pred.walk(&mut add);
    }
    walk_stmts(&f.body, &mut add);

    let lengths: Vec<Value> = (0..4).chain(pool.iter().copied().filter(|n| (4..=12).contains(n))).collect();
    let choices: Vec<Vec<Value>> = f
        .params
        .iter()
        .zip(prog.relevant_params(func))
        .map(|(&p, relevant)| match f.vars[p].ty {
            Ty::Column(of) if f.lists.iter().any(|l| l.keyed.is_some() && l.columns[0] == p) => {
                let mut all = values(prog, of.ty(), &pool);
                if of.ty() == ANY_TEXT {
                    // Others, of different lengths.
                    all.extend((1..=12).map(|n| MAX_TEXTS as Value + n).filter(|n| !all.contains(n)).collect::<Vec<_>>());
                }
                (0..all.len().min(24)).map(|n| {
                    let mut keys = all.clone();
                    keys.rotate_left(n);
                    // Not always in the same order, and only some of them.
                    keys.sort_by_key(|k| (k.unsigned_abs() as usize * (n % 5) + n) % 7);
                    keys.truncate(12);
                    column(&keys)
                }).collect()
            }
            // The result is the same whatever is in there.
            _ if !relevant => vec![0],
            _ if f.lists.iter().any(|l| l.length == p) => lengths.clone(),
            Ty::Column(item) => columns(&values(prog, item.ty(), &pool)),
            ty => values(prog, ty, &pool),
        })
        .collect();
    let total = choices
        .iter()
        .try_fold(1usize, |n, c| n.checked_mul(c.len()))
        .unwrap_or(usize::MAX);

    let mut out = vec![];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..total.min(limit * 20) {
        let mut rest = i;
        let args: Vec<Value> = choices
            .iter()
            .map(|c| {
                let pick = if total <= limit * 20 {
                    let p = rest % c.len();
                    rest /= c.len();
                    p
                } else {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    (seed % c.len() as u64) as usize
                };
                c[pick]
            })
            .collect();
        // Throwing on purpose is one of the things that it does.
        if !impossible(f, &args) && matches!(first_broken_requires(&Machine::new(prog, 0), func, &args), Ok(None | Some(Fail::CallThrows(..)))) {
            out.push(args);
            if out.len() == limit {
                break;
            }
        }
    }
    out
}
