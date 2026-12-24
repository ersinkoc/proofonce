//! Concrete execution with JavaScript semantics. Used to replay solver
//! counterexamples and to compare repair candidates; it never proves anything.

use crate::ast::*;

/// Integers are `i128`; booleans are 0 and 1.
pub type Value = i128;

#[derive(Clone, Debug, PartialEq)]
pub enum Stop {
    Fail(Fail, Span),
    /// The arguments do not satisfy the function's own `requires`.
    Precondition,
    /// A contract computed something beyond `i128`; no conclusion possible.
    TooBig,
}

type Res<T> = Result<T, Stop>;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Program code: machine limits apply.
    Code,
    /// Contract: mathematical integers.
    Spec,
}

/// Runs `func` and checks its contract on the way in and out.
pub fn run(prog: &Program, func: usize, args: &[Value]) -> Res<Value> {
    let f = &prog.funcs[func];
    let mut env = vec![0; f.vars.len()];
    for (&p, &a) in f.params.iter().zip(args) {
        env[p] = a;
    }
    for r in &f.requires {
        if eval(prog, r, &env, Mode::Spec)? == 0 {
            return Err(Stop::Precondition);
        }
    }
    let end = Span::new(f.body_end, f.body_end + 1);
    let (v, at) = exec(prog, &f.body, &mut env)?.ok_or(Stop::Fail(Fail::MissingReturn, end))?;
    for (i, e) in f.ensures.iter().enumerate() {
        env[e.result] = v;
        if eval(prog, &e.pred, &env, Mode::Spec)? == 0 {
            return Err(Stop::Fail(Fail::Ensures(i), at));
        }
    }
    Ok(v)
}

fn exec(prog: &Program, stmts: &[Stmt], env: &mut Vec<Value>) -> Res<Option<(Value, Span)>> {
    for s in stmts {
        match s {
            Stmt::Set(v, e) => env[*v] = eval(prog, e, env, Mode::Code)?,
            Stmt::If(c, t, e, _) => {
                let taken = if eval(prog, c, env, Mode::Code)? != 0 {
                    Some(t)
                } else {
                    e.as_ref()
                };
                if let Some(b) = taken
                    && let Some(r) = exec(prog, b, env)?
                {
                    return Ok(Some(r));
                }
            }
            Stmt::Block(b) => {
                if let Some(r) = exec(prog, b, env)? {
                    return Ok(Some(r));
                }
            }
            Stmt::Return(e) => return Ok(Some((eval(prog, e, env, Mode::Code)?, e.span))),
            Stmt::Throw(span) => return Err(Stop::Fail(Fail::Throw, *span)),
            Stmt::Assert(e) => {
                if eval(prog, e, env, Mode::Spec)? == 0 {
                    return Err(Stop::Fail(Fail::Assert, e.span));
                }
            }
        }
    }
    Ok(None)
}

fn eval(prog: &Program, e: &Expr, env: &[Value], mode: Mode) -> Res<Value> {
    let ev = |e: &Expr| eval(prog, e, env, mode);
    Ok(match &e.kind {
        Kind::Int(n) => *n as Value,
        Kind::Bool(b) => *b as Value,
        Kind::Var(v) => env[*v],
        Kind::Neg(a) => ev(a)?.checked_neg().ok_or(Stop::TooBig)?,
        Kind::Not(a) => (ev(a)? == 0) as Value,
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
        Kind::Div(op, a, b) => {
            let (a, b) = (ev(a)?, ev(b)?);
            if b == 0 {
                return Err(Stop::Fail(Fail::DivByZero, e.span));
            }
            let (q, r) = (
                a.checked_div(b).ok_or(Stop::TooBig)?,
                a.checked_rem(b).ok_or(Stop::TooBig)?,
            );
            let negative = (a < 0) != (b < 0);
            match op {
                Div::Trunc => q,
                Div::Rem => r,
                Div::Floor => q - (r != 0 && negative) as Value,
                Div::Ceil => q + (r != 0 && !negative) as Value,
            }
        }
        Kind::Cmp(op, a, b) => {
            let (a, b) = (ev(a)?, ev(b)?);
            (match op {
                Cmp::Eq => a == b,
                Cmp::Ne => a != b,
                Cmp::Lt => a < b,
                Cmp::Le => a <= b,
                Cmp::Gt => a > b,
                Cmp::Ge => a >= b,
            }) as Value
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
        Kind::Min(v) | Kind::Max(v) => {
            let vals = v.iter().map(ev).collect::<Res<Vec<_>>>()?;
            let it = vals.into_iter();
            if matches!(e.kind, Kind::Min(_)) { it.min() } else { it.max() }
                .expect("front end rejects empty Math.min/max")
        }
        Kind::Abs(a) => ev(a)?.checked_abs().ok_or(Stop::TooBig)?,
        Kind::IsInt(v) => {
            for a in v {
                ev(a)?;
            }
            1
        }
        Kind::Call(i, args) => {
            let args = args.iter().map(ev).collect::<Res<Vec<_>>>()?;
            match first_broken_requires(prog, *i, &args)? {
                Some(n) => return Err(Stop::Fail(Fail::CallRequires(*i, n), e.span)),
                None => run(prog, *i, &args)?,
            }
        }
    })
}

fn first_broken_requires(prog: &Program, func: usize, args: &[Value]) -> Res<Option<usize>> {
    let f = &prog.funcs[func];
    let mut env = vec![0; f.vars.len()];
    for (&p, &a) in f.params.iter().zip(args) {
        env[p] = a;
    }
    for (n, r) in f.requires.iter().enumerate() {
        if eval(prog, r, &env, Mode::Spec)? == 0 {
            return Ok(Some(n));
        }
    }
    Ok(None)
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

    let choices: Vec<&[Value]> = f
        .params
        .iter()
        .map(|&p| if f.vars[p].ty == Ty::Bool { &[0, 1][..] } else { &pool[..] })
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
        if first_broken_requires(prog, func, &args) == Ok(None) {
            out.push(args);
            if out.len() == limit {
                break;
            }
        }
    }
    out
}
