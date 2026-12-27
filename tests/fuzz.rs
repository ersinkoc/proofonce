//! Random programs. "Proved" must survive execution, and execution must agree
//! with a real JavaScript engine.

use proofonce::ast::{Fail, Item, Program, Stmt, Ty};
use proofonce::interp::{self, Stop};
use proofonce::smt::{Answer, QUICK, Smt};
use proofonce::suggest::{apply, suggest};
use proofonce::verify::{Verdict, verify};
use proofonce::add::{Added, Options, add};
use proofonce::front;
use proofonce::vc;
use std::fmt::Write;
use std::process::Command;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
    fn pick<'a>(&mut self, v: &[&'a str]) -> &'a str {
        v[self.below(v.len())]
    }
}

fn int(r: &mut Rng, vars: &[&str], depth: usize) -> String {
    if depth == 0 || r.below(4) == 0 {
        return match r.below(3) {
            0 => r.pick(&["0", "1", "2", "-1", "-3", "7", "10", "100"]).to_string(),
            _ => r.pick(vars).to_string(),
        };
    }
    let a = int(r, vars, depth - 1);
    let b = int(r, vars, depth - 1);
    match r.below(13) {
        0..3 => format!("({a} + {b})"),
        3..5 => format!("({a} - {b})"),
        5 => format!("({a} * {b})"),
        6 => format!("idiv({a}, {b})"),
        7 => format!("({a} % {b})"),
        8 => format!("Math.floor({a} / {b})"),
        9 => format!("Math.ceil({a} / {b})"),
        10 => format!("Math.{}({a}, {b})", r.pick(&["min", "max"])),
        11 if depth > 1 => format!("Math.round({a} / {b})"),
        11 => format!("Math.abs({a})"),
        _ => format!("({} ? {a} : {b})", cond(r, vars, depth - 1)),
    }
}

fn cond(r: &mut Rng, vars: &[&str], depth: usize) -> String {
    if depth > 0 && r.below(3) == 0 {
        let (a, b) = (cond(r, vars, depth - 1), cond(r, vars, depth - 1));
        return match r.below(3) {
            0 => format!("({a} && {b})"),
            1 => format!("({a} || {b})"),
            _ => format!("!({a})"),
        };
    }
    let op = r.pick(&["<", "<=", ">", ">=", "===", "!=="]);
    format!("{} {op} {}", int(r, vars, depth.min(1)), int(r, vars, 0))
}

/// Mostly small inputs, so that a useful share of the functions is provable.
fn function(r: &mut Rng, name: &str) -> String {
    let ab = ["a", "b"];
    let abx = ["a", "b", "x"];
    let bound = r.pick(&["10", "1000", "1000000", "9007199254740991"]);
    let extra = r.pick(&["b > 0", "a <= b", "b !== 0", "a >= 0", "true"]);
    let ens = match r.below(6) {
        0 => "r >= 0".to_string(),
        1 => "r >= a || r >= b".to_string(),
        2 => "r <= a * a + b * b + 200".to_string(),
        3 => "r !== a || r >= b || true".to_string(),
        4 => format!("r * r >= {}", int(r, &ab, 1).replace('%', "+").replace('/', "-").replace("idiv", "Math.max").replace("Math.floor", "Math.abs").replace("Math.ceil", "Math.abs")),
        _ => "-10000000 <= r && r <= 10000000".to_string(),
    };
    let mut s = format!(
        "export function {name}(a: int, b: int): int {{\n  requires(Math.abs(a) <= {bound} && Math.abs(b) <= {bound});\n  requires({extra});\n  ensures(r => {ens});\n"
    );
    writeln!(s, "  let x = {};", int(r, &ab, 2)).unwrap();
    writeln!(s, "  if ({}) {{ x {} {}; }} else {{ {} }}",
        cond(r, &abx, 1), r.pick(&["=", "+=", "-=", "*="]), int(r, &abx, 1),
        ["x++;", "x--;", "const y = x; x = y;", "return a;", ""][r.below(5)]).unwrap();
    writeln!(s, "  if ({}) return {};", cond(r, &abx, 1), int(r, &abx, 1)).unwrap();
    writeln!(s, "  return {};\n}}", int(r, &abx, 2)).unwrap();
    s
}

/// A counting loop with an invariant that is sometimes right.
fn looping(r: &mut Rng, name: &str) -> String {
    let vars = ["a", "b", "x", "i"];
    let update = match r.below(11) {
        8 => format!("if ({}) {{ x += 3; break; }}", cond(r, &vars, 1)),
        9 => format!("if ({}) {{ i++; x = i; continue; }} else {{ x++; }}", cond(r, &vars, 1)),
        10 => format!("for (let j = i; j < 4; j++) {{ if ({}) break; if (j === 1) continue; x++; }}", cond(r, &vars, 1)),
        0 => "x += 1;".to_string(),
        1 => "x += i;".to_string(),
        2 => "x = Math.max(x, i);".to_string(),
        3 => format!("if ({}) x++;", cond(r, &vars, 1)),
        4 => "x -= 1;".to_string(),
        5 => format!("if ({}) return {};", cond(r, &vars, 1), int(r, &vars, 1)),
        6 => "if (x > 50) { x = 0; } else { x += 2; }".to_string(),
        _ => format!("x = {};", int(r, &vars, 1)),
    };
    let start = r.pick(&["0", "a", "Math.abs(a)", "b"]);
    let count = r.pick(&["i >= 0 && i <= b", "i >= 0 && i <= b", "i >= 0 && i <= b", "i <= b", "i >= 0"]);
    let inv = r.pick(&["x >= 0", "x >= a", "x === a + i", "x === i", "x <= 2000", "x >= i", "x <= 100 + i * i", "x >= -2000 && x <= 2000"]);
    let measure = r.pick(&["b - i", "b - i", "b - i", "b", "100 - i", "x"]);
    let ens = r.pick(&["r >= 0", "r >= a", "r === a + b", "r === b", "r <= 5000", "true", "r >= b"]);
    format!(
        "export function {name}(a: int, b: int): int {{
  requires(Math.abs(a) <= 100 && b >= 0 && b <= 60);
  ensures(r => {ens});
  let x = {start};
  let i = 0;
  while (i < b) {{
    invariant(() => {count});
    invariant(() => {inv});
    decreases(() => {measure});
    {update}
    i += {};
  }}
  return {};
}}\n",
        r.pick(&["1", "1", "1", "2"]),
        r.pick(&["x", "x", "i", "Math.abs(x)"]),
    )
}

/// A plain counter without `decreases`, in either direction.
fn counting(r: &mut Rng, name: &str) -> String {
    let vars = ["a", "b", "x", "i"];
    let (from, to) = (r.pick(&["0", "1", "a", "b", "-3"]), r.pick(&["b", "b", "b - a", "Math.max(a, b)", "9"]));
    let header = match r.below(5) {
        0 => format!("let i = {from}; i < {to}; i++"),
        1 => format!("let i = {from}; i <= {to}; i++"),
        2 => format!("let i = {from}; {to} > i; i += 1"),
        3 => format!("let i = {to}; i > {from}; i--"),
        _ => format!("let i = {to}; i >= {from}; i--"),
    };
    let update = match r.below(9) {
        6 => format!("if ({}) {{ x = i; break; }} x = Math.min(x, i);", cond(r, &vars, 1)),
        7 => format!("if ({}) continue; x++; if (x > 40) break;", cond(r, &vars, 1)),
        8 => format!("switch (i % 3) {{ case 0: continue; case 1: x = {}; break; default: x--; }}", int(r, &vars, 1)),
        0 => "x += 1;".to_string(),
        1 => "x = Math.max(x, i);".to_string(),
        2 => format!("if ({}) x++;", cond(r, &vars, 1)),
        3 => format!("if ({}) return {};", cond(r, &vars, 1), int(r, &vars, 1)),
        4 => "x = i;".to_string(),
        _ => format!("x = {};", int(r, &vars, 1)),
    };
    let inv = r.pick(&["true", "x >= 0", "x >= a", "x <= 2000", "x >= -200 && x <= 200", "x === i", "i >= 0", "i <= b"]);
    let ens = r.pick(&["r >= 0", "r >= a", "r <= b", "r <= 5000", "true", "r >= -200 && r <= 200"]);
    format!(
        "export function {name}(a: int, b: int): int {{
  requires(Math.abs(a) <= 100 && b >= 0 && b <= 60);
  ensures(r => {ens});
  let x = {};
  for ({header}) {{
    invariant(() => {inv});
    {update}
  }}
  return x;
}}\n",
        r.pick(&["0", "a", "Math.abs(a)", "b"]),
    )
}

/// Texts and `switch`, in shapes that are often not accepted.
fn choosing(r: &mut Rng, name: &str) -> String {
    let texts = ["\"x\"", "\"y\"", "\"z\"", "\"\""];
    let subject = r.pick(&["t", "t", "s", "a", "x", "a % 3", "b > 0", "true"]);
    let vars = ["a", "b", "x"];
    let mut cases = String::new();
    for _ in 0..r.below(5) {
        let label = match subject {
            "t" | "s" => r.pick(&[texts[0], texts[1], texts[2], texts[3], "s", "t"]).to_string(),
            "true" | "b > 0" => cond(r, &vars, 1),
            _ => r.pick(&["0", "1", "2", "-1", "b", "a", "7", "a + b", "idiv(b, 2)"]).to_string(),
        };
        write!(cases, " case {label}:").unwrap();
        cases += &match r.below(8) {
            0 => String::new(),
            1 => " x = 5; ".to_string(),
            2 => format!(" if ({}) return 4;", cond(r, &vars, 1)),
            3 => format!(" {{ const y = {}; x = y; break; }}", int(r, &vars, 1)),
            4 => format!(" if ({}) {{ return 6; }} else {{ x = 7; }} break;", cond(r, &vars, 1)),
            5 => format!(" x += {}; break;", int(r, &vars, 1)),
            _ => format!(" return {};", int(r, &vars, 1)),
        };
    }
    cases += &match r.below(4) {
        0 => String::new(),
        1 => " default:".to_string(),
        2 => " default: x = 3; break;".to_string(),
        _ => format!(" default: return {};", int(r, &vars, 1)),
    };
    let ens = r.pick(&["r >= 0", "r !== 7", "t === \"x\" || r <= a", "r >= -1000 && r <= 1000", "true", "r === a || t !== s"]);
    let last = r.pick(&["return x;", "return t === s ? x : 0;", "return s === \"x\" ? 1 : x;", "if (t === \"x\") return 1; if (t === \"y\") return 2; if (t === \"z\") return x;", ""]);
    format!(
        "export function {name}(a: int, b: int, t: \"x\" | \"y\" | \"z\", s: string): int {{
  requires(Math.abs(a) <= 9 && Math.abs(b) <= 9);
  ensures(r => {ens});
  let x = {};
  switch ({subject}) {{{cases} }}
  {last}
}}\n",
        int(r, &["a", "b"], 1),
    )
}

/// Constant objects and lists.
fn looking_up(r: &mut Rng, name: &str) -> String {
    let number = |r: &mut Rng| r.pick(&["0", "1", "-1", "2", "5", "-7", "N"]).to_string();
    let text = |r: &mut Rng| r.pick(&["\"x\"", "\"y\"", "\"z\"", "\"\"", "X"]).to_string();
    let list = |r: &mut Rng, item: &dyn Fn(&mut Rng) -> String| {
        (0..r.below(5)).map(|_| item(r)).collect::<Vec<_>>().join(", ")
    };
    let (numbers, texts, local) = (list(r, &number), list(r, &text), list(r, &text));
    let mut fields = ["x", "y", "z"].map(|k| format!("{k}: {{ n: {}, t: {}, deep: {{ b: {} }} }}", number(r), text(r), r.pick(&["true", "false"])));
    let mut flat = ["x", "\"y\"", "z"].map(|k| format!("{k}: {}", number(r)));
    let (i, j) = (r.below(3), r.below(3));
    fields.swap(0, i);
    flat.swap(1, j);
    let some = |r: &mut Rng, depth: usize| -> String {
        let key = r.pick(&["t", "t", "T[t].t", "(a > b ? t : \"y\")", "\"z\""]);
        match r.below(9) {
            0 | 1 => format!("F[{}]", r.pick(&["t", "(a > 0 ? \"x\" : t)", "\"x\""])),
            2 => format!("T[{}].n", r.pick(&["t", "(b > 2 ? \"z\" : t)"])),
            3 => format!("NUMBERS.indexOf({})", int(r, &["a", "b"], depth)),
            4 => format!("TEXTS.indexOf({})", r.pick(&["t", "s", key])),
            5 => format!("local.indexOf({})", r.pick(&["t", "s", key])),
            6 => format!("(T[t].deep.b ? {} : TEXTS.length)", int(r, &["a", "b"], depth)),
            7 => format!("(TEXTS.includes({}) ? 3 : T.y.n)", r.pick(&["t", "s"])),
            _ => format!("(NUMBERS.includes({}) && T[t].t !== s ? F.x : o[t])", r.pick(&["a", "b", "a + b"])),
        }
    };
    let (one, two) = (some(r, 1), some(r, 0));
    let ens = r.pick(&["r >= -8", "r >= 0", "r !== 5", "t === \"x\" || r <= a", "r >= -40 && r <= 40", "r >= F[t]", "true", "TEXTS.includes(t) || r > 0"]);
    format!(
        "export function {name}(a: int, b: int, t: \"x\" | \"y\" | \"z\", s: string): int {{
  requires(Math.abs(a) <= 9 && Math.abs(b) <= 9);
  ensures(r => {ens});
  const local = [{local}];
  const o = {{ y: b, x: a, z: F.y }};
  let x = {one};
  if ({}) x = {two};
  return x {} {};
}}
const F = {{ {} }}, T = {{ {} }}, NUMBERS = [{numbers}], TEXTS = [{texts}];\n",
        cond(r, &["a", "b", "x"], 1),
        r.pick(&["+", "-", "*"]),
        r.pick(&["1", "b", "F[t]"]),
        flat.join(", "),
        fields.join(", "),
    )
    .replace("F[", &format!("F{name}[")).replace("F.", &format!("F{name}.")).replace("const F ", &format!("const F{name} "))
    .replace("T[", &format!("T{name}[")).replace("T.", &format!("T{name}.")).replace(", T =", &format!(", T{name} ="))
    .replace("NUMBERS", &format!("NUMBERS{name}")).replace("TEXTS", &format!("TEXTS{name}"))
}

/// The next function that is accepted.
fn accepted(r: &mut Rng, name: &str) -> String {
    loop {
        let f = choosing(r, name);
        if front::parse(&(head("./proofonce.ts") + &f)).is_ok() {
            return f;
        }
    }
}

/// Drops the invariants, so that wrong ones do not hide what the loop computes.
fn strip(stmts: &mut [Stmt]) {
    for s in stmts {
        match s {
            Stmt::While(w) => {
                w.invariants.clear();
                strip(&mut w.body);
            }
            Stmt::Block(b) => strip(b),
            Stmt::If(_, t, e, _) => {
                strip(t);
                strip(e.as_deref_mut().unwrap_or_default());
            }
            _ => {}
        }
    }
}

fn head(path: &str) -> String {
    format!("import {{ type int, requires, ensures, invariant, decreases, idiv }} from \"{path}\";\n")
}

/// Says the same as the functions that [`listing`] calls, where that is known.
fn whole_without_calls(c: &str) -> String {
    let mut out = c.to_string();
    while let Some(i) = out.find("near(") {
        let end = i + out[i..].find(')').unwrap();
        let (a, b) = out[i + 5..end].split_once(", ").unwrap();
        out = format!("{}({a} >= {b} - 1 && {a} <= {b} + 1){}", &out[..i], &out[end + 1..]);
    }
    if ["half", "small", "next"].iter().any(|f| out.contains(f)) { "true".into() } else { out }
}

/// Questions about lists, in every position where a condition can be.
fn listing(r: &mut Rng, name: &str) -> String {
    fn about(r: &mut Rng, item: usize) -> String {
        let number = ["x", "n", "o.n"][item];
        let one = match (r.below(9), item) {
            // Its promise ties the result to an argument that may be too large.
            (7, _) => format!("next({number} {}) > {}", r.pick(&["+ 1", "- 1", "* 2", "+ a"]), r.pick(&["0", "a", number])),
            (8, _) => format!("next(a * {}) !== {number}", r.pick(&["a", "2", "1000000"])),
            (5, _) => format!("near({number}, a)"),
            (6, _) => format!("half({number}) {} 1", r.pick(&["<", ">", "==="])),
            (0, 1) => "up".to_string(),
            (0, 2) => "!o.up".to_string(),
            (1, 1) => format!("t === {}", r.pick(&["\"p\"", "\"q\""])),
            (1, 2) => format!("(o.t !== \"p\" || o.n > {})", r.pick(&["0", "a"])),
            (2, _) => format!("{number} {} a", r.pick(&["<", ">=", "===", "!=="])),
            (3, _) => format!("({number} > 0 ? {number} : a) {} 2", r.pick(&["<", ">"])),
            _ => format!("{number} {} {}", r.pick(&["<", "<=", ">", ">=", "===", "!=="]), r.pick(&["0", "1", "2", "-1", "5"])),
        };
        match r.below(6) {
            0 => format!("!({one})"),
            1 => format!("{one} && {number} !== 1"),
            2 => format!("{one} || {number} === a"),
            _ => one,
        }
    }
    fn whole(r: &mut Rng, depth: usize) -> String {
        if depth > 0 && r.below(2) == 0 {
            let (a, b) = (whole(r, depth - 1), whole(r, depth - 1));
            return match r.below(6) {
                0 => format!("({a} && {b})"),
                1 => format!("({a} || {b})"),
                2 => format!("!{a}"),
                3 => format!("({a} === {b})"),
                4 => format!("({a} !== {b})"),
                _ => format!("({a} ? {b} : {})", whole(r, 0)),
            };
        }
        let item = r.below(3);
        let list = ["xs", "os", "os"][item];
        let p = about(r, item);
        let arrow = ["x", "({ n, up, t })", "o"][item];
        match r.below(7) {
            0 | 1 => format!("{list}.every({arrow} => {p})"),
            2 | 3 => format!("{list}.some({arrow} => {p})"),
            4 => format!("({list}.filter({arrow} => {p}).length {} {})", r.pick(&["===", "<", ">=", "!=="]), r.pick(&["0", "1", "xs.length", "os.length", "a"])),
            5 => format!("({list}.length {} {})", r.pick(&["===", "<", ">=", "!=="]), r.pick(&["0", "1", "2", "a"])),
            _ if r.below(2) == 0 => {
                let word = r.pick(&["findIndex", "find"]);
                let what = r.pick(&["a", "1", "0", "xs.length", "Math.abs(a)", "a - 1"]);
                match (r.below(5), word) {
                    (0, _) => format!("xs.includes({what})"),
                    (1, _) => format!("(xs.indexOf({what}) {} {})", r.pick(&["===", "<", ">="]), r.pick(&["0", "1", "-1", "a"])),
                    (_, "find") if item == 0 => format!("(xs.find(x => {p}) {} {})", r.pick(&["===", "!=="]), r.pick(&["undefined", "a", "1"])),
                    (_, "find") => format!("({list}.find({arrow} => {p})?.{} {} {})", r.pick(&["n", "n"]), r.pick(&["===", "!=="]), r.pick(&["undefined", "a", "1", "0"])),
                    _ => format!("({list}.findIndex({arrow} => {p}) {} {})", r.pick(&["===", "<", ">=", "!=="]), r.pick(&["0", "1", "-1", "a", "xs.length - 1"])),
                }
            }
            _ => r.pick(&["(a > 1)", "xs.every(small)", "xs.some(small)", "near(a, 1)"]).to_string(),
        }
    }
    // Contracts cannot call functions.
    let plain = |r: &mut Rng| loop {
        let c = whole(r, 1);
        if !["near", "half", "small", "next"].iter().any(|f| c.contains(f)) {
            return c;
        }
    };
    let (given, wanted, first, second) = (plain(r), plain(r), whole(r, 1), whole(r, 1));
    // Often something that follows from what is given.
    let wanted = match r.below(5) {
        0 if first != whole_without_calls(&first) => format!("r === ({})", whole_without_calls(&first)),
        0 => format!("r === {first}"),
        1 => format!("(r || !{given})"),
        2 => format!("!r || {} || {wanted}", whole_without_calls(&second)),
        _ => format!("r === {wanted}"),
    };
    let result = match r.below(4) {
        0 => given.clone(),
        1 => format!("{first} && {given}"),
        _ => first.clone(),
    };
    format!(
        "export function {name}(a: int, xs: int[], os: {{ n: int; up: boolean; t: \"p\" | \"q\" }}[]): boolean {{
  requires(a > -4 && a < 9);
  requires({given});
  ensures(r => {wanted});
  if ({second}) return {result};
  return {first};
}}
function near(a: int, b: int): boolean {{ requires(b > -99 && b < 99); ensures(r => r === (a >= b - 1 && a <= b + 1)); return a >= b - 1 && b + 1 >= a; }}
function half(a: int): int {{ requires(a > -9007199254740991); ensures(r => 2 * r <= a && a <= 2 * r + 1); return Math.floor(a / 2); }}
function next(a: int): int {{ ensures(r => r === a); return a; }}
function small(a: int): boolean {{ ensures(r => !r || a < 9); return a < 5; }}\n"
    )
    .replace("near(", &format!("near_{name}(")).replace("half(", &format!("half_{name}(")).replace("next(", &format!("next_{name}(")).replace("small", &format!("small_{name}"))
}

/// Values that may be missing, in every position where they can be.
fn missing(r: &mut Rng, name: &str) -> String {
    fn number(r: &mut Rng, depth: usize) -> String {
        if depth == 0 || r.below(5) == 0 {
            return r.pick(&["a", "p.v", "0", "1", "2", "z", "(on ? 1 : 0)", "(p.on ? 1 : 2)"]).to_string();
        }
        let m = r.pick(&["p.d", "p.d", "b", "n", "q", "u?.c", "u?.i?.d", "p.i?.v"]);
        let other = number(r, depth - 1);
        // `!` cannot follow a chain.
        if m.contains('?') {
            return match r.below(3) {
                0 => format!("opt({m})"),
                1 => format!("deep({})", r.pick(&["u", "null", "{ c: a }", "{ c: 1, i: { v: 2, d: b } }", "{ c: a, i: p.i }"])),
                _ => format!("({m} ?? {other})"),
            };
        }
        match r.below(23) {
            19 => format!("({}(p) ?? {other})", r.pick(&["some", "some"])),
            20 => format!("({}(p){} ?? {other})", r.pick(&["same", "same"]), r.pick(&["?.v", "?.d"])),
            21 => format!("(seek(os, {}){} ?? {other})", r.pick(&["a", "1", "p.v"]), r.pick(&["?.v", "?.d", "?.i?.v", "?.i?.d"])),
            22 => format!("({} ? {} : {other})", r.pick(&["same(p)", "seek(os, a)", "some(p) !== undefined", "seek(os, 1)?.i"]), r.pick(&["same(p)!.v", "seek(os, a)!.v", "some(p)!", "1"])),
            16 => format!("(os.find(o => {}){} ?? {other})", item(r), r.pick(&["?.d", "?.v", "?.i?.v", "?.i?.d"])),
            17 => format!("Math.max(os.findIndex(o => {}), {other})", item(r)),
            18 => format!("{}(os.find(o => {}){})", r.pick(&["opt", "opt"]), item(r), r.pick(&["?.d", "?.v"])),
            14 => format!("({} ? u{}.c : {other})", object(r), r.pick(&["", "!"])).replace("u.c", "u!.c"),
            15 => format!("({} ? inner(u!.i) : {other})", object(r)),
            0..=2 => format!("({m} ?? {other})"),
            3 => format!("({m} != null ? {m}! : {other})"),
            4 => format!("({m} == null ? {other} : Math.max({m}!, {other}))"),
            5 => format!("({} ? {m}! : {other})", test(r, depth - 1)),
            6 => format!("opt({})", r.pick(&["p.d", "b", "q", "", "undefined", &other])),
            7 => format!("pass({})", r.pick(&["p", "{ v: 1 }", "{ ...p, v: 2 }", "{ ...p, d: undefined }", "{ v: a, d: b }", "{ v: 0, t: p.t, d: q }", "v"])),
            8 => format!("pass({{ v: {other}, d: {m} }})").replace("d: n", "d: 1"),
            9 => format!("({} ? 1 : {other})", test(r, depth - 1)),
            10 => format!("os.filter(o => {}).length", item(r)),
            11 => r.pick(&["(os.length > 0 ? os[0].d ?? 1 : 2)", "(os.length > 0 && os[0].d !== undefined ? os[0].d : 3)", "opt(os.length > 0 ? os[0].d! : 3)"]).to_string(),
            _ => format!("Math.max({other}, {})", number(r, depth - 1)),
        }
    }
    fn test(r: &mut Rng, depth: usize) -> String {
        let m = r.pick(&["p.d", "p.d", "b", "q"]);
        let x = number(r, depth.min(1));
        match r.below(21) {
            19 => format!("{}os.find(o => {})", r.pick(&["!", "!!"]), item(r)),
            20 => format!("os.find(o => {})?.d {} {x}", item(r), r.pick(&["===", "!=="])),
            15 => object(r),
            16 => format!("u?.i?.d {} {x}", r.pick(&["===", "!=="])),
            17 => format!("u?.c {} {}", r.pick(&["===", "!=="]), r.pick(&["undefined", "a", "p.d", "n"])),
            18 => format!("p.i?.v {} undefined", r.pick(&["===", "!==", "==", "!="])),
            0 => format!("{m} === undefined"),
            1 => format!("{m} !== undefined"),
            2 => format!("n {} null", r.pick(&["===", "!==", "==", "!="])),
            3 => format!("{m} {} {x}", r.pick(&["===", "!=="])),
            4 => format!("{x} {} n", r.pick(&["===", "!=="])),
            5 => format!("{m} {} {}", r.pick(&["===", "!=="]), r.pick(&["p.d", "b", "q", "n"])),
            6 => format!("p.t {} {}", r.pick(&["===", "!=="]), r.pick(&["\"x\"", "\"y\"", "undefined"])),
            7 => format!("p.on {} {}", r.pick(&["===", "!=="]), r.pick(&["true", "false", "undefined"])),
            8 => r.pick(&["(p.on ?? false)", "!p.on", "(!p.on || on)", "!!p.on"]).into(),
            9 => format!("({m} !== undefined && {m} > {x})"),
            10 => format!("({m} === undefined || {m} <= {x})"),
            11 => format!("({m} {} undefined || {m}! < {x})", r.pick(&["===", "===", "!=="])),
            12 => format!("os.{}(o => {})", r.pick(&["every", "some"]), item(r)),
            13 if depth > 0 => format!("!({})", test(r, depth - 1)),
            _ => format!("{x} < {}", number(r, depth.min(1))),
        }
    }
    fn object(r: &mut Rng) -> String {
        r.pick(&["!!u", "!u", "u !== null", "(u && u.i)", "(!u || !u.i)", "(u && a > 0)", "u?.i !== undefined", "(u && u.c > a)", "(u !== null && u.i !== undefined && u.i.v > 0)", "!(u && u.i && u.i.d === undefined)"]).to_string()
    }
    fn item(r: &mut Rng) -> String {
        r.pick(&["o.i?.v === a", "!o.on", "(o.on && o.v > 0)", "o.i !== undefined", "(!o.i || o.i.v < 2)", "inner(o.i) > 0", "o.i!.v > 0", "o.d === undefined", "o.d !== undefined && o.d > 0", "(o.d ?? 0) < 2", "o.d === a", "o.d !== p.d", "o.t === \"x\"", "o.t !== p.t", "pass(o) > 0", "opt(o.d) === 1", "(o.d === undefined || opt(o.d) === o.d)", "o.d! > 1"]).to_string()
    }
    let value = number(r, 3);
    let early = match r.below(3) {
        0 => format!("  if ({}) return {};\n", test(r, 1), number(r, 1)),
        _ => String::new(),
    };
    let body = r.pick(&["if (o.d !== undefined) s = Math.max(s, o.d);", "if (o.d === undefined) continue; s += o.d;", "s += o.d ?? 0;", "if (o.d === p.d) s += 1;", "if (o.t !== undefined && o.d! > 0) s += 1;", "if (o.d === undefined) return 1;", "if (o.i && o.i.v > s) s = o.i.v;", "const i = o.i; if (!i) continue; s += i.v;", "s += o.i?.v ?? 0;"]);
    let the_loop = if r.below(2) == 0 { "let s = 0;\n".into() } else { format!("let s = 0;\n  for (const o of os) {{ {body} }}\n") };
    let look = item(r);
    let (the_loop, value) = match r.below(5) {
        3 => (format!("const w = {};\n  ", r.pick(&["seek(os, a)", "seek(os, 1)"])), format!("(w ? {} : {value})", r.pick(&["w.v", "w.d ?? 1", "inner(w.i)", "pass(w)", "w.d!"]))),
        0 => (format!("const w = os.find(o => {look});\n  "), format!("(w ? {} : {value})", r.pick(&["w.v", "w.d ?? 1", "inner(w.i)", "pass(w)", "w.d!"]))),
        1 => (format!("for (let i = 0; i < os.length; i++) {{ const o = os[i]; if ({look}) return i; }}\n"), "-1".to_string()),
        _ => (the_loop, value),
    };
    let same = [look.contains("pass"), look.contains("opt"), look.contains("inner")].iter().any(|x| *x);
    let value = if the_loop.contains("let s = 0") && the_loop.len() > 20 { format!("Math.max(s, {value})") } else { value };
    let claim = match r.below(13) {
        11 if !same => format!("r === os.findIndex(o => {look}) || r > -99"),
        11 | 12 if !same && the_loop.contains("return i;") => format!("r === os.findIndex(o => {look})"),
        12 if !same && the_loop.contains("w = os.find") => format!("os.some(o => {look}) || r > -99"),
        11 | 12 => "r > -999".into(),
        9 => "u !== null || r >= -9".into(),
        10 => "r >= (u?.i?.v ?? 0) || p.i === undefined".into(),
        0 => "r >= 0".into(),
        1 => "p.d === undefined || r >= 0".into(),
        2 => "p.d !== undefined || r === 0 || b !== undefined".into(),
        3 => format!("r !== {} || n === null", r.below(4)),
        4 => "r >= (p.d ?? 0)".into(),
        5 => "r === (p.d ?? 0) || r >= -9".into(),
        6 => "p.t === undefined || r <= 99".into(),
        _ => "r > -9999 && r < 9999".into(),
    };
    // A result that may be missing.
    let (ret, value, claim) = match r.below(3) {
        0 => {
            let m = r.pick(&["p.d", "b", "some(p)", "undefined", "u?.c", "same(p)?.v", "seek(os, a)?.d", "os.find(o => o.v > 0)?.v", "(p.d ?? b)"]);
            let value = match r.below(4) {
                0 => m.to_string(),
                1 => format!("{} ? {m} : {value}", test(r, 1)),
                2 => format!("{} ? {value} : undefined", test(r, 1)),
                _ => format!("{} ? {value} : {m}", test(r, 1)),
            };
            let claim = r.pick(&["r !== undefined || b === undefined || a < 9", "r === undefined || r > -9999", "r !== undefined", "p.d === undefined || r !== undefined", "r === undefined || r >= 0", "r === p.d || r !== undefined || p.d !== undefined", "(r ?? 1) !== 0"]);
            ("int | undefined", value, claim.to_string())
        }
        _ => ("int", value, claim),
    };
    let body = format!("  const v = p;\n  const {{ d: q }} = p;\n  const {{ d: z = 2, on = true }} = p;\n{early}  {the_loop}  return {value};\n");
    with_missing(name, ret, &claim, &body)
}

/// A function with every kind of value that may be missing, and some to call.
fn with_missing(name: &str, ret: &str, claim: &str, body: &str) -> String {
    let small = |m: &str| format!("{m} === undefined || ({m} > -9 && {m} < 9)");
    format!(
        "interface I {{ v: int; d?: int }}
interface Q {{ v: int; d?: int; t?: \"x\" | \"y\"; on?: boolean; i?: I }}
interface W {{ c: int; i?: I }}
export function {name}(a: int, p: Q, n: int | null, b: int | undefined, os: Q[], u: W | null): {ret} {{
  requires(a > -9 && a < 9 && p.v > -9 && p.v < 9 && os.length < 5);
  requires({}, {}, n === null || (n > -9 && n < 9), os.every(o => {}));
  requires(p.i === undefined || (p.i.v > -9 && p.i.v < 9), !u || (u.c > -9 && u.c < 9), !u || !u.i || (u.i.v > -9 && u.i.v < 9), !u || !u.i || u.i.d === undefined || (u.i.d > -9 && u.i.d < 9), os.every(o => !o.i || (o.i.v > -9 && o.i.v < 9)));
  ensures(r => {claim});
{body}}}
function opt(x?: int): int {{ ensures(r => r === (x ?? 1)); return x === undefined ? 1 : x; }}
function inner(x?: I): int {{ ensures(r => r === (x?.v ?? 2)); if (!x) return 2; return x.v; }}
function some(x: Q): int | undefined {{ ensures(r => r === x.d); return x.d; }}
function same(x: Q): I | undefined {{ ensures(r => r === undefined ? x.i === undefined : x.i !== undefined && r.v === x.i.v && r.d === x.i.d); return x.i; }}
function seek(xs: Q[], a: int): Q | undefined {{ ensures(r => (r !== undefined) === xs.some(x => x.v === a)); ensures(r => r === undefined || (r.v === a && (r.d === undefined || xs.some(x => x.d === r.d)))); return xs.find(x => x.v === a); }}
function deep(x: W | null): int {{ ensures(r => r === (x?.i?.d ?? 4)); if (x && x.i) return x.i.d ?? 4; return 4; }}
function pass(x: Q): int {{ ensures(r => x.d === undefined ? r === 0 : r === x.d); if (x.d === undefined) return 0; return x.d; }}\n",
        small("p.d"), small("b"), small("o.d")
    )
}

/// Objects and optional values in variables that change.
fn changing(r: &mut Rng, name: &str) -> String {
    fn number(r: &mut Rng) -> String {
        r.pick(&["a", "1", "s", "best.v", "best.v", "(best.d ?? 2)", "(m ?? 3)", "(w ? w.c : 4)", "(w?.i?.v ?? 5)", "(best.i?.v ?? 6)", "(o ? o.v : 7)", "(o?.d ?? 8)", "Math.max(best.v, a)", "pass(best)", "old.v"]).to_string()
    }
    fn test(r: &mut Rng) -> String {
        let (x, y) = (number(r), number(r));
        match r.below(8) {
            0 => format!("m === {}", r.pick(&["undefined", "best.d", "a", "b"])),
            1 => r.pick(&["!o", "o", "!w", "w && w.i", "o && !w", "best.i", "!best.i"]).into(),
            2 => format!("o === undefined || o.v {} {x}", r.pick(&["<", ">", "==="])),
            3 => "best.t === \"x\"".into(),
            _ => format!("{x} {} {y}", r.pick(&["<", ">", "===", "!==", "<="])),
        }
    }
    fn step(r: &mut Rng, item: &str, depth: usize) -> String {
        let (x, y) = (number(r), number(r));
        match r.below(if depth == 0 { 14 } else { 18 }) {
            0 | 1 => format!("best = {item};"),
            2 => format!("best = {{ v: best.d ?? {x}, d: best.v }};"),
            3 => format!("best = {{ ...best, v: {x} }};"),
            4 => format!("{{ const next = {item}; best = {{ ...next, d: best.v, t: best.t }}; }}"),
            5 => format!("best = {} ? {item} : best;", test(r)),
            6 => format!("o = {};", r.pick(&["undefined", "best", "p", "seek(os, a)", "os.find(o => o.v === best.v)", item])),
            7 => format!("m = {};", r.pick(&["undefined", "b", "best.d", "best.v", "m", "some(best)", "o?.d"])),
            8 => format!("w = {};", r.pick(&["null", "u", "{ c: best.v }", "{ c: a, i: best.i }", "{ c: w ? w.c : 1, i: w?.i }"])),
            9 => format!("best = {{ v: {x}, i: {{ v: {y}, d: best.i?.v }} }};"),
            10 => format!("w = {{ c: {x}, i: {{ v: w ? w.c : 0, d: w?.i?.v }} }};"),
            11 => format!("o = {} ? undefined : {{ v: {y} }};", test(r)),
            12 => "{ const { v: k, i: j } = best; best = p; s = k; if (j) m = j.v; }".into(),
            13 => "{ const kept = best; best = { v: 1 }; s = kept.v; best = kept; }".into(),
            14 | 15 => format!("if ({}) {{ {} {} }}", test(r), step(r, item, depth - 1), step(r, item, depth - 1)),
            _ => format!("if ({}) {{ {} }} else {{ {} }}", test(r), step(r, item, depth - 1), step(r, item, depth - 1)),
        }
    }
    let mut body = "  const old = p;\n  let best = p;\n  let s = 0;\n".to_string();
    body += &format!("  let o: Q | undefined = {};\n", r.pick(&["undefined", "p", "seek(os, 1)"]));
    body += &format!("  let m: int | undefined = {};\n  let w: W | null = {};\n", r.pick(&["undefined", "b", "1"]), r.pick(&["null", "u"]));
    for _ in 0..1 + r.below(4) {
        body += &format!("  {}\n", step(r, "p", 2));
    }
    match r.below(4) {
        0 => body += &format!("  for (const x of os) {{ {} }}\n", step(r, "x", 2)),
        1 => body += &format!("  for (let i = 0; i < os.length; i++) {{ {} }}\n", step(r, "os[i]", 1)),
        _ => {}
    }
    if r.below(3) == 0 {
        let claim = r.pick(&["r === undefined || r > -99", "r !== undefined", "r === undefined", "r === b || r !== undefined"]);
        return with_missing(name, "int | undefined", claim, &format!("{body}  return {};\n", r.pick(&["m", "best.d", "o?.v", "w?.i?.d", "o?.i?.v"])));
    }
    let claim = r.pick(&["r > -999", "r === p.v", "r >= 0", "r !== 3", "r === a || r === p.v", "r === (p.d ?? 0)", "r <= Math.max(a, p.v)"]);
    with_missing(name, "int", claim, &format!("{body}  return {};\n", number(r)))
}

/// `filter(...)` before other methods, `forEach`, `at` and loops without braces.
fn chained(r: &mut Rng, name: &str) -> String {
    fn when(r: &mut Rng) -> String {
        r.pick(&["o.v > 0", "o.v !== a", "o.on", "!o.on", "o.d !== undefined", "(o.d ?? 0) < 2", "o.i", "o.t === \"x\"", "o.v <= p.v", "o.d === b", "pass(o) > 0"]).to_string()
    }
    fn list(r: &mut Rng) -> String {
        let mut out = "os".to_string();
        for _ in 0..r.below(3) {
            let w = when(r);
            out += &match r.below(3) {
                0 => format!(".filter(o => {w})"),
                1 => format!(".filter(x => {})", w.replace("o.", "x.").replace("(o)", "(x)")),
                _ => ".filter(({ v, d }) => v > 0 || d === 1)".into(),
            };
        }
        out
    }
    let value = |r: &mut Rng| {
        let l = list(r);
        match r.below(8) {
            0 => format!("{l}.length"),
            1 => format!("{l}.reduce((s, o) => s + {}, {})", r.pick(&["o.v", "1", "(o.d ?? 3)", "(o.on ? 1 : o.v)"]), r.pick(&["0", "a", "5"])),
            2 => format!("({l}.every(o => {}) ? 1 : 2)", when(r)),
            3 => format!("({l}.some(o => {}) ? 1 : 2)", when(r)),
            4 => format!("({l}.find(o => {}){} ?? 7)", when(r), r.pick(&["?.v", "?.d", "?.i?.v"])),
            5 => format!("(os.at({}){} ?? 8)", r.pick(&["0", "-1", "1", "-2", "a", "-a", "p.v"]), r.pick(&["?.v", "?.d", "?.i?.v"])),
            6 => format!("(os.at({}) === undefined ? 1 : 2)", r.pick(&["0", "-1", "a", "p.v - 1"])),
            _ => "s".into(),
        }
    };
    let step = |r: &mut Rng| {
        let mut all = vec![];
        for _ in 0..1 + r.below(2) {
            let w = when(r);
            all.push(match r.below(8) {
                0 => format!("if ({w}) s += o.v;"),
                1 => format!("if ({w}) return; s++;"),
                2 => format!("if ({w}) s = i;"),
                3 => format!("if ({w}) last = o;"),
                4 => format!("if (last === undefined || o.v > last.v) last = o; else if ({w}) s += 1;"),
                5 => format!("switch (o.v) {{ case 1: s = i; break; case 2: return; default: if ({w}) s = 2; }}"),
                6 => "s += i;".into(),
                _ => format!("const k = o.v; if ({w}) {{ s = k; }}"),
            });
        }
        // One name can only be declared once.
        if all.len() == 2 && all[0].contains("const k") && all[1].contains("const k") {
            all.pop();
        }
        all.join(" ")
    };
    let mut body = "  let s = 0;\n  let last: Q | undefined;\n".to_string();
    body += &match r.below(5) {
        0 => format!("  for (const o of os) {}\n", r.pick(&["s += o.v;", "if (o.on) s += 1;", "last = o;", "if (o.v > s) s = o.v; else last = o;"])),
        1 => "  for (let i = 0; i < os.length; i++) if (os[i].on) s = i;\n".into(),
        2 | 3 => format!("  os.forEach((o, i) => {{ {} }});\n", step(r)),
        _ => format!("  os.forEach({});\n", r.pick(&["({ v }) => s += v", "o => { last = o; }", "(o) => { if (o.d === undefined) return; s += o.d; }"])),
    };
    let (x, y) = (value(r), value(r));
    let claim = r.pick(&["r > -999", "r >= 0", "r !== 7", "r <= os.length", "r === os.filter(o => o.on).length", "r === os.filter(o => o.v > 0).reduce((s, o) => s + o.v, 0) || r !== 4", "r < 9", "r === 0 || os.length > 0"]);
    let (max, sum) = (format!("Math.max({x}, {y})"), format!("{x} + (last ? 1 : 0)"));
    let result = r.pick(&["(last?.v ?? 3)", "s", &max, &x, &y, &sum]);
    with_missing(name, "int", claim, &format!("{body}  return {result};\n"))
}

/// New lists, also from other functions.
fn mapped(r: &mut Rng, name: &str) -> String {
    let item = |r: &mut Rng, o: &str| {
        let plain = |r: &mut Rng| r.pick(&["o.v", "o.v + 1", "-o.v", "(o.d ?? 0)", "a", "(o.on ? 1 : o.v)", "o.v * 2", "opt(o.d)", "Math.max(o.v, a)", "(o.i?.v ?? 3)"]).to_string();
        let text = match r.below(4) {
            0 => "({ ...o, v: 1 })".to_string(),
            1 => format!("({{ v: {}, d: o.d, on: o.on }})", plain(r)),
            2 => format!("({{ v: {}, i: {{ v: {} }} }})", plain(r), plain(r)),
            _ => format!("({{ v: {} }})", plain(r)),
        };
        text.replace("o.", &format!("{o}.")).replace("...o", &format!("...{o}")).replace(&format!("{o}.o."), "o.")
    };
    let list = r.pick(&["os", "os", "os", "twice(os)", "filter", "filter"]);
    let one = item(r, "o");
    // These items may only have a `v`.
    let two = r.pick(&["({ ...o, v: 1 })", "({ v: o.v + 1 })", "({ v: -o.v, d: o.v })", "({ v: o.v > 0 ? 1 : a })", "({ v: Math.max(o.v, n) })"]);
    let first = match list {
        "os" => format!("  const xs = os.map(o => {one});\n"),
        "filter" => format!("  const xs = {};\n", r.pick(&["os.filter(o => o.v > 0)", "os.filter(o => o.on)", "os.filter(o => o.d !== undefined).filter(o => o.v !== a)", "os.filter(o => o.v > 0).map(o => ({ v: idiv(6, o.v) }))", "os.map(o => ({ v: idiv(6, o.v) })).filter(o => a > 0 && o.v > 0)", "os.map(o => ({ v: o.v + 1, d: o.d })).filter(o => o.d === undefined)"])),
        _ => "  const xs = twice(os);\n".into(),
    };
    let second = match r.below(6) {
        4 => format!("  const ys = xs.filter(o => {});\n", r.pick(&["o.v > 1", "o.v !== a", "a > 0 || o.v > 0"])),
        5 => "  const ys = xs.filter(o => o.v > 0).map(o => ({ v: idiv(9, o.v) }));\n".into(),
        0 => format!("  const ys = xs.map((o, n) => {two});\n"),
        1 => "  const ys = xs.map((o, n) => ({ v: n + o.v }));\n".into(),
        2 => "  const zs = xs.map(o => ({ v: o.v })); const ys = twice(zs);\n".into(),
        _ => "  const ys = xs;\n".into(),
    };
    let value = |r: &mut Rng| {
        let l = r.pick(&["xs", "ys", "ys", "os.map(x => ({ v: x.v + 1 }))"]);
        let named = !l.contains('(');
        match r.below(if named { 12 } else { 8 }) {
            5 => format!("({l}.map(x => idiv(4, x.v)).some(y => {} y > 0) ? 1 : 2)", r.pick(&["a > 0 ||", "a > 0 &&", ""])),
            6 => format!("{l}.map(x => idiv(4, x.v)).reduce((s, y) => s + ({} ? y : 1), 0)", r.pick(&["a > 0", "y > 0"])),
            7 => format!("{l}.map(x => idiv(4, x.v)).filter(y => p.v > 0 && y > 0).length"),
            0 => format!("{l}.reduce((s, x) => s + x.v, 0)"),
            1 => format!("({l}.every(x => x.v > {}) ? 1 : 2)", r.pick(&["0", "a", "1"])),
            2 => format!("({l}.some(x => x.v === {}) ? 1 : 2)", r.pick(&["0", "a", "p.v"])),
            3 => format!("{l}.filter(x => x.v > 0).length"),
            4 => format!("{l}.map(x => x.v).reduce((s, x) => s + x, a)"),
            8 => format!("({l}.length > 0 ? {l}[0].v : 9)"),
            9 => format!("({l}.at(-1)?.v ?? 8)"),
            10 => format!("({l}.find(x => x.v > 1)?.v ?? 7)"),
            _ => format!("({l}.length - os.length)"),
        }
    };
    let (x, y) = (value(r), value(r));
    let claim = r.pick(&["r > -999", "r >= 0", "r !== 2", "r <= os.length", "r === os.reduce((s, o) => s + o.v, 0) || r !== 3", "r < 9", "r === 0 || os.length > 0", "r === 9 || os.length > 0"]);
    let code = with_missing(name, "int", claim, &format!("{first}{second}  return {};\n", r.pick(&[&x, &format!("{x} + {y}")])));
    code + "function twice(xs: { v: int }[]): { v: int }[] { requires(xs.every(x => x.v > -99 && x.v < 99)); ensures(r => r.length === xs.length); ensures(r => !xs.every(x => x.v > 0) || r.every(x => x.v > 1)); return xs.map(x => ({ v: x.v + x.v })); }\n"
}

/// Lists that are written down or put together, parameters that change, and objects
/// that depend on a condition.
fn joined(r: &mut Rng, name: &str) -> String {
    let number = |r: &mut Rng| r.pick(&["a", "0", "1", "-1", "2", "-2", "p.v", "a - 1", "os.length", "-a", "os.length - 1"]).to_string();
    let item = |r: &mut Rng| r.pick(&["p", "{ v: a }", "{ v: 1, d: b }", "{ ...p, v: 2 }", "(a > 0 ? p : { v: 3 })", "(p.on ? { ...p, v: a } : p)", "(u && u.i ? { v: u.i.v, d: u.i.d } : { v: 0, d: p.d })"]).to_string();
    let list = |r: &mut Rng, xs: &str| match r.below(9) {
        0 => format!("{xs}.slice({})", number(r)),
        1 | 2 => format!("{xs}.slice({}, {})", number(r), number(r)),
        3 => format!("{xs}.concat(os)"),
        4 => format!("[{}, ...{xs}]", item(r)),
        5 => format!("[...{xs}, {}]", item(r)),
        6 => format!("[{}, {}]", item(r), item(r)),
        7 => format!("[...os, {}, ...{xs}]", item(r)),
        _ => format!("{xs}.concat({}, {xs})", item(r)),
    };
    let (one, two) = (list(r, "os"), list(r, "xs"));
    let change = r.pick(&["", "", "a = Math.max(a, 1);", "if (a < 0) a = -a;", "a += 1;", "p = { v: a, d: p.v };", "b ??= 4;", "if (b === undefined) b = a;", "u = null;", "if (!u) u = { c: a };", "a = Math.sign(a);", "p = a > 0 ? p : { v: 7 };"]);
    let after = r.pick(&["", "", "for (const o of os) { const zs = [...ys, o]; if (zs.length > 3) a = zs[zs.length - 1].v; }", "for (const o of os) { const zs = xs.map(x => ({ v: x.v + o.v })); if (zs.length > 0) a = zs[0].v; }"]);
    let value = |r: &mut Rng| {
        let l = r.pick(&["xs", "ys", "ys"]);
        match r.below(11) {
            0 => format!("{l}.length"),
            1 => format!("({l}.length > 0 ? {l}[0].v : 9)"),
            2 => format!("({l}.at(-1)?.v ?? 8)"),
            3 => format!("({l}.at({})?.d ?? 7)", number(r)),
            4 => format!("({l}.every(x => x.v > {}) ? 1 : 2)", number(r)),
            5 => format!("({l}.some((x, i) => x.v === i) ? 1 : 2)"),
            6 => format!("{l}.reduce((s, x) => {{ return s + x.v; }}, 0)"),
            7 => format!("{l}.findIndex(x => {{ return x.v === {}; }})", number(r)),
            8 => format!("{l}.filter((x, i) => i > 0 && x.v > 0).length"),
            9 => format!("({l}.find(x => x.v > 0)?.d ?? 6)"),
            _ => "a + (b ?? 0) + p.v + (u ? u.c : 5)".into(),
        }
    };
    let (x, y) = (value(r), value(r));
    let claim = r.pick(&["r > -999", "r >= 0", "r !== 2", "r <= os.length", "r === a || r === os.length || r > -99", "r < 9", "r === os.length + 1", "r >= os.length", "r !== 9 || a !== 0"]);
    with_missing(name, "int", claim, &format!("  {change}\n  const xs: Q[] = {one};\n  const ys: Q[] = {two};\n  {after}\n  return {};\n", r.pick(&[&x, &format!("{x} + {y}")])))
}

/// Questions about all items that look at the items beside them, and lists that are
/// made in loops which stop early.
fn shifted(r: &mut Rng, name: &str) -> String {
    let at = |r: &mut Rng| r.pick(&["i > 0 && os[i - 1].v", "i + 1 < os.length && os[i + 1].v", "os[os.length - 1 - i].v", "i > 1 && os[i - 2].v"]).to_string();
    let test = |r: &mut Rng| {
        let there = at(r);
        let op = r.pick(&["<=", "<", "===", "!=="]);
        format!("({there} {op} {})", r.pick(&["o.v", "a", "o.v + 1"]))
    };
    let list = |r: &mut Rng| r.pick(&["[o]", "[o, p]", "os.filter(x => x.v > 0)", "os.slice(0, 1)", "[p, ...os]"]).to_string();
    let body = match r.below(4) {
        0 => format!("  return os.{}((o, i) => {}) ? {} : 0;\n", r.pick(&["every", "some"]), test(r), r.pick(&["1", "a", "os.length"])),
        1 => format!("  return os.filter((o, i) => {}).length;\n", test(r)),
        2 => format!("  return os.findIndex((o, i) => {});\n", test(r)),
        _ => {
            let made = list(r);
            let leave = r.pick(&["break;", "return z.length;", "return z[0].v;"]);
            format!("  let t = 0;\n  for (const o of os) {{ const z = {made}; if (z.length > 0 && z[0].v {} a) {leave} t += {}; }}\n  return t;\n", r.pick(&[">", "<", "==="]), r.pick(&["1", "z.length"]))
        }
    };
    let claim = r.pick(&["r > -999", "r >= -1", "r >= 0", "r <= os.length", "r !== 2", "r === 0", "r === (os.every((o, i) => i === 0 || os[i - 1].v <= o.v) ? 1 : 0)"]);
    with_missing(name, "int", claim, &body)
}

#[test]
fn items_beside_others_agree_with_node() {
    values_agree_with_node("shifted", 68, shifted);
}

#[test]
fn proofs_about_items_beside_others_survive_execution() {
    soundness(1527, 40, shifted);
}

/// `do ... while`, and lists that are taken apart.
fn once_more(r: &mut Rng, name: &str) -> String {
    let first = r.pick(&["  if (os.length < 1) return 3;\n  let [x] = os; const y = x;\n", "  if (os.length < 2) return 3;\n  const [, y] = os; const x = y;\n", "  const x = p, y = p;\n", "  if (os.length < 2) return 3;\n  const [x, y] = os;\n"]);
    let step = |r: &mut Rng| r.pick(&["if (t < 50 && t > -50) t += x.v;", "if (t > 0) t -= 1;", "if (y.v > t) t++;", "if (k === 1) return t;", "if (os.length > k + 1 && k >= 0) t = os[k].v;", "for (const o of os) { if (o.v > 2) break; t++; }", "{ const z = t + 1; t = z; }", "t = Math.max(...[t, y.v], a);", "if (y.d !== undefined) { t = y.d; } else { t = 0; }"]).to_string();
    let steps = if r.below(3) == 0 { format!("{} {}", step(r), step(r)) } else { step(r) };
    let on = r.pick(&["k > 0", "k > 0 && t < 5", "t < 3 && k > 0", "k > 2"]);
    let keep = r.pick(&["true", "true", "true", "t >= 0", "t >= a"]);
    let body = format!("{first}  let t = {}; let k = {};\n  do {{ invariant(() => k <= 3 && t >= -20 && t <= 20 && ({keep})); decreases(() => k + 1); k--; {steps} t = Math.max(-20, Math.min(t, 20)); }} while ({on});\n  return t;\n", r.pick(&["0", "a", "x.v"]), r.pick(&["3", "0", "1", "2"]));
    let claim = r.pick(&["r > -999", "r > -99", "r <= 20", "r >= -20", "r >= 0", "r !== 2", "r === a", "r < 9", "r <= os.length", "r >= a || r === 3"]);
    with_missing(name, "int", claim, &body)
}

#[test]
fn loops_that_run_once_agree_with_node() {
    values_agree_with_node("once_more", 69, once_more);
}

#[test]
fn proofs_about_loops_that_run_once_survive_execution() {
    soundness(1528, 40, once_more);
}

/// Questions about one list for each item of another, or of the same one, and the
/// largest item.
fn nested(r: &mut Rng, name: &str) -> String {
    let lists = "const xs = os.filter(o => o.v > 0); const ys = os.map(o => o.v); const zs = [a, p.v]; const sy = new Set(ys); const sz = new Set(zs);";
    fn inner(r: &mut Rng) -> String {
        let list = r.pick(&["xs", "os"]);
        let some = r.pick(&["some", "every"]);
        match r.below(4) {
            3 => format!("{}.has({})", r.pick(&["sy", "sz"]), r.pick(&["x.v", "a", "x.v + 1", "i"])),
            0 => format!("{}.includes({})", r.pick(&["ys", "zs"]), r.pick(&["x.v", "a", "x.v + 1", "i"])),
            1 => format!("{}.{some}(y => y {} x.v)", r.pick(&["ys", "zs"]), r.pick(&["<", "===", "!==", ">="])),
            _ => format!("{list}.{some}((y, j) => {})", r.pick(&["y.v === x.v", "j <= i", "y.v > a || y.v < x.v", "i === j || y.v !== x.v", "y.d === x.d", "i > 0 && os[i - 1].v > x.v", "i > 0 && os[i - 1].v === y.v"])),
        }
    }
    let outer = |r: &mut Rng| {
        let list = r.pick(&["xs", "os"]);
        let test = match r.below(3) {
            0 => format!("!{}", inner(r)),
            1 => format!("x.v > 0 && {}", inner(r)),
            _ => inner(r),
        };
        match r.below(4) {
            0 => format!("{list}.filter((x, i) => {test}).length"),
            1 => format!("{list}.findIndex((x, i) => {test})"),
            _ => format!("({list}.{}((x, i) => {test}) ? 1 : 0)", r.pick(&["every", "some"])),
        }
    };
    let most = |r: &mut Rng| {
        let f = r.pick(&["max", "min"]);
        let (list, item) = r.pick(&["ys x", "os x.v", "xs x.v*2", "os (x.d??3)", "os idiv(8,x.v)"]).split_once(' ').expect("both");
        let both = if r.below(2) == 0 { format!("m, {item}") } else { format!("{item}, m") };
        format!("{list}.reduce((m, x) => Math.{f}({both}), {})", r.pick(&["0", "a", "-5", "p.v"]))
    };
    // Items that are taken if something holds for a list.
    if r.below(3) == 0 {
        let test = inner(r);
        let made = match r.below(4) {
            0 => format!("const ts = os.filter((x, i) => {test}).map(x => x.v);"),
            1 => format!("const ts: int[] = []; os.forEach((x, i) => {{ if ({test}) ts.push(x.v); }});"),
            2 => format!("const ts: int[] = []; os.forEach((x, i) => {{ if ({test}) return; ts.push(x.v); }});"),
            _ => format!("const ts = os.filter((x, i) => !({test}) && x.v !== a).map(x => x.v);"),
        };
        let value = r.pick(&["ts.length", "ts.includes(a) ? 1 : 0", "ts.every(t => ys.includes(t)) ? 1 : 0", "ts.some(t => zs.includes(t)) ? 1 : 0", "ts.indexOf(p.v)"]);
        let claim = r.pick(&["r >= -1", "r >= 0", "r <= os.length", "r !== 0", "r < os.length", "r === 0", "r === 1", "os.some(o => o.v === a) || r !== 1"]);
        return with_missing(name, "int", claim, &format!("  {lists}\n  {made}\n  return {value};\n"));
    }
    // Two of them could lead to each other without end.
    let value = match r.below(5) {
        0 | 1 => outer(r),
        2 => format!("{} + {}", outer(r), outer(r)),
        3 => format!("Math.max({}, {})", outer(r), most(r)),
        _ => most(r),
    };
    let claim = r.pick(&["r > -999", "r >= -1", "r >= 0", "r !== 0", "r <= os.length", "os.every(o => o.v <= r)", "os.every(o => o.v >= r)", "os.some(o => o.v === r)", "r === a || os.length > 0", "r === (os.every(x => os.some(y => y.v === x.v)) ? 1 : 0)"]);
    with_missing(name, "int", claim, &format!("  {lists}\n  return {value};\n"))
}

#[test]
fn questions_in_questions_agree_with_node() {
    values_agree_with_node("nested", 70, nested);
}

#[test]
fn proofs_about_questions_in_questions_survive_execution() {
    soundness(1529, 10, nested);
}

/// Functions inside of a function, and small bodies for the methods of lists.
fn within(r: &mut Rng, name: &str) -> String {
    fn number(r: &mut Rng) -> String {
        r.pick(&["x", "x", "k", "a", "2", "p.v", "(p.d ?? 1)", "os.length"]).to_string()
    }
    fn body(r: &mut Rng) -> String {
        let value = |r: &mut Rng| match r.below(4) {
            0 => format!("{} + {}", number(r), number(r)),
            1 => format!("Math.max({}, {})", number(r), number(r)),
            2 => format!("{} - x", number(r)),
            _ => number(r),
        };
        match r.below(5) {
            0 => format!("{{ if (x > {}) return {}; return {}; }}", number(r), value(r), value(r)),
            1 => format!("{{ const a = {}; return a > 0 ? a : {}; }}", value(r).replace('a', "p.v").replace("Mp.vth.mp.vx", "Math.max"), number(r)),
            2 => format!("{{ if (x === {}) {{ const x = {}; return x; }} else if (k > 1) {{ return {}; }} return x; }}", number(r), number(r).replace('x', "k"), value(r)),
            3 => format!("os.{}(o => o.v {} x) ? {} : {}", r.pick(&["some", "every"]), r.pick(&["<", "===", ">="]), number(r), number(r)),
            _ => value(r),
        }
    }
    let f = body(r);
    let looks = f.starts_with("os.");
    let f = match (r.below(2), f.starts_with('{')) {
        (0, true) => format!("function f(x: int): int {f}"),
        (0, false) => format!("function f(x: int) {{ return {f}; }}"),
        _ => format!("const f = (x: int) => {f};"),
    };
    let g = r.pick(&["const g = (x: int, y: int) => x > y ? x : f(y);", "const g = (y: int, x: int): int => { const z = f(x); return y > z ? z : y; };", "function g({ v, d }: { v: int; d?: int }, x: int) { return d === undefined ? f(x) : v; }", "const g = (q: Q, x: int) => q.d ?? f(x);", "const g = (x: int, f: int) => x + f + k;", "const g = (x: int, y: int) => ({ v: f(x), d: y });", "const g = (x: int, y: int) => x > y ? undefined : f(x);"]);
    let (first, field) = if g.contains("d?: int") || g.contains("q: Q") { ("p", "") } else if g.contains("({ v: f") { ("a", ".v") } else if g.contains("undefined : f") { ("a", " ?? 7") } else { ("a", "") };
    let call = |r: &mut Rng| match r.below(if looks { 4 } else { 7 }) {
        0 => format!("f({})", r.pick(&["a", "k", "p.v", "3"])),
        1 => format!("f(f({}))", if looks { "1" } else { "a" }).replace(if looks { "f(f(1))" } else { "" }, if looks { "f(1)" } else { "" }),
        2 | 3 => format!("(g({first}, {}){field})", r.pick(&["k", "2", "a"])),
        4 => format!("os.filter(o => f(o.v) > {}).length", r.pick(&["0", "a"])),
        5 => "xs.filter(o => { const y = f(o); if (y > 2) return false; return y !== o; }).length".into(),
        _ => format!("(xs.map(f)[{}] ?? 9)", r.pick(&["0", "1"])),
    };
    let (one, two) = (call(r), call(r));
    let change = r.pick(&["", "k = 2;", "k += a;", "for (const o of os) { if (o.v > k) k = o.v; }", "if (b !== undefined) { k = b; }"]);
    let claim = r.pick(&["r > -999", "r > -99", "r >= 0", "r !== 0", "r === a", "r < 40", "r >= a", "r === p.v + a", "r <= os.length"]);
    let first = if one.contains("?? 9") || two.contains("?? 9") { "  if (os.length < 2) return 0;\n" } else { "" };
    let (one, two) = (one.replace(" ?? 9", ""), two.replace(" ?? 9", ""));
    // A new list needs a name.
    let (one, two) = (one.replace("xs.map(f)", "ys"), two.replace("xs.map(f)", "ys"));
    let ys = if one.contains("ys[") || two.contains("ys[") { " const ys = xs.map(f);" } else { "" };
    with_missing(name, "int", claim, &format!("{first}  const xs = os.map(o => o.v); let k = {};\n  {f}\n  {g}\n {ys} const one = {one};\n  {change}\n  return one + {two};\n", r.pick(&["0", "1", "a"])))
}

#[test]
fn functions_in_functions_agree_with_node() {
    values_agree_with_node("within", 71, within);
}

#[test]
fn proofs_about_functions_in_functions_survive_execution() {
    soundness(1530, 60, within);
}

/// Tuples: made, taken apart, changed, in lists and from small functions.
fn paired(r: &mut Rng, name: &str) -> String {
    fn number(r: &mut Rng) -> String {
        r.pick(&["a", "2", "p.v", "t[0]", "t[1]", "q[0]", "(q[1] ?? 3)", "t.length", "(p.d ?? 1)", "x", "y"]).to_string()
    }
    fn pair(r: &mut Rng) -> String {
        match r.below(6) {
            0 => "mk(a)".into(),
            1 => format!("mk({})", number(r)),
            2 => "t".into(),
            3 => format!("({} > {} ? [{}, {}] : t)", number(r), number(r), number(r), number(r)),
            _ => format!("[{}, {}]", number(r), number(r)),
        }
    }
    let list = r.pick(&["os.map(o => [o.v, a])", "os.map((o, i) => { if (o.v > 0) return [i, o.v]; return [o.v, i]; })", "os.filter(o => o.v > 0).map((o): [int, int] => [1, o.v])", "[t, [1, 2], t]"]);
    let ask = |r: &mut Rng| r.pick(&["all.filter(([v, w]) => v > w).length", "(all.some(e => e[0] === t[1]) ? 1 : 0)", "all.reduce((m, [v]) => m + v, 0)", "(all.every(([, w], i) => w >= i) ? 5 : 6)", "all.findIndex(e => e[1] > e[0])", "more", "more"]).to_string();
    let step = r.pick(&["for (const [v, w] of all) { if (v > w) more += 1; }", "all.forEach(([v]) => { more = v; });", "if (all.length > 1) { const [[v], last] = [all[0], all[1]]; more = v; }", "if (all.length > 0) { const [v, w] = all[0]; more = v - w; }", "if (all.length > 0) { more = all[0][1]; }"]);
    // Lists cannot be taken apart where they are written.
    let step = if step.contains("[[v]") { "if (all.length > 1) { const [v] = all[1]; more = v; }" } else { step };
    let claim = r.pick(&["r > -999", "r > -99", "r >= 0", "r !== 0", "r === a", "r < 60", "r >= a", "r === p.v + a", "r <= os.length"]);
    let (first, second, third) = (pair(r).replace("t[", "s["), pair(r), pair(r));
    let (one, two) = (number(r), ask(r));
    with_missing(name, "int", claim, &format!("  const mk = (z: int): [int, int] => z > 1 ? [z, 1] : [2, z];\n  const s: [int, int] = [a, p.v]; const q: [int, int | undefined] = [p.v, b]; let more = 0; const x = 1, y = p.v;\n  let t: [int, int] = s; t = {}; t = {second};\n  const all: [int, int][] = {list};\n  {step}\n  t = {third};\n  return {one} + {two};\n", first.replace("t.length", "2").replace(": t)", ": s)")))
}

#[test]
fn tuples_agree_with_node() {
    values_agree_with_node("paired", 72, paired);
}

#[test]
fn proofs_about_tuples_survive_execution() {
    soundness(1531, 40, paired);
}

/// Unions that a field tells apart: made, changed, in lists, given to functions.
fn told_apart(r: &mut Rng, name: &str) -> String {
    const S: &str = "{ kind: \"a\"; x: int; z: int } | { kind: \"b\"; y: Q; z: int } | { kind: \"c\" | \"e\"; x: int; z: int }";
    fn number(r: &mut Rng) -> String {
        r.pick(&["a", "p.v", "2", "s.z", "read(s)", "read(t)", "(s.kind === \"a\" ? s.x : 3)", "(t.kind === \"b\" ? t.y.v : t.x)", "(e.ok ? e.v : e.d)", "(e.ok && e.v > 0 ? e.v : 1)"]).to_string()
    }
    fn one(r: &mut Rng) -> String {
        let v = |r: &mut Rng| r.pick(&["a", "p.v", "1", "a - p.v"]);
        match r.below(3) {
            0 => format!("{{ kind: \"{}\", x: {}, z: {} }}", r.pick(&["a", "c", "e"]), v(r), v(r)),
            1 => format!("{{ kind: \"b\", y: p, z: {} }}", v(r)),
            _ => format!("({} > {} ? {{ kind: \"a\", x: {}, z: 1 }} : {{ kind: \"b\", y: p, z: {} }})", v(r), v(r), v(r), v(r)),
        }
    }
    let list = r.pick(&["os.map((o): S => o.v > 0 ? { kind: \"a\", x: o.v, z: a } : { kind: \"b\", y: o, z: o.v })", "[s, t, s]", "os.map((o, i): S => { if (i > 1) return { kind: \"e\", x: i, z: o.v }; return { kind: \"b\", y: o, z: i }; })"]).replace(": S", &format!(": {S}"));
    let ask = r.pick(&["all.filter(q => q.kind === \"b\" && q.y.v > 0).length", "all.filter(q => q.kind !== \"b\").reduce((m, q) => m + (q.kind === \"b\" ? 0 : q.x), 0)", "(all.every(q => q.kind === \"b\" || q.x > q.z) ? 1 : 2)", "all.reduce((m, q) => m + (q.kind === \"a\" ? q.x : 1), 0)", "more"]);
    let step = r.pick(&["for (const q of all) { if (q.kind === \"b\") { more = q.y.v; } else { more = q.x; } }", "for (const q of all) { switch (q.kind) { case \"a\": more += 1; break; case \"b\": more = q.z; break; default: more = q.x; } if (more > 9) more = 0; }", "if (t.kind !== \"b\") { more = t.x; } else { const { v } = t.y; more = v; }", "const first = all.find(q => q.kind === \"c\"); if (first && first.kind === \"c\") { more = first.x; }"]);
    let claim = r.pick(&["r > -999", "r > -99", "r >= 0", "r !== 0", "r === a", "r < 60", "r >= a", "r === p.v + a", "r <= os.length"]);
    let (first, second, third) = (one(r), one(r), one(r));
    let (x, y) = (number(r), number(r));
    with_missing(name, "int", claim, &format!("  const read = (q: {S}) => q.kind === \"b\" ? q.y.v : q.x + q.z;\n  const s: {S} = {first}; let more = 0;\n  let t: {S} = s; t = {second};\n  const e: {{ ok: true; v: int }} | {{ ok: false; d: int }} = a > p.v ? {{ ok: true, v: a }} : {{ ok: false, d: p.v }};\n  const all: ({S})[] = {list};\n  {step}\n  if (more > a) t = {third};\n  return {x} + {y} + {ask};\n"))
}

#[test]
fn unions_agree_with_node() {
    values_agree_with_node("told_apart", 73, told_apart);
}

#[test]
fn proofs_about_unions_survive_execution() {
    soundness(1532, 25, told_apart);
}

/// How long texts are.
fn measured(r: &mut Rng, name: &str) -> String {
    fn number(r: &mut Rng, depth: usize) -> String {
        if depth == 0 || r.below(3) == 0 {
            return r.pick(&["s.length", "t.length", "a", "xs.length", "\"ab\".length", "k.length", "(s === t ? s : \"b\").length", "(xs.at(0) ?? \"\").length", "(xs.at(1)?.length ?? 7)", "K.length"]).to_string();
        }
        let d = depth - 1;
        match r.below(6) {
            0 => format!("({} + {})", number(r, d), number(r, d)),
            1 => format!("({} - {})", number(r, d), number(r, d)),
            2 => format!("({} ? {} : {})", test(r, d), number(r, d), number(r, d)),
            3 => format!("Math.max({}, {})", number(r, d), number(r, d)),
            4 => format!("xs.filter(x => x.length {} a).length", r.pick(&[">", "<=", "==="])),
            _ => format!("xs.reduce((m, x) => {}, 0)", r.pick(&["m + x.length", "Math.max(m, x.length)", "m + (x === s ? x.length : 1)"])),
        }
    }
    fn test(r: &mut Rng, depth: usize) -> String {
        match r.below(6) {
            0 => r.pick(&["s === t", "s === \"\"", "t !== \"ab\"", "k === \"b\"", "!s", "s === k"]).to_string(),
            1 => "xs.every(x => x.length > 0)".to_string(),
            2 => "xs.some(x => x.length === s.length && x !== s)".to_string(),
            _ => format!("{} {} {}", number(r, depth), r.pick(&["<", "<=", "===", "!=="]), number(r, depth)),
        }
    }
    let claim = r.pick(&["r >= 0", "r > 0", "r !== 1", "r >= s.length", "r <= 20", "s.length > 0 || r === 0", "s === \"\" || r > 0", "r === t.length || r < 9", "s !== t || r >= 0"]);
    format!("{}export function {name}(s: string, t: string, a: int, xs: string[], k: \"b\" | \"cde\"): int {{\n  requires(a > -9 && a < 9 && xs.length < 5 && s.length < 9 && t.length < 9 && xs.every(x => x.length < 9));\n  ensures(r => {claim});\n  if ({}) return {};\n  return {};\n}}\n", if name == "f" || name == "f0" { "const K = \"é😀\";\n" } else { "" }, test(r, 1), number(r, 1), number(r, 2))
}

/// For functions with the parameters of [`measured`].
fn texts_agree_with_node(file: &str, seed: u64, make: fn(&mut Rng, &str) -> String) {
    let mut r = Rng(seed);
    let mut src = head("./proofonce.ts");
    (0..300).for_each(|n| src += &make(&mut r, &format!("f{n}")));
    let mut p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    p.funcs.iter_mut().for_each(|f| f.ensures.clear());
    let (mut calls, mut want) = (String::new(), vec![]);
    for i in 0..p.funcs.len() {
        let f = &p.funcs[i];
        for args in interp::samples(&p, i, 40) {
            let Ok(v) = interp::run(&p, i, &args, 10) else { continue };
            let of = |name: &str| args[f.params.iter().position(|&v| f.vars[v].name == name).unwrap_or_else(|| panic!("{name}"))];
            let text = |v: i128| format!("{:?}", interp::content(&p, v).expect("short"));
            let xs = items(of("xs.length"), |n| text(interp::item(of("xs[]"), n)));
            writeln!(calls, "[{}, {}, {}, {}, {xs}, {}],", f.name, text(of("s")), text(of("t")), of("a"), text(of("k"))).unwrap();
            want.push(match f.results[0].1 {
                Ty::Text(_) => text(v[0]),
                _ => v[0].to_string(),
            });
        }
    }
    let got = node(file, &src, &format!("console.log(([{calls}] as any[]).map(([f, ...x]) => {{ const v = f(...x); return typeof v === \"string\" ? JSON.stringify(v) : String(v + 0); }}).join(\"\\n\"));"));
    let lines: Vec<_> = calls.lines().collect();
    assert_eq!(got.len(), want.len());
    for (k, (want, got)) in want.iter().zip(&got).enumerate() {
        assert_eq!(want, got, "{}\n{src}", lines[k]);
    }
    assert!(want.len() > 3_000, "{}", want.len());
}

#[test]
fn lengths_of_texts_agree_with_node() {
    texts_agree_with_node("measured_texts", 83, measured);
}

#[test]
fn joined_texts_agree_with_node() {
    texts_agree_with_node("joined_texts", 89, put_together);
}

#[test]
fn proofs_about_joined_texts_survive_execution() {
    soundness(1933, 60, put_together);
}

#[test]
fn parts_of_texts_agree_with_node() {
    texts_agree_with_node("parts_of_texts", 97, looked_into);
}

#[test]
fn proofs_about_parts_of_texts_survive_execution() {
    soundness(2133, 60, looked_into);
}

#[test]
fn letters_of_texts_agree_with_node() {
    texts_agree_with_node("letters_of_texts", 101, with_letters);
}

#[test]
fn proofs_about_letters_of_texts_survive_execution() {
    soundness(2233, 60, with_letters);
}

/// `s[i]`, `trim()` and the like.
fn with_letters(r: &mut Rng, name: &str) -> String {
    fn text(r: &mut Rng, depth: usize) -> String {
        if depth == 0 || r.below(5) == 0 {
            return r.pick(&["s", "t", "k", "\" a \"", "\"Ab\"", "\"\"", "\"b\"", "\"é😀 \"", "`${a}`", "(xs.at(0) ?? \" b\")"]).to_string();
        }
        let d = depth - 1;
        match r.below(11) {
            9 => format!("{}.{}({}, {})", text(r, d), r.pick(&["replace", "replaceAll", "replaceAll"]), r.pick(&["\"a\"", "\" \"", "\"b\"", "\"😀\"", "\"ab\"", "\"aa\""]), r.pick(&["\"\"", "\"x\"", "\"ab\"", "\"b\"", "\" a \""])),
            10 => format!("{}.repeat({})", text(r, d), r.pick(&["0", "1", "2", "3", "Math.abs(a)", "Math.max(0, a - 6)"])),
            7 => format!("{}.{}({})", text(r, d), r.pick(&["slice", "substring"]), r.pick(&["", "1", "-1", "2", "a", "s.length", "-3", "s.indexOf(\"a\")", "t.indexOf(\" \") + 1"])),
            8 => format!("{}.{}({}, {})", text(r, d), r.pick(&["slice", "substring"]), r.pick(&["0", "0", "1", "-2", "a", "-9"]), r.pick(&["1", "2", "-1", "a", "s.length", "99", "a + 1"])),
            6 => format!("{}.{}({}, {})", text(r, d), r.pick(&["padStart", "padEnd"]), r.pick(&["2", "3", "a", "s.length", "s.length + 1"]), r.pick(&["\"0\"", "\" \"", "\"ab\""])),
            0 | 1 => format!("{}.{}()", text(r, d), r.pick(&["trim", "trimStart", "trimEnd", "toUpperCase", "toLowerCase"])),
            2 => format!("{}.charAt({})", text(r, d), r.pick(&["0", "1", "a", "s.length - 1"])),
            3 => format!("({} + {})", text(r, d), text(r, d)),
            4 => { let i = r.pick(&["0", "1", "a"]); let w = r.pick(&["s", "t", "k", "\"xyz\""]); format!("({i} >= 0 && {i} < {w}.length ? {w}[{i}] : \"-\")") }
            _ => format!("(a > 0 ? {} : {})", text(r, d), text(r, d)),
        }
    }
    fn ask(r: &mut Rng) -> String {
        match r.below(5) {
            0 => format!("{} === {}", text(r, 1), text(r, 1)),
            1 if r.below(2) == 0 => format!("{}.indexOf({}) {} {}", text(r, 1), r.pick(&["\"a\"", "t", "\"b \"", "\"\"", "s.slice(1, 2)"]), r.pick(&["<", ">=", "==="]), r.pick(&["0", "-1", "1", "a", "s.length"])),
            1 => format!("{}.length {} {}", text(r, 1), r.pick(&["<", ">=", "==="]), r.pick(&["1", "2", "s.length"])),
            2 => format!("xs.{}(x => x.{}() {} {})", r.pick(&["every", "some"]), r.pick(&["trim", "toLowerCase"]), r.pick(&["===", "!=="]), r.pick(&["x", "s", "\"b\""])),
            _ => format!("{}.{}({})", text(r, 1), r.pick(&["startsWith", "endsWith", "includes"]), r.pick(&["\"a\"", "\" \"", "s", "\"A\"", "\"b\"", "s.charAt(0)", "t.trim()"])),
        }
    }
    let given = if r.below(2) == 0 { format!("  requires({});\n", ask(r)) } else { String::new() };
    let claim = match r.below(3) {
        0 => r.pick(&["r === s.slice(0, r.length)", "r.length <= s.length + t.length + 9", "r.length < 2", "r !== \"\"", "r === r.trim()", "r === s", "r.length >= 1", "r === r.toLowerCase()", "s.includes(r)", "!r.startsWith(\" \")"]).to_string(),
        1 => format!("r === {}", text(r, 2)),
        _ => format!("r !== \"a\" || {}", ask(r)),
    };
    let body = match r.below(3) {
        0 => format!("  if ({}) return {};\n  return {};\n", ask(r), text(r, 2), text(r, 1)),
        1 => format!("  let out = \"\";\n  for (let i = 0; i < s.length; i++) {{ if (s[i] {} {}) out = s[i]; }}\n  return out;\n", r.pick(&["===", "!=="]), r.pick(&["\"a\"", "t", "\" \""])),
        _ => format!("  const w = {};\n  return w.{}();\n", text(r, 2), r.pick(&["trim", "trimEnd", "toUpperCase"])),
    };
    format!("export function {name}(s: string, t: string, a: int, xs: string[], k: \"b\" | \" A\"): string {{\n  requires(a > -9 && a < 9 && xs.length < 5 && s.length < 9 && t.length < 9 && xs.every(x => x.length < 9));\n{given}  ensures(r => {claim});\n{body}}}\n")
}

/// Questions about what is in a text, with letters that JavaScript counts as two.
fn looked_into(r: &mut Rng, name: &str) -> String {
    let part = |r: &mut Rng| r.pick(&["\"a\"", "\"ab\"", "\"b\"", "\"\"", "\"é😀\"", "\"😀\"", "\"5\"", "\"-\"", "s", "t", "k", "`${a}`", "\"aa\"", "\"ba\""]);
    let whole = |r: &mut Rng| match r.below(5) {
        0 | 1 => r.pick(&["s", "t", "k", "\"abba\"", "\"é😀\"", "(xs.at(0) ?? \"b\")"]).to_string(),
        2 => format!("({} + {})", part(r), part(r)),
        3 => format!("`{}${{{}}}{}`", r.pick(&["", "a", "-"]), part(r), r.pick(&["", "b", "5"])),
        _ => format!("(a > 0 ? {} + \"b\" : {})", part(r), part(r)),
    };
    let ask = |r: &mut Rng| match r.below(8) {
        7 => format!("[\"a\", \"ab\", \"é😀\"].{}((p, i) => {}.{}(p){})", r.pick(&["some", "every"]), whole(r), r.pick(&["startsWith", "endsWith", "includes"]), r.pick(&["", " && i !== 1", " || xs.includes(p)", " !== (p === t)"])),
        0 => format!("xs.{}(x => x.{}({}))", r.pick(&["every", "some"]), r.pick(&["startsWith", "endsWith", "includes"]), r.pick(&["\"a\"", "s", "\"ab\""])),
        1 => format!("{} === {}", whole(r), part(r)),
        2 => format!("{}.length > {}", whole(r), r.pick(&["0", "1", "2", "s.length"])),
        _ => format!("{}.{}({})", whole(r), r.pick(&["startsWith", "endsWith", "includes"]), part(r)),
    };
    let given = if r.below(2) == 0 { format!("  requires({});\n", ask(r)) } else { String::new() };
    let claim = match r.below(4) {
        0 => format!("!r || {}", ask(r)),
        1 => format!("r || !{}", format!("({})", ask(r))),
        2 => format!("r === ({})", ask(r)),
        _ => r.pick(&["r", "!r"]).to_string(),
    };
    let body = match r.below(4) {
        0 => format!("  if ({}) return {};\n  return {};\n", ask(r), ask(r), ask(r)),
        1 => format!("  const w = {};\n  return w.{}({}) {} {};\n", whole(r), r.pick(&["startsWith", "endsWith", "includes"]), part(r), r.pick(&["&&", "||"]), ask(r)),
        2 => format!("  let w = s;\n  if ({}) w = {};\n  return w.{}({});\n", ask(r), whole(r), r.pick(&["startsWith", "endsWith", "includes"]), part(r)),
        _ => format!("  return {};\n", ask(r)),
    };
    format!("export function {name}(s: string, t: string, a: int, xs: string[], k: \"b\" | \"abb\"): boolean {{\n  requires(a > -9 && a < 9 && xs.length < 5 && s.length < 9 && t.length < 9 && xs.every(x => x.length < 9));\n{given}  ensures(r => {claim});\n{body}}}\n")
}

/// Texts put together, often to one that is written in the program too.
fn put_together(r: &mut Rng, name: &str) -> String {
    fn text(r: &mut Rng, depth: usize) -> String {
        if depth == 0 || r.below(4) == 0 {
            return r.pick(&["s", "t", "k", "\"a\"", "\"b\"", "\"\"", "`${a}`", "(xs.at(0) ?? \"b\")", "K", "\"5\"", "String(a)", "`${a > 0}`", "String(s === t)", "(a + 1).toString()", "[\"a\", \"ab\", \"5\"][Math.abs(a) % 3]", "([\"a\", \"ab\"].includes(s) ? \"b\" : t)"]).to_string();
        }
        let d = depth - 1;
        match r.below(7) {
            0 => format!("({} + {})", text(r, d), text(r, d)),
            1 => format!("`{}${{{}}}{}`", r.pick(&["", "a", "-"]), text(r, d), r.pick(&["", "b", "5"])),
            2 => format!("`${{{}}}${{{}}}`", r.pick(&["a", "a + 1", "s.length", "-a"]), text(r, d)),
            3 => format!("({} ? {} : {})", test(r, d), text(r, d), text(r, d)),
            4 => format!("({} + {})", text(r, d), r.pick(&["a", "5", "xs.length"])),
            5 => format!("({} + (a + 1))", text(r, d)),
            _ => format!("(xs.map(x => x + {}).length + {})", r.pick(&["\"b\"", "a", "x"]), text(r, d)).replace("xs.map(x => x + \"b\").length", "xs.length").replace("xs.map(x => x + a).length", "a").replace("xs.map(x => x + x).length", "s.length"),
        }
    }
    fn test(r: &mut Rng, depth: usize) -> String {
        match r.below(4) {
            0 => format!("{}.length {} {}", text(r, depth), r.pick(&["<", ">=", "==="]), r.pick(&["a", "2", "s.length"])),
            1 => format!("xs.{}(x => x + {} === {})", r.pick(&["every", "some"]), r.pick(&["\"b\"", "s", "a"]), r.pick(&["\"ab\"", "t", "x", "\"b\""])),
            _ => format!("{} {} {}", text(r, depth), r.pick(&["===", "!=="]), text(r, depth)),
        }
    }
    let claim = r.pick(&["r !== \"ab\"", "r === s", "r.length >= s.length", "r !== \"\"", "r === s + t", "r === \"5\" || r.length < 40", "r !== \"-5\"", "r.length > 0", "r.length < 60", "r !== `${a}`", "r === t + \"b\" || r !== \"b\""]);
    let loops = r.pick(&["", "", "  for (const x of xs) { out += x; }\n", "  for (const x of xs) { if (x === \"a\") out = out + \"b\"; }\n"]);
    format!("{}export function {name}(s: string, t: string, a: int, xs: string[], k: \"b\" | \"cde\"): string {{\n  requires(a > -9 && a < 9 && xs.length < 5 && s.length < 9 && t.length < 9 && xs.every(x => x.length < 9));\n  ensures(r => {claim});\n  if ({}) return {};\n  let out: string = {};\n{loops}  return out;\n}}\n", if name == "f" || name == "f0" { "const K = \"é😀\";\n" } else { "" }, test(r, 1), text(r, 1), text(r, 2))
}

#[test]
fn proofs_about_lengths_of_texts_survive_execution() {
    soundness(1833, 60, measured);
}

/// `split` and `join`.
fn apart(r: &mut Rng, name: &str) -> String {
    const BETWEEN: [&str; 6] = ["\"a\"", "\" \"", "\"aa\"", "\"ab\"", "\"😀\"", "\"b\""];
    let text = |r: &mut Rng| r.pick(&["s", "(s + t)", "(s + \"a\" + t)", "k", "\"a aab\"", "s.trim()", "s.replaceAll(\"b\", \"a\")", "xs.join(\"a\")", "t.repeat(2)", "s.slice(1)"]);
    let (one, two) = (text(r), text(r));
    let (p, q) = (r.pick(&BETWEEN), r.pick(&BETWEEN));
    let start = format!("  const p = {one}.split({p});\n");
    let form = r.below(9);
    let body = match form {
        0 => format!("{start}  return p.join({q});\n"),
        1 => format!("{start}  return p[0]! + String(p.length);\n"),
        2 => format!("{start}  return p.length > 1 ? p[1]! : {two};\n"),
        3 => format!("{start}  const w = p.map(x => x + \"b\");\n  return w.join({q});\n"),
        4 => format!("{start}  const w = p.filter(x => x !== \"\");\n  return w.join({q});\n"),
        5 => format!("{start}  return p[p.length - 1]!;\n"),
        6 => format!("  let n = 0;\n  for (const x of {one}.split({p})) {{ if (x.includes({q})) n = n + 1; }}\n  return String(n);\n"),
        7 => format!("  const w = [s, {two}, t];\n  return w.join({q});\n"),
        _ => format!("  return xs.join({p}) + {one}.split({q}).join({});\n", r.pick(&["\"\"", "\"x\"", "\"aa\"", "\"a\""])),
    };
    // Half of them are about this code, and often true.
    let fits = match form {
        0 => format!("r === {one}.replaceAll({p}, {q})"),
        1 => "r.length >= 1".to_string(),
        2 => format!("!{one}.includes({p}) || !r.includes({p})"),
        3 => format!("r.endsWith(\"b\") || r.includes({p})"),
        4 => format!("r.length <= {one}.length || !{one}.includes({p})"),
        5 => format!("{one}.endsWith(r) && !r.includes({p})"),
        6 => "r !== \"\" && r !== \"-1\"".to_string(),
        7 => "r.startsWith(s) && r.endsWith(t) && r.length > s.length + t.length".to_string(),
        _ => "xs.length === 0 || r.startsWith(xs[0]!)".to_string(),
    };
    let claim = match r.below(8) {
        4.. => fits,
        0 => format!("r === {}", r.pick(&["s", "s.replaceAll(\"a\", \"\")", "s.replaceAll(\"ab\", \"b\")", "xs.join(\"b\")", "\"\"", "s + \"a\" + t"])),
        1 => format!("{}r.includes({})", r.pick(&["", "!"]), r.pick(&BETWEEN)),
        2 => r.pick(&["s.startsWith(r)", "s.endsWith(r)", "s.includes(r)", "r.startsWith(s)", "xs.every(x => r.includes(x))", "xs.length === 0 || r.startsWith(xs[0]!)"]).to_string(),
        _ => format!("r.length {} {}", r.pick(&["<=", ">=", "===", "<"]), r.pick(&["s.length", "s.length + t.length", "1", "s.length + 1", "xs.length", "4"])),
    };
    let given = r.pick(&["", "  requires(!s.includes(\"a\"));\n", "  requires(s.includes(\"ab\"));\n", "  requires(xs.length > 0 && t === \"a\");\n", "  requires(s !== \"\" && t !== \"\");\n"]);
    format!("export function {name}(s: string, t: string, a: int, xs: string[], k: \"b\" | \" a\"): string {{\n  requires(a > -9 && a < 9 && xs.length < 5 && s.length < 9 && t.length < 9 && xs.every(x => x.length < 9));\n{given}  ensures(r => {claim});\n{body}}}\n")
}

#[test]
fn split_texts_agree_with_node() {
    texts_agree_with_node("split_texts", 303, apart);
}

#[test]
fn proofs_about_split_texts_survive_execution() {
    soundness(3303, 60, apart);
}

/// Functions that throw on purpose, and others that call them.
fn throwing(r: &mut Rng, name: &str) -> String {
    let test = |r: &mut Rng| format!("{} {} {}", r.pick(&["a", "b", "a - b", "xs.length", "s.length"]), r.pick(&["<", ">", "===", "!==", "<="]), r.pick(&["0", "b", "2", "-1"]));
    let (x, y) = (test(r), test(r));
    let (when, body) = match r.below(6) {
        0 => (format!("{x}, {y}"), format!("  if ({x}) throw new Error(`no ${{a}}`);\n  if ({y}) {{ throw new RangeError(s); }}\n")),
        1 => (format!("({x}) && ({y})"), format!("  if ({x}) {{ if ({y}) throw new Error(\"both\"); }}\n")),
        2 => (format!("({x}) || ({y})"), format!("  if ({x} || {y}) throw new Error(\"one\");\n")),
        3 => ("xs.some(x => x < b)".to_string(), "  for (const x of xs) { if (x < b) throw new Error(\"small\"); }\n".to_string()),
        4 => (x.clone(), format!("  if ({y}) throw new Error(\"other\");\n")),
        _ => ("!xs.includes(a)".to_string(), "  if (xs.indexOf(a) < 0) throw new Error(\"none\");\n".to_string()),
    };
    let claim = r.pick(&["r >= 0", "r === a", "r !== b", "r <= 9", "r >= a", "r > xs.length"]);
    let result = r.pick(&["a", "Math.max(a, b)", "a - b", "xs.length", "a < 0 ? 0 : a"]);
    let limits = "a > -9 && a < 9 && b > -9 && b < 9 && xs.length < 5 && s.length < 5";
    let main = if r.below(2) == 0 {
        format!("  requires({limits});\n  throws({when});\n  ensures(r => {claim});\n{body}  return {result};\n}}\n")
    } else {
        // `inner` is proved on its own in the same way.
        let guard = if r.below(3) == 0 { x } else { "a < 0".to_string() };
        format!("  requires({limits});\n  ensures(r => {claim});\n  if ({guard}) return 0;\n  return inner(a) + {result};\n}}\nfunction inner(n: int): int {{ throws(n < 0); ensures(r => r >= 0 && r <= n); if (n < 0) throw new Error(\"negative\"); return n > 3 ? 3 : n; }}\n")
    };
    let main = format!("export function {name}(a: int, b: int, xs: int[], s: string): int {{\n{main}");
    format!("import {{ throws }} from \"./proofonce.ts\";\n{main}")
}

#[test]
fn proofs_about_throwing_survive_execution() {
    soundness(2033, 150, throwing);
}

/// Lists that are sorted and reversed. Items with the same number keep their order.
fn in_order(r: &mut Rng, name: &str) -> String {
    let by = |r: &mut Rng| r.pick(&["(x, y) => x.k - y.k", "(x, y) => y.k - x.k", "(x, y) => x.q.v - y.q.v", "(x, y) => y.n - x.n", "(x, y) => x.q.d! - y.q.d!", "(x, y) => y.q.i!.v - x.q.i!.v"]);
    let numbers = |r: &mut Rng| r.pick(&["(x, y) => x - y", "(x, y) => y - x"]);
    let list = r.pick(&["os.map((o, i) => ({ k: o.v, q: o, n: i }))", "os.map((o, i) => ({ k: i > 1 ? a : o.v, q: o, n: i }))", "os.filter(o => o.v !== a).map(o => ({ k: 0, q: o, n: o.v }))", "[{ k: a, q: p, n: 1 }, { k: p.v, q: p, n: 2 }, { k: 1, q: p, n: 0 }]"]);
    let (first, second) = (by(r), by(r));
    let sorted = match r.below(5) {
        0 => format!("all.toSorted({first})"),
        1 => format!("[...all].sort({first})"),
        2 => format!("all.toReversed().toSorted({first})"),
        3 => format!("all.toSorted({first}).toSorted({second})"),
        _ => format!("[...all].sort({first}).reverse()"),
    };
    let change = match r.below(4) {
        0 => format!("ns.sort({});", numbers(r)),
        1 => format!("ns.push(a); ns.sort({}); ns.reverse();", numbers(r)),
        2 => "ns.reverse(); ns.push(3);".to_string(),
        _ => String::new(),
    };
    let ask = |r: &mut Rng| match r.below(8) {
        0 => "(by.at(0)?.n ?? -1)".to_string(),
        1 => "(by.at(-1)?.k ?? -2)".to_string(),
        2 => "by.filter(x => x.k > 0).length".to_string(),
        3 => "(by.every((x, i) => i === 0 || by[i - 1].k <= x.k) ? 5 : 6)".to_string(),
        4 => "(ns.length > 1 && ns[0] <= ns[1] ? 7 : 8)".to_string(),
        5 => format!("ns.toSorted({}).indexOf(a)", numbers(r)),
        6 => format!("ns.toSorted({}).slice(0, 2).reduce((m, n) => m + n, 0)", numbers(r)),
        _ => "(by.find(x => x.q.v === a)?.n ?? 9)".to_string(),
    };
    let claim = r.pick(&["r > -999", "r >= 0", "r !== 0", "r === a", "r >= a", "r <= 14", "r !== 13", "r < 9 + os.length"]);
    let (x, y) = (ask(r), ask(r));
    with_missing(name, "int", claim, &format!("  const all = {list};\n  const by = {sorted};\n  const ns = by.map(x => x.k);\n  {change}\n  return {x} + {y};\n"))
}

#[test]
fn order_agrees_with_node() {
    values_agree_with_node("in_order", 79, in_order);
}

#[test]
fn proofs_about_order_survive_execution() {
    soundness(1633, 13, in_order);
}

#[test]
fn proofs_about_order_survive_execution_2() {
    soundness(1733, 12, in_order);
}

/// `0`, `""` and what is missing count as false.
fn truthy(r: &mut Rng, name: &str) -> String {
    fn number(r: &mut Rng, depth: usize) -> String {
        if depth == 0 || r.below(4) == 0 {
            return r.pick(&["a", "p.v", "(a - 1)", "os.length", "2", "0", "idiv(4, p.v)"]).to_string();
        }
        let d = depth - 1;
        match r.below(5) {
            0 => format!("({} || {})", number(r, d), number(r, d)),
            1 => format!("({} && {})", number(r, d), number(r, d)),
            2 => format!("({} || {})", r.pick(&["b", "p.d"]), number(r, d)),
            3 => format!("({} ? {} : {})", test(r, d), number(r, d), number(r, d)),
            _ => format!("({} ?? {})", r.pick(&["b", "p.d"]), number(r, d)),
        }
    }
    fn test(r: &mut Rng, depth: usize) -> String {
        if depth == 0 || r.below(4) == 0 {
            return r.pick(&["a", "b", "p.v", "p.d", "p.on", "os.length", "!b", "!p.d", "!a", "a > 0", "os.at(0)", "os.at(0)?.v"]).to_string();
        }
        let d = depth - 1;
        match r.below(4) {
            0 => format!("({} || {})", test(r, d), test(r, d)),
            1 => format!("({} && {})", test(r, d), test(r, d)),
            2 => format!("!{}", number(r, d)),
            _ => number(r, d),
        }
    }
    let body = match r.below(3) {
        0 => format!("  if ({}) return {};\n  return {};\n", test(r, 2), number(r, 1), number(r, 2)),
        1 => format!("  const k = {};\n  return k || {};\n", number(r, 2), number(r, 1)),
        _ => format!("  return {} ? {} : {};\n", test(r, 2), number(r, 2), number(r, 1)),
    };
    let claim = r.pick(&["r > -999", "r >= 0", "r !== 0", "r === a", "r !== 2", "r === (b ?? a)", "r === (b || a)"]);
    with_missing(name, "int", claim, &body)
}

#[test]
fn what_counts_as_true_agrees_with_node() {
    values_agree_with_node("truthy", 67, truthy);
}

#[test]
fn proofs_about_what_counts_as_true_survive_execution() {
    soundness(1526, 40, truthy);
}

/// Lists that get their items one after the other.
fn filled(r: &mut Rng, name: &str) -> String {
    let value = |r: &mut Rng| r.pick(&["o", "{ v: o.v }", "{ v: o.v + 1, d: o.d }", "{ ...o, v: a }", "{ v: a, d: b }", "{ v: idiv(6, o.v) }", "(o.on ? o : { v: 0 })", "p"]).to_string();
    let when = |r: &mut Rng| r.pick(&["o.v > 0", "o.on", "o.d !== undefined", "a > 0 && o.v !== a", "o.v !== 0", "o.i", "o.v > 0 || idiv(4, o.v) > a"]).to_string();
    let fill = |r: &mut Rng, xs: &str| {
        let each = r.below(3) == 0;
        let next = if each { "return" } else { "continue" };
        let mut body = String::new();
        if r.below(2) == 0 {
            body += &format!("if ({}) {next}; ", when(r));
        }
        if r.below(3) == 0 {
            body += r.pick(&["const k = o.v + 1; ", "const k = idiv(9, o.v); ", "const k = o.d ?? 0; "]);
            if r.below(2) == 0 {
                body += &format!("if (k > a) {{ {next}; }} ");
            }
        }
        body += &match r.below(3) {
            0 => format!("out.push({});", value(r)),
            1 => format!("if ({}) out.push({});", when(r), value(r)),
            _ => format!("if ({}) {{ out.push({}); }} else {{ out.push({}); }}", when(r), value(r), value(r)),
        };
        match each {
            true => format!("  {xs}.forEach(o => {{ {body} }});\n"),
            false => format!("  for (const o of {xs}) {{ {body} }}\n"),
        }
    };
    let mut body = format!("  const out: Q[] = {};\n", r.pick(&["[]", "[]", "[p]", "os.filter(o => o.v > 0)"]));
    for _ in 0..1 + r.below(3) {
        body += &match r.below(4) {
            0 => format!("  out.push({});\n", r.pick(&["p", "{ v: a }", "{ v: out.length }", "p, { v: 1 }"])),
            _ => fill(r, "os"),
        };
    }
    let value = r.pick(&["out.length", "(out.at(-1)?.v ?? 8)", "(out.at(0)?.d ?? 9)", "(out.every(x => x.v > 0) ? 1 : 2)", "out.reduce((s, x) => s + x.v, 0)", "(out.length > 1 ? out[1].v : 7)", "(out.some((x, i) => x.v === i) ? 1 : 2)"]);
    let claim = r.pick(&["r > -999", "r >= 0", "r !== 2", "r <= os.length", "r < 9", "r === os.length + 1", "r === os.filter(o => o.v > 0).length", "r !== 7"]);
    with_missing(name, "int", claim, &format!("{body}  return {value};\n"))
}

#[test]
fn filled_lists_agree_with_node() {
    values_agree_with_node("filled", 66, filled);
}

#[test]
fn proofs_about_filled_lists_survive_execution() {
    soundness(1525, 15, filled);
}

#[test]
fn joined_lists_agree_with_node() {
    values_agree_with_node("joined", 55, joined);
}

#[test]
fn proofs_about_joined_lists_survive_execution_1() {
    soundness(1323, 40, joined);
}

#[test]
fn proofs_about_joined_lists_survive_execution_2() {
    soundness(1424, 40, joined);
}

#[test]
fn new_lists_agree_with_node() {
    values_agree_with_node("mapped", 77, mapped);
}

#[test]
fn proofs_about_new_lists_survive_execution_1() {
    soundness(1121, 15, mapped);
}

#[test]
fn proofs_about_new_lists_survive_execution_2() {
    soundness(1222, 15, mapped);
}

#[test]
fn chains_agree_with_node() {
    values_agree_with_node("chained", 99, chained);
}

#[test]
fn proofs_about_chains_survive_execution_1() {
    soundness(919, 50, chained);
}

#[test]
fn proofs_about_chains_survive_execution_2() {
    soundness(1020, 50, chained);
}

#[test]
fn missing_values_agree_with_node() {
    values_agree_with_node("missing", 4711, missing);
}

#[test]
fn changing_objects_agree_with_node() {
    values_agree_with_node("changing", 1234, changing);
}

#[test]
fn proofs_about_changing_objects_survive_execution_1() {
    soundness(717, 200, changing);
}

#[test]
fn proofs_about_changing_objects_survive_execution_2() {
    soundness(818, 200, changing);
}

fn values_agree_with_node(name: &str, seed: u64, make: fn(&mut Rng, &str) -> String) {
    let mut r = Rng(seed);
    let (mut src, mut n) = (head("./proofonce.ts"), 0);
    while n < 300 {
        let f = make(&mut r, &format!("f{n}"));
        // Only once in the whole file.
        let own = if n == 0 { f.clone() } else { f[f.find("export").unwrap()..f.find("function opt(").unwrap()].to_string() };
        n += 1;
        src += &own;
    }
    let mut p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    p.funcs.iter_mut().for_each(|f| f.ensures.clear());
    let (mut calls, mut want, mut absent) = (String::new(), vec![], 0);
    for i in (0..p.funcs.len()).filter(|&i| p.funcs[i].name.starts_with('f')) {
        let f = &p.funcs[i];
        let relevant = p.relevant_params(i);
        for args in interp::samples(&p, i, 60) {
            let Ok(v) = interp::run(&p, i, &args, 10) else { continue };
            let of = |name: &str| f.params.iter().position(|&v| f.vars[v].name == name).unwrap_or_else(|| panic!("{name}"));
            // An irrelevant value can be left out; what is there instead must not matter.
            let one = |there: &str, value: &str, at: Option<usize>, or: &str| {
                let get = |name: &str| at.map_or(args[of(name)], |n| interp::item(args[of(name)], n));
                let x = get(value);
                match (relevant[of(there)], get(there)) {
                    (false, _) => "\"unused\"".into(),
                    (_, 0) => or.to_string(),
                    _ => match f.vars[f.params[of(value)]].ty {
                        Ty::Bool | Ty::Column(Item::Bool) => (x != 0).to_string(),
                        Ty::Text(_) | Ty::Column(Item::Text(_)) => format!("{:?}", p.texts[x as usize]),
                        _ => x.to_string(),
                    },
                }
            };
            let plain = |name: &str, at: Option<usize>| at.map_or(args[of(name)], |n| interp::item(args[of(name)], n));
            let inner = |name: &str, at: Option<usize>, or: &str| {
                let there = format!("({name} !== undefined)");
                match (relevant[of(&there)], plain(&there, at)) {
                    (true, 0) => or.to_string(),
                    _ => format!("{{ v: {}, d: {} }}", plain(&format!("{name}!.v"), at), one(&format!("({name}!.d !== undefined)"), &format!("{name}!.d!"), at, "undefined")),
                }
            };
            let object = |of_it: &str, at: Option<usize>| {
                let all = ["d", "t", "on"].map(|k| (k, one(&format!("({of_it}.{k} !== undefined)"), &format!("{of_it}.{k}!"), at, "undefined")));
                // Both ways to say that something is missing.
                let all: Vec<_> = all.into_iter().filter(|x| x.1 != "undefined" || args[0] % 2 == 0).map(|(k, x)| format!("{k}: {x}")).collect();
                let i = inner(&format!("{of_it}.i"), at, "undefined");
                format!("{{ v: {}, i: {i}, {} }}", plain(&format!("{of_it}.v"), at), all.join(", "))
            };
            let (n, b) = (one("(n !== null)", "n!", None, "null"), one("(b !== undefined)", "b!", None, "undefined"));
            absent += (b == "undefined") as usize;
            let os = items(args[of("os.length")], |n| object("os[]", Some(n)));
            let u = match args[of("(u !== null)")] {
                0 => "null".to_string(),
                _ => format!("{{ c: {}, i: {} }}", plain("u!.c", None), inner("u!.i", None, "undefined")),
            };
            writeln!(calls, "[{}, {}, {}, {n}, {b}, {os}, {u}],", f.name, args[of("a")], object("p", None)).unwrap();
            want.push((i, match v.as_slice() {
                [0, _] => "undefined".to_string(),
                [.., v] => v.to_string(),
                [] => unreachable!(),
            }));
        }
    }
    let got = node(name, &src, &format!("console.log(([{calls}] as any[]).map(([f, ...x]) => {{ const v = f(...x); return v === undefined ? \"undefined\" : String(v + 0); }}).join(\"\\n\"));"));
    assert_eq!(got.len(), want.len());
    let lines: Vec<_> = calls.lines().collect();
    for (k, ((i, want), got)) in want.iter().zip(&got).enumerate() {
        assert_eq!(want, got, "{} {}\n{src}", p.funcs[*i].name, lines[k]);
    }
    println!("{} calls agree, {absent} without b", want.len());
    assert!(want.len() > 3_000 && absent > 500);
}

#[test]
fn proofs_about_missing_values_survive_execution_1() {
    soundness(515, 200, missing);
}
#[test]
fn proofs_about_missing_values_survive_execution_2() {
    soundness(616, 200, missing);
}

/// A list as it is written in JavaScript.
fn items(length: i128, one: impl Fn(usize) -> String) -> String {
    format!("[{}]", (0..length as usize).map(one).collect::<Vec<_>>().join(", "))
}

#[test]
fn lists_agree_with_node() {
    let mut r = Rng(9753);
    let mut src = head("./proofonce.ts");
    src.extend((0..400).map(|i| listing(&mut r, &format!("f{i}"))));
    let mut p = front::parse(&src).unwrap();
    let (mut calls, mut want) = (String::new(), vec![]);
    for i in 0..p.funcs.len() {
        p.funcs[i].ensures.clear();
        if p.funcs[i].lists.is_empty() {
            continue;
        }
        for args in interp::samples(&p, i, 40) {
            let Ok(v) = interp::run(&p, i, &args, 10) else { continue };
            let at = interp::item;
            let xs = items(args[1], |n| at(args[2], n).to_string());
            let os = items(args[3], |n| {
                format!("{{ n: {}, up: {}, t: {:?} }}", at(args[4], n), at(args[5], n) != 0, p.texts.get(at(args[6], n) as usize).map_or("p", |t| t))
            });
            writeln!(calls, "[{}, {}, {xs}, {os}],", p.funcs[i].name, args[0]).unwrap();
            want.push((i, (v[0] != 0).to_string()));
        }
    }
    let got = node("lists", &src, &format!("console.log(([{calls}] as any[]).map(([f, ...x]) => String(f(...x))).join(\"\\n\"));"));
    assert_eq!(got.len(), want.len());
    for ((i, want), got) in want.iter().zip(&got) {
        assert_eq!(want, got, "{}\n{src}", p.funcs[*i].name);
    }
    println!("{} calls agree", want.len());
    assert!(want.len() > 5_000);
}

#[test]
fn list_proofs_survive_execution_1() {
    soundness(14, 200, listing);
}
#[test]
fn list_proofs_survive_execution_2() {
    soundness(1515, 200, listing);
}

/// Loops over a list and sums, with contracts that ask for the same in other words.
fn adding(r: &mut Rng, name: &str) -> String {
    fn number(r: &mut Rng) -> String {
        r.pick(&["o.n", "o.n", "o.m", "o.n * o.m", "2 * o.n", "o.n - o.m", "Math.floor(o.n / 2)", "Math.abs(o.n)", "1", "a", "(o.up ? o.n : 0)", "Math.max(o.n, o.m)", "o.n % 3"]).to_string()
    }
    fn test(r: &mut Rng) -> String {
        r.pick(&["o.up", "!o.up", "o.n > a", "o.n > 0", "o.n === o.m", "o.n < 3 || o.up", "o.m !== 1 && o.n >= a", "o.n > 100"]).to_string()
    }
    fn step(r: &mut Rng, depth: usize) -> String {
        let (n, c) = (number(r), test(r));
        match r.below(if depth > 0 { 17 } else { 11 }) {
            0 | 1 => format!("x += {n};"),
            2 => format!("x = {n} + x;"),
            3 => format!("x -= {n};"),
            4 => "x++;".into(),
            5 => format!("if (x < {n}) x = {n};"),
            6 => format!("x = Math.min(x, {n});"),
            7 => format!("on = on && {c};"),
            8 => format!("if ({c}) on = {};", r.pick(&["true", "false"])),
            9 => format!("const y = {n}; y2 = y;"),
            10 => format!("x = {n};"),
            11 => format!("if ({c}) {{ {} }} else {{ {} }}", step(r, depth - 1), step(r, depth - 1)),
            12 => format!("if ({c}) {{ {} {} }}", step(r, depth - 1), r.pick(&["break;", "continue;", "return x;", "return 7;", ""])),
            13 => format!("if ({c}) {};", r.pick(&["break", "continue", "return x", "return 0"])),
            14 => format!("for (const p of os) {{ {} }}", step(r, 0).replace("o.", "p.").replace("const y ", "const z ").replace("= y;", "= z;")),
            _ => format!("{} {}", step(r, 0), step(r, depth - 1).replace("const y ", "const w ").replace("= y;", "= w;")),
        }
    }
    let body = step(r, 2);
    let (n, m, c) = (number(r), number(r), test(r));
    let sum = |n: &str| format!("os.reduce((s, o) => s + {n}, 0)");
    let ens = match r.below(12) {
        0 | 1 => format!("r === {} || on0", sum(&n)),
        2 => format!("r >= {} || r < {}", sum(&n), sum(&m)),
        3 => format!("r === os.filter(o => {c}).length"),
        4 => format!("os.every(o => {n} <= r)"),
        5 => format!("os.some(o => {n} === r) || r === 0"),
        6 => format!("r !== 7 || os.some(o => {c})"),
        7 => "r >= -100 * os.length - 10".to_string(),
        8 => "r <= 100 * os.length + 10".to_string(),
        9 => "r >= 0".to_string(),
        _ => "r > -2000 && r < 2000".to_string(),
    };
    let first = match r.below(4) {
        0 => sum(&n),
        1 => format!("os.reduce((s, {{ n, m, up }}) => {}, a)", r.pick(&["s + n", "n + s - m", "up ? s + n : s", "s - 1", "s + n * m"])),
        _ => r.pick(&["0", "0", "a", "9"]).to_string(),
    };
    // The same loop with a counter, which has to give the same.
    let the_loop = match r.below(6) {
        0 | 1 => format!("for (let i = 0; i < os.length; i++) {{ const o = os[i]; {body} }}"),
        2 | 3 => format!("for (let i = 0; i < os.length; i++) {{ {} }}", body.replace("o.", "os[i].")),
        _ => format!("for (const o of os) {{ {body} }}"),
    };
    let first = if r.below(6) == 0 { r.pick(&["(os.length > 0 ? os[0].n : 0)", "(a < os.length ? os[a].m : 1)", "(os.length > 1 && os[1].up ? os[os.length - 1].n : a)"]).to_string() } else { first };
    let last = r.pick(&["return x;", "return x;", "return on ? x : 0;", "return x + y2;", "return os.slice(0, Math.min(1, os.length)).reduce((s, o) => s + o.n, x);", "for (const { n } of os) { x -= n; } return x;", "return on ? 1 : 0;"]);
    format!(
        "export function {name}(a: int, on0: boolean, os: {{ n: int; m: int; up: boolean }}[]): int {{
  requires(a >= 0 && a < 9 && os.length <= {});
  requires(os.every(o => o.n >= {} && o.n < 9 && Math.abs(o.m) <= 9));
  ensures(r => {ens});
  let x = {first}, on = on0, y2 = 0;
  {the_loop}
  {last}
}}\n",
        r.pick(&["4", "10", "4294967295"]),
        r.pick(&["0", "-9"]),
    )
}

/// Without products, on which Z3 can spend many seconds before it gives up.
fn adding_simply(r: &mut Rng, name: &str) -> String {
    loop {
        let f = adding(r, name);
        if !f.contains("n * ") {
            return f;
        }
    }
}

#[test]
fn sums_agree_with_node() {
    let mut r = Rng(8080);
    let mut src = head("./proofonce.ts");
    src.extend((0..500).map(|i| adding(&mut r, &format!("f{i}"))));
    let mut p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}\n{}", &src[d[0].span.start as usize - 400..d[0].span.end as usize + 50]));
    let (mut calls, mut want) = (String::new(), vec![]);
    for i in 0..p.funcs.len() {
        // Invariants stay: each run checks those that were found.
        p.funcs[i].ensures.clear();
        for args in interp::samples(&p, i, 40) {
            let v = match interp::run(&p, i, &args, 1000) {
                Ok(v) => v[0],
                Err(e @ Stop::Fail(Fail::InvariantInit | Fail::InvariantStep, _)) => panic!("{e:?} {args:?}\n{}", p.funcs[i].name),
                Err(_) => continue,
            };
            let at = interp::item;
            let os = items(args[2], |n| format!("{{ n: {}, m: {}, up: {} }}", at(args[3], n), at(args[4], n), at(args[5], n) != 0));
            writeln!(calls, "[{}, {}, {}, {os}],", p.funcs[i].name, args[0], args[1] != 0).unwrap();
            want.push((i, args.clone(), v.to_string()));
        }
    }
    let got = node("sums", &src, &format!("console.log(([{calls}] as any[]).map(([f, ...x]) => String(f(...x) + 0)).join(\"\\n\"));"));
    assert_eq!(got.len(), want.len());
    for ((i, args, want), got) in want.iter().zip(&got) {
        assert_eq!(want, got, "{} {args:?}\n{src}", p.funcs[*i].name);
    }
    println!("{} calls agree", want.len());
    assert!(want.len() > 5_000);
}

#[test]
fn sum_proofs_survive_execution_1() {
    soundness(16, 20, adding_simply);
}
#[test]
fn sum_proofs_survive_execution_2() {
    soundness(1717, 20, adding_simply);
}
#[test]
fn sum_proofs_survive_execution_3() {
    soundness(18, 20, adding_simply);
}
#[test]
fn sum_proofs_survive_execution_4() {
    soundness(1919, 20, adding_simply);
}

/// Constants that tables use.
const BEFORE: &str = "const N = 3, X = \"x\";\n";

fn acceptable(r: &mut Rng, name: &str) -> String {
    loop {
        let f = format!("{BEFORE}{}", looking_up(r, name));
        if front::parse(&(head("./proofonce.ts") + &f)).is_ok() {
            return f;
        }
    }
}

fn soundness(seed: u64, count: usize, make: fn(&mut Rng, &str) -> String) {
    let mut r = Rng(seed);
    let mut smt = Smt::new(None);
    let (mut proved, mut refuted, mut other) = (0, 0, 0);
    for n in 0..count {
        let src = head("./proofonce.ts") + &make(&mut r, "f");
        let p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
        // `verify` itself panics if a counterexample does not replay.
        let report = verify(&p, 0, &mut smt);
        for i in 1..p.funcs.len() {
            assert!(verify(&p, i, &mut smt).ok(), "a proof can only rest on functions that are proved\n{src}");
        }
        // Inferred annotations must always hold. Hand-written measures go wrong here.
        if !src.contains("decreases(") {
            let inferred = [Fail::DecreasesNegative, Fail::DecreasesStep];
            assert!(!report.problems.iter().any(|p| inferred.contains(&p.fail)), "{src}\n{report:?}");
        }
        // The same for what is found about loops over a list.
        if !src.contains("invariant(") {
            let inferred = [Fail::InvariantInit, Fail::InvariantStep];
            assert!(!report.problems.iter().any(|p| inferred.contains(&p.fail) && matches!(p.verdict, Verdict::Refuted(_))), "{src}\n{report:?}");
        }
        let failing = interp::samples(&p, 0, 2000)
            .into_iter()
            .find(|a| matches!(interp::run(&p, 0, a, 1000), Err(Stop::Fail(..))));
        if report.ok() {
            proved += 1;
            assert_eq!(failing, None, "#{n}: proved, but it fails\n{src}");
        } else if report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))) {
            refuted += 1;
        } else {
            other += 1;
        }
    }
    println!("seed {seed}: {proved} proved, {refuted} refuted, {other} undecided");
    assert!(proved >= count / 50 && refuted >= count / 50, "the generator lost its bite");
}

// Separate tests, so that the harness runs them in parallel.
#[test]
fn proofs_survive_execution_1() {
    soundness(1, 60, function);
}
#[test]
fn proofs_survive_execution_2() {
    soundness(22, 60, function);
}
#[test]
fn proofs_survive_execution_3() {
    soundness(333, 60, function);
}
#[test]
fn proofs_survive_execution_4() {
    soundness(4444, 60, function);
}

#[test]
fn loop_proofs_survive_execution_1() {
    soundness(5, 150, looping);
}
#[test]
fn loop_proofs_survive_execution_2() {
    soundness(66, 150, looping);
}

#[test]
fn counter_proofs_survive_execution_1() {
    soundness(7, 150, counting);
}
#[test]
fn counter_proofs_survive_execution_2() {
    soundness(88, 150, counting);
}

#[test]
fn choice_proofs_survive_execution_1() {
    soundness(9, 150, accepted);
}
#[test]
fn choice_proofs_survive_execution_2() {
    soundness(1010, 150, accepted);
}

fn agree_with_node(name: &str, before: &str, all: Vec<String>, calls_at_least: usize) {
    let before = head("./proofonce.ts") + before;
    let mut src = before.clone();
    src.extend(all.iter().filter(|f| front::parse(&(before.clone() + f)).is_ok()).map(String::as_str));
    let mut p = front::parse(&src).unwrap();
    let (mut calls, mut want) = (String::new(), vec![]);
    for i in 0..p.funcs.len() {
        p.funcs[i].ensures.clear();
        for args in interp::samples(&p, i, 60) {
            let result = match interp::run(&p, i, &args, 10) {
                Ok(v) => v[0].to_string(),
                Err(Stop::Fail(Fail::MissingReturn, _)) => "undefined".into(),
                _ => continue,
            };
            let text = |v: i128| p.texts.get(v as usize).map_or("something else", |t| t);
            writeln!(calls, "[{},{},{},{:?},{:?}],", p.funcs[i].name, args[0], args[1], text(args[2]), text(args[3])).unwrap();
            want.push((i, args, result));
        }
    }
    let got = node(name, &src, &format!("console.log([{calls}].map(([f, ...x]) => String(f(...x))).join(\"\\n\"));"));
    assert_eq!(got.len(), want.len());
    for ((i, args, want), got) in want.iter().zip(&got) {
        assert_eq!(want, got, "{}{args:?}\n{src}", p.funcs[*i].name);
    }
    println!("{} of {} functions accepted, {} calls agree", p.funcs.len(), all.len(), want.len());
    assert!(p.funcs.len() > 200 && want.len() > calls_at_least);
}

#[test]
fn choices_agree_with_node() {
    let mut r = Rng(2468);
    agree_with_node("choices", "", (0..1500).map(|i| choosing(&mut r, &format!("f{i}"))).collect(), 5_000);
}

#[test]
fn tables_agree_with_node() {
    let mut r = Rng(8642);
    agree_with_node("tables", BEFORE, (0..600).map(|i| looking_up(&mut r, &format!("f{i}"))).collect(), 5_000);
}

#[test]
fn table_proofs_survive_execution_1() {
    soundness(12, 150, acceptable);
}
#[test]
fn table_proofs_survive_execution_2() {
    soundness(1313, 150, acceptable);
}

/// Whatever changes a table when it runs has to be noticed.
#[test]
fn changes_of_tables_agree_with_node() {
    let places = [
        "T", "(T)", "(T as any)", "T!", "T.gold", "T[\"gold\"]", "T[k]", "T[`gold`]", "T?.gold", "(T.gold as any)", "T.deep", "T.deep.x", "T[\"deep\"]!.x",
        "T?.deep.x", "T[d]", "T[d].x", "T[d][x]", "T.list", "T.list[0]", "T[\"list\"]", "T[l]", "T.f", "T.unknown", "T.unknown.x", "T.gone", "T[x = \"x\"]", "T.list.length",
    ];
    let uses = [
        "@ = 5", "@ += 5", "@ ||= 5", "@ &&= 5", "@ ??= 5", "@++", "--@", "(@ as any) = 5", "(@) = 5", "delete @", "delete (@ as any)", "[@] = [5]",
        "[...@] = [5]", "[@ = 1] = [5]", "({ q: @ } = { q: 5 })", "({ ...@ } = { gold: 5 })", "[[@]] = [[5]]", "for (@ of [5]);", "for (@ in { q: 1 });", "for ([@] of [[5]]);",
        "@.x = 5", "@[0] = 5", "@.gold = 5", "@.length = 0", "@.push(5)", "@.sort((a, b) => 1)", "@.reverse()", "@.shift()", "(@.shift as any)()", "@[\"pop\"]()", "@.pop?.()", "@?.pop()",
        "@()", "@`q`", "(@)()", "@?.()", "(0, @)()", "new @()", "@.call(T)", "spoil(@)", "spoil(...[@])", "spoil({ q: @ }.q)", "spoil([@][0])", "spoil(true && @)", "spoil(true ? @ : 0)", "spoil((0, @))",
        "const q = @; spoil(q)", "const { q = @ } = {}; spoil(q)", "const [q] = [@]; spoil(q)", "const { ...q } = @; Object.values(q).forEach(spoil)", "const { deep } = @; spoil(deep)", "const [q] = @; spoil(q)",
        "Object.values(@).forEach(spoil)", "Object.entries(@).forEach(q => spoil(q[1]))", "Object.keys(@).forEach(spoil)", "for (const q of @) spoil(q)", "for (const q in @) spoil(q)",
        "Object.assign(@, { gold: 5, x: 5, 0: 5 })", "Object.freeze(@); spoil(@)", "Object.defineProperty(@, \"gold\", { value: 5 })", "Reflect.set(@, \"gold\", 5)", "[...@].forEach(spoil)", "spoil({ ...@ }.deep)",
        "(() => @)().x = 5", "(function (q = @) { spoil(q); })()", "class Q { static q = @; } spoil(Q.q)", "class Q { static { spoil(@); } }", "throw @", "@.indexOf(5)", "@.join()", "@.map(spoil)", "@.map((a, b, c) => spoil(c))",
        "@.indexOf({ valueOf: spoil(T) })", "@.concat([])", "void @", "typeof @", "@ === 5", "`${@}`", "if (@) {}", "spoil(structuredClone(1))", "@ satisfies any", "({ [@ as any]: 1 })", "@.toString()", "@.valueOf().x = 5", "@.valueOf().gold = 5",
        "const q: typeof T = { gold: 1 } as any; spoil(q)", "{ const T: any = { gold: 1 }; spoil(T); }", "((T: any) => spoil(T))({})", "async () => { await @; }", "const q = @.bind; q", "((Object: any) => Object.values(@))({ values: spoil })", "((Object: any) => { Object.keys(@); })({ keys: spoil })",
    ];
    let inside = "gold: 1, deep: { x: 2 }, list: [3], f() { spoil(this); }, unknown: other()";
    let tables = [
        format!("const T: any = {{ {inside} }};"),
        format!("const T: any = Object.freeze({{ {inside} }});"),
        "const T: any = Object.freeze({ gold: 1, deep: Object.freeze({ x: 2 }), list: Object.freeze([3]), f() { spoil(this); }, unknown: other() });".to_string(),
        "const T: any = Object.freeze({ gold: 1, deep: Object.freeze({ x: 2 }), list: [3], f() { spoil(this); }, unknown: other() });".to_string(),
        "const T: any = { gold: 1, deep: Object.freeze({ x: 2 }), list: Object.freeze([3]) };".to_string(),
        "const T: any = { gold: 1 };".to_string(),
        "const T: any = [1, 2];".to_string(),
        "const T: any = [[7], { x: 2 }];".to_string(),
    ];
    let help = "const k = \"gold\" as string, d = \"deep\" as string, l = \"list\" as string; let x = \"x\" as string;
const other = (): any => ({ x: 1 });
const spoil = (q: any): any => { for (const n of [\"gold\", \"x\", 0]) { try { q[n] = 5; } catch {} } try { q.push(6); } catch {} for (const n of [\"deep\", \"list\"]) { try { spoil(q[n]); } catch {} } };\n";
    let reads = [("T.gold", "1"), ("T.deep.x", "2"), ("T.list.length + T.list[0]", "4"), ("T.length + T[0]", "3"), ("T[1].x", "2")];
    let (mut code, mut accepted, mut all) = (String::new(), vec![], 0);
    for table in &tables {
        for u in uses {
            for e in places {
                let u = u.replace('@', e);
                all += 1;
                for (read, value) in reads {
                    let src = format!("{}{help}{table}\ntry {{ {u}; }} catch {{}}\nfunction f(): int {{ ensures(r => r === {value}); return {read}; }}\n", head("./proofonce.ts"));
                    let Ok(p) = front::parse(&src) else { continue };
                    assert_eq!(interp::run(&p, 0, &[], 10).unwrap()[0].to_string(), value, "{src}");
                    let run = format!("{help}{table} try {{ {u}; }} catch {{}} return {read};");
                    writeln!(code, "{},", serde_json::to_string(&run).unwrap()).unwrap();
                    accepted.push((value, src));
                }
            }
        }
    }
    // One at a time, because Node does not run all that parses here.
    let script = format!("import {{ stripTypeScriptTypes }} from \"node:module\";
        const run = (code: string) => {{ let f; try {{ f = new Function(\"'use strict';\" + stripTypeScriptTypes(`(() => {{${{code}}}})`).slice(0, -1).replace(\"(() => {{\", \"\").slice(0, -1)); }} catch {{ return \"invalid\"; }} return String(f()); }};
        console.log([{code}].map(run).join(\"\\n\"));");
    let got = node("changes", "", &script);
    assert_eq!(got.len(), accepted.len());
    let bad: Vec<_> = accepted.iter().zip(&got).filter(|((want, _), got)| want != got && *got != "invalid").collect();
    assert!(bad.is_empty(), "{} tables change unnoticed, such as\n{}", bad.len(), bad[0].0.1);
    let ran = got.iter().filter(|g| *g != "invalid").count();
    println!("{all} uses, {} reads accepted, {ran} of them ran", accepted.len());
    assert!(ran > 2_000);
}

#[test]
fn suggested_invariants_survive_execution() {
    let mut r = Rng(4321);
    let mut smt = Smt::new(None);
    let (mut asked, mut found) = (0, 0);
    for _ in 0..80 {
        let src = head("./proofonce.ts") + &counting(&mut r, "f");
        let p = front::parse(&src).unwrap();
        let report = verify(&p, 0, &mut smt);
        if report.ok() || report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))) {
            continue;
        }
        asked += 1;
        let edits = suggest(&src, &p, 0, &mut smt);
        if edits.is_empty() {
            continue;
        }
        found += 1;
        let new = apply(&src, &edits);
        let p = front::parse(&new).unwrap();
        assert!(verify(&p, 0, &mut smt).ok(), "{new}");
        for a in interp::samples(&p, 0, 500) {
            assert!(!matches!(interp::run(&p, 0, &a, 1000), Err(Stop::Fail(..))), "{a:?}\n{new}");
        }
    }
    println!("suggestions completed {found} of {asked} proofs");
    assert!(found > 0);
}

fn additions(seed: u64, count: usize, make: fn(&mut Rng, &str) -> String) {
    let mut r = Rng(seed);
    let mut smt = Smt::new(None);
    let mut done = 0;
    for _ in 0..count {
        let bare: String = make(&mut r, "f")
            .lines()
            .filter(|l| !["requires(", "ensures(", "invariant("].iter().any(|c| l.trim().starts_with(c)))
            .map(|l| format!("{l}\n"))
            .collect();
        let src = format!("import {{ type int, decreases, idiv }} from \"./proofonce.ts\";\n{bare}");
        // Loops with their own `decreases` already count as contracted.
        if src.contains("decreases(()") {
            continue;
        }
        let added = add(&src, Options::default(), &mut smt).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
        if added.done.is_empty() {
            assert_eq!(added.source, src);
            continue;
        }
        done += 1;
        // Writing `number` first and passing `--int` has to give the same.
        let number = src.replace(": int", ": number");
        let options = Options { int: true, ..Options::default() };
        let converted = add(&number, options, &mut smt).unwrap();
        let guard = "  requires(isInt(a, b));";
        assert!(converted.source.contains(guard), "{}", converted.source);
        // Z3 sometimes gives up on a query that it answers another time, so one of
        // them can have a draft that the other lacks. All of them have to hold.
        let conditions = |a: &Added, skip: usize| -> Vec<String> {
            a.done[0].1.iter().skip(skip).filter(|l| !l.starts_with("draft(")).cloned().collect()
        };
        assert_eq!(conditions(&converted, 1), conditions(&added, 0));
        let q = front::parse(&converted.source).unwrap();
        assert!(verify(&q, 0, &mut smt).ok(), "{}", converted.source);

        let p = front::parse(&added.source).unwrap();
        assert!(verify(&p, 0, &mut smt).ok(), "{}", added.source);
        let rest: String = added.source.lines().skip(1).map(|l| format!("{l}\n")).collect();
        let lines = &added.done[0].1;
        let kept: Vec<&str> =
            rest.lines().filter(|l| !l.is_empty() && !lines.contains(&l.trim().to_string())).collect();
        assert_eq!(kept, bare.lines().filter(|l| !l.is_empty()).collect::<Vec<_>>());

        // The same function without conditions, to see what worked before.
        let mut before = p.clone();
        before.funcs[0].requires.clear();
        for a in interp::samples(&before, 0, 500) {
            if interp::run(&before, 0, &a, 300).is_ok() {
                let after = interp::run(&p, 0, &a, 300);
                assert!(after.is_ok(), "{a:?} worked before: {after:?}\n{}", added.source);
                let after = interp::run(&q, 0, &a, 300);
                assert!(after.is_ok(), "{a:?} worked before: {after:?}\n{}", converted.source);
            }
        }
    }
    println!("seed {seed}: contracts for {done} of {count}");
    assert!(done > count / 10);
}

#[test]
fn added_contracts_hold_and_forbid_nothing_that_works_1() {
    additions(17, 14, function);
}
#[test]
fn added_contracts_hold_and_forbid_nothing_that_works_3() {
    additions(171, 14, function);
}
#[test]
fn added_contracts_hold_and_forbid_nothing_that_works_2() {
    additions(18, 40, counting);
}

/// The function's result with its postcondition ignored.
fn value(p: &Program, i: usize, args: &[i128]) -> Option<i128> {
    interp::run(p, i, args, 1000).ok().map(|r| r[0])
}

#[test]
fn interpreter_agrees_with_node() {
    let mut r = Rng(99);
    let mut src = head("./proofonce.ts");
    for i in 0..300 {
        src += &function(&mut r, &format!("f{i}"));
    }
    for i in 300..450 {
        src += &looping(&mut r, &format!("f{i}"));
        src += &counting(&mut r, &format!("f{}", i + 150));
    }
    let mut p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}"));
    for f in &mut p.funcs {
        assert_eq!(f.plain_result(), Some(Ty::Int));
        f.ensures.clear();
        strip(&mut f.body);
    }
    let (mut calls, mut want) = (String::new(), vec![]);
    for i in 0..p.funcs.len() {
        for args in interp::samples(&p, i, 200) {
            // Overflow and division by zero are failures, not values to compare.
            if let Some(v) = value(&p, i, &args) {
                writeln!(calls, "[{i},{},{}],", args[0], args[1]).unwrap();
                want.push((i, args, v));
            }
        }
    }
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    let file = dir.join("node-diff.mts");
    let fns: Vec<_> = p.funcs.iter().map(|f| f.name.clone()).collect();
    let driver = format!(
        "{src}\nconst fs = [{}];\nconsole.log([{calls}].map(([i, a, b]) => String(fs[i](a, b))).join(\"\\n\"));\n",
        fns.join(",")
    );
    std::fs::write(&file, driver).unwrap();
    std::fs::write(dir.join("proofonce.ts"), front::RUNTIME).unwrap();
    let out = Command::new("node").arg(&file).output().expect("this test needs Node 23.6 or newer");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let got: Vec<_> = text.lines().collect();
    assert_eq!(got.len(), want.len());
    let loops = want.iter().filter(|w| w.0 >= 300).count();
    assert!(want.len() - loops > 10_000 && loops > 5_000, "only {} comparisons, {loops} with loops", want.len());
    for ((i, args, v), g) in want.iter().zip(got) {
        assert_eq!(&v.to_string(), g, "{}{args:?}", fns[*i]);
    }
    println!("{} calls agree, {loops} with loops", want.len());
}

/// The body of a random function, with its parameters under other names.
fn renamed(f: &str, a: &str, b: &str) -> String {
    let body = &f[f.find('{').unwrap() + 1..];
    let mut out = String::new();
    for word in body.split_inclusive(|c: char| !c.is_alphanumeric()) {
        let name = word.trim_end_matches(|c: char| !c.is_alphanumeric());
        let new = match name {
            "a" => a,
            "b" => b,
            other => other,
        };
        out += new;
        out += &word[name.len()..];
    }
    out
}

/// A function that takes its two numbers from an object, in one of several
/// ways, and a caller that knows the object by a type with another order.
fn with_objects(r: &mut Rng, i: usize) -> String {
    let f = function(r, "f");
    let (head, body) = match i % 4 {
        0 => ("o: T", renamed(&f, "o.a", "o.b")),
        1 => ("{ b, a }: T", renamed(&f, "a", "b")),
        2 => ("{ a: b, b: a }: Readonly<T>", renamed(&f, "b", "a")),
        _ => {
            let body = renamed(&f, "o.a", "o.b");
            let at = body.find("  let x").unwrap();
            let rest = renamed(&format!("{{{}", &body[at..]).replace("o.a", "a").replace("o.b", "b"), "p", "q");
            ("o: { b: int; a: int }", format!("{}  const {{ b: q, a: p }} = o;\n{rest}", &body[..at]))
        }
    };
    format!(
        "{f}\nexport function g{i}({head}): int {{{body}\nexport function h{i}(w: W): int {{\n  ensures(r => true);\n  return g{i}(w.deep.t);\n}}\n",
    )
    .replacen("function f(", &format!("function f{i}("), 1)
}

fn at(p: &Program, name: String) -> usize {
    p.funcs.iter().position(|f| f.name == name).unwrap()
}

/// Every question about a function has to get the same answer in either form.
#[test]
fn objects_are_verified_like_their_fields() {
    let (mut r, mut smt) = (Rng(6), Smt::new(None));
    let (mut yes, mut no, mut open) = (0, 0, 0);
    // Products and quotients are slow to decide, and no different in objects.
    let linear = |f: &String| !["*", "/", "%", "idiv"].iter().any(|op| f.contains(op));
    let functions: Vec<_> = (0..4000).map(|i| (i, with_objects(&mut r, i))).filter(|f| linear(&f.1)).take(60).collect();
    for (i, f) in functions {
        let src = head("./proofonce.ts") + TYPES + &f;
        let p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
        let [f, g] = ["f", "g"].map(|n| vc::generate(&p, at(&p, format!("{n}{i}"))).obligations);
        assert_eq!(f.len(), g.len(), "{src}");
        for (f, g) in f.iter().zip(&g) {
            assert_eq!(f.fail, g.fail, "{src}");
            match (smt.check(&f.query, QUICK), smt.check(&g.query, QUICK)) {
                (Answer::Unsat, Answer::Unsat) => yes += 1,
                (Answer::Sat, Answer::Sat) => no += 1,
                (Answer::Unknown, _) | (_, Answer::Unknown) => open += 1,
                differ => panic!("{:?}: {differ:?}\n{src}", f.fail),
            }
        }
    }
    println!("{yes} proved and {no} refuted in both forms, {open} undecided");
    assert!(yes > 100 && no > 20 && open < yes / 2);
}

const TYPES: &str = "interface T { a: int; flag: boolean; b: int; label?: string }
interface Base { b: int; other: int }
interface U extends Base { flag: boolean; a: int }
type W = { count: int; deep: { t: U; b: int }; a: int };
";

/// The JavaScript value for one object, from the names of its variables.
fn object(p: &Program, i: usize, of: &str, args: &[i128]) -> String {
    let f = &p.funcs[i];
    let mut lines = String::from("(() => { const o = {};");
    for (&v, x) in f.params.iter().zip(args) {
        let Some(name) = f.vars[v].name.strip_prefix(&format!("{of}.")) else { continue };
        let path: Vec<&str> = name.split('.').collect();
        // A path without its last step is an object that has to exist.
        for n in 1..path.len() {
            write!(lines, " o.{0} ??= {{}};", path[..n].join(".")).unwrap();
        }
        let x = if f.vars[v].ty == Ty::Bool { (*x != 0).to_string() } else { x.to_string() };
        write!(lines, " o.{} = {x};", path.join(".")).unwrap();
    }
    lines + " return o; })()"
}

/// Runs the source in Node with one more line, and returns what it prints.
fn node(name: &str, src: &str, last: &str) -> Vec<String> {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("run.mts"), format!("{src}\n{last}\n")).unwrap();
    std::fs::write(dir.join("proofonce.ts"), front::RUNTIME).unwrap();
    let out = Command::new("node").arg(dir.join("run.mts")).output().expect("this test needs Node 23.6 or newer");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().lines().map(String::from).collect()
}

/// Several objects in one call, next to plain values and in another order.
#[test]
fn objects_in_one_call_are_not_mixed_up() {
    let small = |o: &str| format!("Math.abs({o}.a) <= 10 && Math.abs({o}.b) <= 10");
    let src = head("./proofonce.ts") + TYPES + &format!("
function mix(n: int, o: T, {{ b: y, flag, a: x }}: U, yes: boolean, p: {{ deep: {{ b: int }} }}): int {{
  requires({}); requires(Math.abs(n) <= 10 && Math.abs(x) <= 10 && Math.abs(y) <= 10 && Math.abs(p.deep.b) <= 10);
  const {{ a, b }} = o;
  return n + 100 * a + 10000 * b + 1000000 * x + 100000000 * y + 10000000000 * p.deep.b + (flag ? 1000000000000 : 0) + (yes ? 2000000000000 : 0) + (o.flag ? 4000000000000 : 0);
}}
function call(v: W, yes: boolean, w: W, n: int): int {{
  requires({}); requires({}); requires(Math.abs(n) <= 10 && Math.abs(v.deep.b) <= 10);
  return mix(n, w.deep.t, v.deep.t, yes, v);
}}", small("o"), small("v.deep.t"), small("w.deep.t"));
    let p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    assert!((0..2).all(|i| verify(&p, i, &mut Smt::new(None)).ok()));
    let f = at(&p, "call".into());
    let (mut calls, mut want) = (String::new(), vec![]);
    for args in interp::samples(&p, f, 300) {
        let plain = |name: &str| args[p.funcs[f].params.iter().position(|&v| p.funcs[f].vars[v].name == name).unwrap()];
        let [v, w] = ["v", "w"].map(|o| object(&p, f, o, &args));
        writeln!(calls, "call({v}, {}, {w}, {}),", plain("yes") != 0, plain("n")).unwrap();
        want.push(value(&p, f, &args).unwrap().to_string());
    }
    assert!(want.len() > 100, "only {}", want.len());
    assert_eq!(node("objects-mixed", &src, &format!("console.log([{calls}].join(\"\\n\"));")), want);
}

#[test]
fn objects_behave_like_their_fields() {
    let mut r = Rng(5);
    let mut src = head("./proofonce.ts") + TYPES;
    for i in 0..200 {
        src += &with_objects(&mut r, i);
    }
    let mut p = front::parse(&src).unwrap_or_else(|d| panic!("{:?}\n{src}", &d[..1]));
    for f in &mut p.funcs {
        f.ensures.clear();
    }
    let (mut calls, mut want) = (String::new(), vec![]);
    for i in 0..200 {
        let (f, h) = (at(&p, format!("f{i}")), at(&p, format!("h{i}")));
        let field = |name: &str| {
            p.funcs[h].params.iter().position(|&v| p.funcs[h].vars[v].name == name).unwrap()
        };
        let (a, b) = (field("w.deep.t.a"), field("w.deep.t.b"));
        for args in interp::samples(&p, h, 400) {
            let direct = value(&p, f, &[args[a], args[b]]);
            assert_eq!(value(&p, h, &args), direct, "{i}: {args:?}");
            if let Some(v) = direct {
                writeln!(calls, "[{i}, {}],", object(&p, h, "w", &args)).unwrap();
                want.push(v);
            }
        }
    }
    let list: Vec<String> = (0..200).map(|i| format!("h{i}")).collect();
    let last = format!(
        "const hs = [{}];\nconsole.log([{calls}].map(([i, w]) => String((hs as any)[i as number](w))).join(\"\\n\"));",
        list.join(",")
    );
    let got = node("objects", &src, &last);
    assert!(want.len() > 3000, "only {} comparisons", want.len());
    assert_eq!(got, want.iter().map(|v| v.to_string()).collect::<Vec<_>>());
    println!("{} calls agree", want.len());
}

/// A function that gives an object in one of many ways, and one that uses it.
fn giving(r: &mut Rng, i: usize) -> String {
    let (ab, abx) = (["a", "b"], ["a", "b", "x"]);
    let part = |r: &mut Rng| int(r, &abx, 1);
    let whole = |r: &mut Rng| match r.below(4) {
        0 => format!("{{ p: {}, deep: {{ q: {}, up: {} }} }}", part(r), part(r), cond(r, &abx, 1)),
        1 => format!("{{ ...s, p: {} }}", part(r)),
        2 => format!("{{ ...s, deep: {{ up: {}, ...s.deep, q: x }} }}", if r.below(9) == 0 { "true" } else { "x > 1" }).replace("up: x > 1, ", ""),
        _ => "s".to_string(),
    };
    let (one, two, three) = (whole(r), whole(r), whole(r));
    let last = if r.below(2) == 0 { format!("return {two};") } else { format!("return {} ? {two} : {three};", cond(r, &abx, 1)) };
    let ens = r.pick(&["r => r.p >= r.deep.q", "r => r.deep.up || r.p >= 0", "({ p, deep: { q: z } }) => p + z >= a", "r => r.p <= 1000 && r.p >= -1000", "({ deep }) => deep.q !== 7"]);
    let from = match r.below(4) {
        0 => format!("const t{{R}} = f{i}({}, b); return t.p + (t.deep.up ? t.deep.q : 0);", int(r, &ab, 1)),
        1 => format!("const {{ p, deep }} = f{i}(b, a); const {{ q, up }} = deep; return up ? p : q;"),
        2 => format!("return f{i}(a, b).deep.q - f{i}(b, a).p;"),
        _ => format!("const o = {{ m: f{i}(a, a), n: a }}; return h(o.m, {{ q: o.n, up: b > 0 }});"),
    };
    let ty = if r.below(2) == 0 { ": R" } else { "" };
    format!(
        "export function f{i}(a: int, b: int): R {{
  requires(Math.abs(a) <= 9 && Math.abs(b) <= 9);
  ensures({ens});
  const x = {};
  const s{ty} = {{ deep: {{ up: a > b, q: x }}, p: b }};
  if ({}) return {one};
  {last}
}}
export function g{i}(a: int, b: int): int {{
  requires(Math.abs(a) <= 9 && Math.abs(b) <= 9);
  ensures(r => {});
  {}
}}\n",
        int(r, &ab, 1),
        cond(r, &abx, 1),
        r.pick(&["r >= 0", "r >= -1000", "r !== 7", "true"]),
        from.replace("{R}", ty),
    )
}

const GIVEN: &str = "interface D { q: int; up: boolean } interface R { p: int; deep: D }
export function h(m: R, d: D): int { requires(Math.abs(m.p) <= 10000 && Math.abs(d.q) <= 9); ensures(r => r === m.p + d.q); return m.p + d.q; }\n";

#[test]
fn returned_objects_agree_with_node_and_their_proofs() {
    let (mut r, mut smt) = (Rng(8642), Smt::new(None));
    let mut src = head("./proofonce.ts") + GIVEN;
    let (mut accepted, mut tried) = (0, 0);
    while accepted < 160 {
        let f = giving(&mut r, accepted);
        tried += 1;
        if front::parse(&(head("./proofonce.ts") + GIVEN + &f)).is_ok() {
            src += &f;
            accepted += 1;
        }
    }
    assert!(tried < 400, "most of them are refused");
    let mut p = front::parse(&src).unwrap();
    let (mut proved, mut refuted) = (0, 0);
    for i in 1..p.funcs.len() {
        let report = verify(&p, i, &mut smt);
        if report.ok() {
            proved += 1;
            // A caller is proved with the contract of `f`, whether or not that holds.
            let mut alone = p.clone();
            alone.funcs.iter_mut().enumerate().filter(|f| f.0 != i).for_each(|f| f.1.ensures.clear());
            let relied = p.funcs[i].callees().iter().any(|&c| c != 0 && !verify(&p, c, &mut smt).ok());
            for a in interp::samples(&p, i, 500) {
                let end = interp::run(&alone, i, &a, 100);
                assert!(relied || end.is_ok(), "{a:?} {end:?}\n{}", p.funcs[i].name);
            }
        }
        refuted += report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))) as usize;
    }
    println!("{accepted} of {tried} accepted, {proved} proved, {refuted} refuted");
    assert!(proved > 40 && refuted > 40);

    let (mut calls, mut want) = (String::new(), vec![]);
    p.funcs.iter_mut().for_each(|f| f.ensures.clear());
    for i in 1..p.funcs.len() {
        for args in interp::samples(&p, i, 60) {
            if let Ok(v) = interp::run(&p, i, &args, 10) {
                writeln!(calls, "[{},{},{}],", p.funcs[i].name, args[0], args[1]).unwrap();
                want.push((i, args, v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")));
            }
        }
    }
    // Callers may pass objects with more fields than the type has.
    let wide = format!("{}interface A {{ p: int }} export function f(a: A, b: int): {{ p: int; q: int }} {{ requires(true); return {{ ...a, q: b }}; }}", head("./proofonce.ts"));
    front::parse(&wide).unwrap();
    assert_eq!(node("wide", &wide, "const r = f({ p: 1, q: 99 } as A, 5); console.log(r.p, r.q);"), ["1 5"]);

    let show = "const show = (r) => typeof r === \"object\" ? [r.p, r.deep.q, Number(r.deep.up)].map((x) => String(x + 0)).join(\" \") : String(r + 0);";
    let got = node("giving", &src, &format!("{show}\nconsole.log([{calls}].map(([f, a, b]) => show(f(a, b))).join(\"\\n\"));"));
    assert_eq!(got.len(), want.len());
    for ((i, args, want), got) in want.iter().zip(&got) {
        assert_eq!(want, got, "{}{args:?}\n{src}", p.funcs[*i].name);
    }
    assert!(want.len() > 5_000);
}

/// Where a function is must not make a difference to any question about it.
#[test]
fn files_do_not_change_the_questions() {
    let mut r = Rng(9753);
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("split");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("proofonce.ts"), front::RUNTIME).unwrap();
    let mut same = 0;
    for _ in 0..80 {
        let (all, h) = (giving(&mut r, 0), GIVEN.replace("interface", "export interface"));
        let one = head("./proofonce.ts") + &h + &all;
        let Ok(one) = front::parse(&one) else { continue };
        let (f, g) = all.split_at(all.find("export function g0").unwrap());
        std::fs::write(dir.join("h.ts"), head("./proofonce.ts") + &h).unwrap();
        std::fs::write(dir.join("f.ts"), format!("{}import type {{ R }} from \"./h\";\n{f}", head("./proofonce.ts"))).unwrap();
        let main = format!("{}import {{ h, type R }} from \"./h\";\nimport {{ f0 }} from \"./f.ts\";\n{g}", head("./proofonce.ts"));
        let files = proofonce::types::Files::around(&dir.join("main.ts"));
        let many = front::parse_at(&main, &files).unwrap_or_else(|d| panic!("{d:?}\n{main}"));
        assert_eq!(many.own, 1);
        for f in &many.funcs {
            let ask = |p: &Program| vc::generate(p, at(p, f.name.clone())).obligations.into_iter().map(|o| o.query).collect::<Vec<_>>();
            assert_eq!(ask(&one), ask(&many), "{}\n{main}", f.name);
            same += 1;
        }
    }
    assert!(same > 120, "{same}");
}

/// Quotients next to a half, up to the largest dividend that is accepted.
#[test]
fn rounding_agrees_with_node() {
    let mut r = Rng(1357);
    let src = format!("{}export function f(a: int, b: int): int {{ requires(true); return Math.round(a / b); }}", head("./proofonce.ts"));
    let p = front::parse(&src).unwrap();
    let (mut calls, mut want) = (String::new(), vec![]);
    while want.len() < 40_000 {
        let limit = [100, 1 << 30, 1 << 52][r.below(3)];
        let most = [10, 1 << 20, limit][r.below(3)];
        let b = 1 + r.below(most) as i128;
        let a = (2 * r.below(limit) as i128 / b + 1) * b / 2 + r.below(3) as i128 - 1;
        let (a, b) = (if r.below(2) == 0 { a } else { -a }, if r.below(2) == 0 { b } else { -b });
        if let Some(v) = value(&p, 0, &[a, b]) {
            writeln!(calls, "[{a},{b}],").unwrap();
            // JavaScript has a zero with a sign, which `String` hides.
            want.push((a, b, v));
        }
    }
    let got = node("rounding", &src, &format!("console.log([{calls}].map(([a, b]) => String(f(a, b))).join(\"\\n\"));"));
    assert_eq!(got.len(), want.len());
    for ((a, b, v), got) in want.iter().zip(&got) {
        assert_eq!(&v.to_string(), got, "{a} / {b}");
    }
    assert!(want.iter().filter(|w| w.0.abs() > 1 << 51).count() > 1000);
}

#[test]
fn constants_agree_with_node() {
    let mut r = Rng(77);
    let (mut code, mut names) = (String::new(), vec!["1".to_string(), "9007199254740991".into()]);
    for n in 0..300 {
        let known: Vec<&str> = names.iter().map(String::as_str).collect();
        let a = |r: &mut Rng| match r.below(3) {
            0 => r.pick(&["0", "2", "-7", "60", "1_000", "0x10", "1e6", "94906267"]).to_string(),
            _ => r.pick(&known).to_string(),
        };
        let (x, y) = (a(&mut r), a(&mut r));
        let op = r.pick(&["+", "-", "*"]);
        let value = if r.below(4) == 0 { format!("-({x} {op} {y})") } else { format!("({x}) {op} ({y})") };
        // Those with an unknown value would spoil all that use them.
        let new = format!("{code}const C{n} = {value};\n");
        let used = format!("{}{new}function f(a: int): int {{ requires(true); return C{n}; }}", head("./proofonce.ts"));
        if let Ok(p) = front::parse(&used) {
            writeln!(code, "const C{n} = {value};\nshow(C{n}, {});", interp::run(&p, 0, &[0], 10).unwrap()[0]).unwrap();
            names.push(format!("C{n}"));
        }
    }
    let script = format!("const show = (js, ours) => console.log(js === ours ? \"same\" : `${{js}} is not ${{ours}}`);\n{code}");
    let got = node("constants", "", &script);
    assert_eq!(got.len(), names.len() - 2);
    assert!(got.len() > 100 && got.iter().all(|l| l == "same"), "{got:?}");
}

/// Which assignments reach a function of the file is decided by the scopes of
/// JavaScript. What replaces it there must never be accepted here.
#[test]
fn scopes_agree_with_node() {
    let bindings = [
        "let half = 1;", "const half = 1;", "var half = 1;", "function half() {}", "class half {}",
        "for (let half = 0; half < 1; half++) {}", "for (var half = 0; half < 1; half++) {}",
        "for (const half of [1]) {}", "for (var half in { a: 1 }) {}",
        "try { throw 1; } catch (half) {}", "try { throw 1; } catch { var half = 1; }",
        "(function half() {})();", "((half) => half)(1);", "((a = 1) => { let half = a; })();",
        "{ let half = 1; }", "{ var half = 1; }", "const { half } = { half: 1 };", "let [half] = [1];", "",
    ];
    // `0` to `2` are places for the assignment, `B` one for the binding.
    let around = [
        "0; B 1;",
        "{ 0; B 1; } 2;",
        "if (true) { 0; B 1; } 2;",
        "switch (0, 1) { case 1: 1; B 2; }",
        "switch (1) { case 1: { B } case (0, 2): 1; }",
        "try { 0; B 1; } finally { 2; }",
        "try { throw 1; } catch (e) { 0; B 1; } 2;",
        "((x = 0) => { B 1; })(); 2;",
        "(function (x = 0) { B 1; })(); 2;",
        "(() => { 0; B 1; })(); 2;",
        "for (let i = (0, 0); i < 1; i++) { B 1; } 2;",
        "for (const x of [0]) { B 1; } 2;",
        "do { B 0; } while (1, false); 2;",
        "new (class { static { 0; B 1; } })(); 2;",
        "new (class { x = 0; constructor(y = 1) { B 2; } })();",
        "({ m(x = 0) { B 1; } }).m(); 2;",
        "a: { B 0; break a; } 1;",
    ];
    let mut cases = vec![];
    for b in bindings {
        for a in around {
            for place in ["0", "1", "2"] {
                let mut code = String::new();
                // Only digits that stand for a place, not those in the binding.
                let mut last = ' ';
                for (i, c) in a.char_indices() {
                    let next = a[i + 1..].chars().next().unwrap_or(' ');
                    let is_place = "([; ={".contains(last) || last == ' ';
                    match c {
                        'B' => code += b,
                        '0'..='2' if is_place && ";,)]".contains(next) && !a[..i].ends_with("throw ") && !a[..i].ends_with("case ") => {
                            code += if c.to_string() == place { "(half = 3)" } else { "0" };
                        }
                        c => code.push(c),
                    }
                    last = c;
                }
                if code.contains("(half = 3)") && !cases.contains(&code) {
                    cases.push(code);
                }
            }
        }
    }
    let list = serde_json::to_string(&cases).unwrap();
    let script = format!(r#"for (const code of {list}) {{
  const src = `export function half() {{ return "same"; }} function other() {{ ${{code}} }} try {{ other(); }} catch {{}} export const same = typeof half === "function" && half.toString().includes("same");`;
  try {{ console.log((await import("data:text/javascript," + encodeURIComponent(src))).same ? "same" : "replaced"); }} catch (e) {{ console.log(e.name); }}
}}"#);
    let got = node("scopes", "", &script);
    assert_eq!(got.len(), cases.len());
    let (mut replaced, mut accepted) = (0, 0);
    for (code, got) in cases.iter().zip(&got) {
        let src = format!("{}export function half(n: int): int {{ requires(n >= 0); return idiv(n, 2); }}\nfunction other() {{ {code} }}\n", head("./proofonce.ts"));
        let ok = front::parse(&src).is_ok();
        assert!(!(ok && got == "replaced"), "{code}");
        replaced += (got == "replaced") as usize;
        accepted += ok as usize;
    }
    println!("{} cases, {replaced} replace the function, {accepted} are accepted", cases.len());
    assert!(replaced > 100 && accepted > 100);
}

/// `&`, `|`, `^`, `~` and shifts, also of numbers that have more than 32 bits.
fn bitwise(r: &mut Rng, name: &str) -> String {
    fn int(r: &mut Rng, depth: usize) -> String {
        if depth == 0 || r.below(5) == 0 {
            return r.pick(&["a", "a", "s.length", "xs.length", "1", "2", "5", "6", "255", "-1", "-6", "4294967295", "2147483648", "4294967301"]).to_string();
        }
        let d = depth - 1;
        match r.below(8) {
            0 => format!("(~{})", int(r, d)),
            1 => format!("({} {} {})", int(r, d), r.pick(&["<<", ">>", ">>>"]), r.pick(&["1", "3", "31", "s.length", "33", "0", "xs.length"])),
            2 => format!("(a > 0 ? {} : {})", int(r, d), int(r, d)),
            _ => format!("({} {} {})", int(r, d), r.pick(&["&", "|", "^", "&", "|"]), int(r, d)),
        }
    }
    let body = match r.below(3) {
        0 => format!("  let m = {};\n  m {} {};\n  return String(m);\n", int(r, 2), r.pick(&["|=", "&=", "^=", "<<=", ">>=", ">>>="]), int(r, 1)),
        1 => format!("  const p = {};\n  return ({} {} {}) === 0 ? \"no\" : String(p);\n", int(r, 1), r.pick(&["p", "p", "a"]), r.pick(&["&", "|", "^"]), int(r, 1)),
        _ => format!("  return String({});\n", int(r, 3)),
    };
    let (x, y) = (int(r, 1), int(r, 1));
    let claim = match r.below(6) {
        0 => format!("r === String({})", int(r, 2)),
        1 => format!("r === \"no\" || r !== \"{}\"", r.pick(&["0", "1", "-1", "7"])),
        2 => format!("(({x} | {y}) & {x}) === ({x} | 0)"),
        3 => format!("(({x} ^ {y}) ^ {y}) === ({x} | 0) || a > 9"),
        4 => format!("({x} & {y}) <= {} || r === \"0\"", r.pick(&["255", "a", "2147483647"])),
        _ => format!("({x} & {}) {} {}", r.pick(&["7", "1", "-2", "a"]), r.pick(&["<=", ">=", "==="]), r.pick(&["7", "0", "1"])),
    };
    let given = r.pick(&["a >= 0 && a < 100", "a > -9 && a < 9", "a === a", "a > 4294967290 && a < 4294967400", "(a & 4) !== 0"]);
    format!("export function {name}(s: string, t: string, a: int, xs: string[], k: \"b\" | \"c\"): string {{\n  requires({given} && s.length < 9 && xs.length < 5);\n  ensures(r => {claim});\n{body}}}\n")
}

#[test]
fn bits_agree_with_node() {
    texts_agree_with_node("bits", 404, bitwise);
}

#[test]
fn proofs_about_bits_survive_execution() {
    soundness(3404, 80, bitwise);
}

/// Fractions that are rounded in the end: `Math.round((a / 100) * 7)`.
fn fractions(r: &mut Rng, name: &str) -> String {
    fn real(r: &mut Rng, depth: usize) -> String {
        if depth == 0 {
            return r.pick(&["a", "a", "a", "s.length", "0.1", "0.29", "1.2", "0.5", "1.005", "3", "100", "7", "-0.3"]).to_string();
        }
        let d = depth - 1;
        match r.below(6) {
            0 | 1 => format!("({} / {})", real(r, d), r.pick(&["100", "3", "7", "8", "(t.length + 1)", "0.7", "-9"])),
            2 => format!("({} {} {})", real(r, d), r.pick(&["+", "-"]), real(r, d)),
            _ => format!("({} * {})", real(r, d), real(r, r_low(d))),
        }
    }
    fn r_low(d: usize) -> usize {
        d.saturating_sub(1)
    }
    let round = |r: &mut Rng, d: usize| {
        let how = r.pick(&["round", "round", "floor", "ceil", "trunc"]);
        format!("Math.{how}({})", real(r, d))
    };
    let (x, y) = (round(r, 3), round(r, 2));
    let body = match r.below(3) {
        0 => format!("  const n = {x};\n  return String(n + {y});\n"),
        1 => format!("  return {x} > {} ? \"more\" : String({y});\n", r.pick(&["0", "a", "10", "-1"])),
        _ => format!("  return String({x});\n"),
    };
    let claim = match r.below(4) {
        0 => format!("r === String({x})"),
        1 => format!("{x} {} {}", r.pick(&["<=", ">=", "===", "!=="]), r.pick(&["a", "0", "a * 2", "100"])),
        2 => format!("{y} - {x} {} {}", r.pick(&["<=", ">="]), r.pick(&["0", "a", "-5"])),
        _ => format!("Math.floor(a * 0.5) <= {}", r.pick(&["a", "Math.round(a * 0.5)", "Math.ceil(a / 2)"])),
    };
    let given = r.pick(&["a >= 0 && a <= 100", "a >= 0 && a < 1000", "a > -50 && a < 50", "a >= 0 && a < 1000000000", "a === a"]);
    format!("export function {name}(s: string, t: string, a: int, xs: string[], k: \"b\" | \"c\"): string {{\n  requires({given} && s.length < 9 && t.length < 9);\n  ensures(r => {claim});\n{body}}}\n")
}

#[test]
fn fractions_agree_with_node() {
    texts_agree_with_node("fractions", 505, fractions);
}

#[test]
fn proofs_about_fractions_survive_execution() {
    soundness(3505, 80, fractions);
}
