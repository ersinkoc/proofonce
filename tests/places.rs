//! `list[i]`, loops that count through a list, and `list.slice(0, n)`.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, assert, isInt, idiv } from \"./proofonce.ts\";
interface Item { price: int; qty: int; on: boolean; at: Date }
function id(n: int): int { requires(n > 0); ensures(r => r === n); return n; }\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{code}\n{d:?}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

fn refused(code: &str) -> String {
    match front::parse(&format!("{HEAD}{code}")) {
        Ok(_) => panic!("must be refused: {code}"),
        Err(d) => d[0].msg.clone(),
    }
}

#[test]
fn items_are_read_by_their_place() {
    for code in [
        "function f(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); return xs[0]; }",
        "function f(xs: int[], i: int): int { requires(i >= 0 && i < xs.length && xs.every(x => x > 5)); ensures(r => r > 5); return xs[i]; }",
        "function f(xs: int[]): int { ensures(r => r === 0 || xs.some(x => x === r)); if (xs.length === 0) return 0; return xs[xs.length - 1]; }",
        "function f(ls: Item[], i: int): int { requires(i >= 0 && i < ls.length && ls.every(l => l.qty === 2 && l.price > 0 && l.price < 100)); ensures(r => r === 2 * ls[i].price); const l = ls[i]; const { price } = ls[i]; return l.qty * price; }",
        // The value stays, also if the place changes.
        "function f(xs: int[]): boolean { requires(xs.length > 1); ensures(r => r); let i = 0; const first = xs[i]; i = 1; return first === xs[0]; }",
        "function f(xs: int[]): boolean { requires(xs.length > 0 && xs.every(x => x >= xs[0])); ensures(r => r); return !xs.some(x => x < xs[0]); }",
        "function g(l: Item): int { requires(l.price > 0); ensures(r => r > 0); return l.price; } function f(ls: Item[]): int { requires(ls.length > 2 && ls.every(l => l.price > 0)); ensures(r => r > 0); return g(ls[2]); }",
        // The mark says nothing when the code runs.
        "function f(xs: int[], ls: Item[]): int { requires(xs.length > 0 && ls.length > 0 && xs[0]! > 1); ensures(r => r === xs[0]! || r === ls[0]!.price); const l = ls[0]!; const { price } = ls[0]!; if (price !== l.price) return 0; return l.on ? (xs[0])! : id(xs[0]!); }",
        "const N = 2; function f(xs: int[]): int { requires(xs.length > N); ensures(r => r === xs[2]); return xs[N]; }",
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn counting_through_a_list_is_like_for_of() {
    for code in [
        "function f(ls: Item[]): int { requires(ls.length <= 1000 && ls.every(l => l.price >= 0 && l.price <= 1000 && l.qty > 0 && l.qty < 10)); ensures(r => r === ls.reduce((s, l) => s + l.price * l.qty, 0)); let s = 0; for (let i = 0; i < ls.length; i++) { s += ls[i].price * ls[i].qty; } return s; }",
        "function f(xs: int[], a: int): int { ensures(r => r === -1 ? !xs.some(x => x === a) : r >= 0 && r < xs.length && xs[r] === a); for (let i = 0; i < xs.length; i++) { if (xs[i] === a) return i; } return -1; }",
        "function f(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x <= r)); let max = xs[0]; for (let i = 0; i < xs.length; i++) { const x = xs[i]; if (x > max) max = x; } return max; }",
        "function f(xs: int[], n: int): int { requires(n >= 0 && n <= xs.length && xs.length < 100 && xs.every(x => x >= 0 && x < 9)); ensures(r => r === xs.slice(0, n).reduce((s, x) => s + x, 0)); let s = 0; for (let i = 0; i < n; i++) { s += xs[i]; } return s; }",
        // By hand, from the second item on.
        "function f(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x >= r)); let low = xs[0]; for (let i = 1; i < xs.length; i++) { invariant(() => xs.slice(0, i).every(x => x >= low)); if (xs[i] < low) low = xs[i]; } return low; }",
        "function f(xs: int[]): boolean { ensures(r => r); let i = 0; while (i < xs.length) { invariant(() => i >= 0 && i <= xs.length && xs.slice(0, i).filter(x => x > 0).length <= i); decreases(() => xs.length - i); i++; } return true; }",
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn wrong_places_and_claims_are_refuted() {
    for (code, fail) in [
        ("function f(xs: int[]): int { ensures(r => true); return xs[0]; }", Fail::Place),
        ("function f(xs: int[]): int { ensures(r => true); return xs[0]!; }", Fail::Place),
        ("function f(ls: Item[]): int { ensures(r => true); const l = ls[1]!; return 1; }", Fail::Place),
        ("function f(xs: int[], i: int): int { requires(i < xs.length); ensures(r => true); return xs[i]; }", Fail::Place),
        ("function f(xs: int[]): int { ensures(r => true); let s = 0; for (let i = 0; i <= xs.length; i++) { if (xs[i] > 3) s = 1; } return s; }", Fail::Place),
        ("function f(xs: int[]): int { ensures(r => true); for (let i = 0; i < xs.length; i++) { if (xs[i] > xs[i + 1]) return i; } return 0; }", Fail::Place),
        ("function f(xs: int[]): int { requires(xs[0] > 1); ensures(r => r > 1); return xs[0]; }", Fail::Place),
        ("function f(xs: int[]): int { ensures(r => xs[r] === 1); return 0; }", Fail::Place),
        ("function f(xs: int[], n: int): boolean { requires(n > 0); ensures(r => true); return xs.slice(0, n).every(x => x > 1); }", Fail::Place),
        ("function f(ls: Item[]): int { ensures(r => true); const l = ls[1]; return 1; }", Fail::Place),
        ("function f(ls: Item[]): int { ensures(r => true); const { price } = ls[1]; return 1; }", Fail::Place),
        ("function f(xs: int[], a: int): int { requires(xs.length > 3); ensures(r => true); return xs[id(a)]; }", Fail::CallRequires(0, 0)),
        ("function f(xs: int[]): int { requires(xs.length > 1); ensures(r => r === xs[1]); return xs[0]; }", Fail::Ensures(0)),
        ("function f(xs: int[], a: int): int { ensures(r => r === -1 ? !xs.some(x => x === a) : xs[r] === a); for (let i = 0; i < xs.length; i++) { if (xs[i] === a) return i; return -1; } return -1; }", Fail::Ensures(0)),
        // From the second item on, the first one was never seen.
        ("function f(xs: int[]): int { ensures(r => xs.every(x => x <= r)); let max = 0; for (let i = 1; i < xs.length; i++) { if (xs[i] > max) max = xs[i]; } return max; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { requires(xs.length < 9 && xs.every(x => x > 0 && x < 9)); ensures(r => r === xs.reduce((s, x) => s + x, 0)); let s = 0; for (let i = 0; i < xs.length - 1; i++) { s += xs[i]; } return s; }", Fail::Ensures(0)),
    ] {
        let r = reports(code).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == fail && matches!(p.verdict, Verdict::Refuted(_) | Verdict::Suspect { .. })), "{code}\n{r:?}");
    }
}

#[test]
fn long_lists_are_run_as_they_are() {
    let three = |n: usize| format!("function f(xs: int[], on: boolean, ls: Item[]): int {{ requires(xs.length > {n} && ls.length > {n}); ensures(r => r === 0); return on && xs[{n}] === 5 && xs[{n} - 1] === 4 && ls[{n}].qty === 3 && ls[{n}].on ? 1 : 0; }}");
    for n in [20, 900] {
        let r = reports(&three(n)).pop().unwrap();
        assert!(matches!(r.problems[0].verdict, Verdict::Refuted(_)), "{n}: {r:?}");
    }
    // Too long to look at, which is no proof either.
    let r = reports(&three(5000)).pop().unwrap();
    assert!(!r.ok() && r.problems.iter().all(|p| p.fail == Fail::Ensures(0)), "{r:?}");
}

#[test]
fn computed_places_are_never_dropped() {
    for (code, part) in [
        ("function f(ds: { at: Date }[], a: int): int { requires(true); const d = ds[id(a)]; return 1; }", "none of the fields"),
        ("function g(d: { at: Date }): int { requires(true); return 1; } function f(ls: Item[], a: int): int { requires(true); return g(ls[id(a)]); }", "none of the fields"),
        ("interface D { at: Date } interface N { p: int; d: D } function g(o: { x: int; d: D }): int { requires(true); return o.x; } function f(ls: Item[]): int { requires(true); return g({ x: 1, d: ls[5] }); }", "none of the fields"),
        ("interface D { at: Date } interface N { p: int; d: D } function f(ls: Item[]): int { requires(true); const d: D = ls[5]; return 1; }", "none of the fields"),
        ("interface D { at: Date } interface N { p: int; d: D } function f(ls: Item[]): int { requires(true); const o: { x: int; d: D } = { x: 1, d: ls[5] }; return o.x; }", "none of the fields"),
        ("interface D { at: Date } interface N { p: int; d: D } function f(ls: Item[]): int { requires(true); const o = { x: 1, d: ls[5].at }; return o.x; }", "Date"),
        ("interface D { at: Date } interface N { p: int; d: D } function f(ls: N[]): int { requires(true); const o = { x: 1, d: ls[5].d }; return o.x; }", "none of the fields"),
        ("interface D { at: Date } interface N { p: int; d: D } function g(o: { x: int; d: D }): int { requires(true); return o.x; } function f(ls: Item[]): int { requires(true); return g({ x: ls[0].price, d: ls[5] }); }", "none of the fields"),
        ("function f(ls: { price: int }[], a: int): int { requires(true); const l = { ...ls[id(a)], price: 1 }; return l.price; }", "has a name"),
        ("function f(ls: Item[], a: int): int { requires(true); const {} = ls[id(a)]; return 1; }", "at least one field"),
        ("function f(xs: int[]): int { requires(true); return xs.every(x => xs[x] > 1) ? 1 : 0; }", "depends on the item"),
        ("function f(xs: int[]): int { requires(true); xs[0] = 1; return 1; }", ""),
        ("function f(xs: int[]): int { requires(true); xs[0]! = 1; return 1; }", ""),
        ("function f(xs: int[], a: int): int { requires(true); return a!; }", ""),
        ("function f(ds: { at: Date }[], a: int): int { requires(true); const d = ds[id(a)]!; return 1; }", "none of the fields"),
        ("function f(xs: int[]): int { requires(true); xs[0]++; return 1; }", ""),
        ("function f(xs: int[]): int { requires(true); return xs?.[0]; }", ""),
        ("function f(xs: int[], t: \"a\"): int { requires(true); return xs[t]; }", "expected `int`"),
        ("function f(ls: Item[]): int { requires(true); return ls[0]; }", "use its fields"),
        ("function f(xs: int[]): int { requires(true); return xs.slice(1, 2).length; }", ""),
        ("function f(xs: int[]): boolean { requires(true); return xs.slice(1, 2).every(x => x > 1); }", "slice(0, n)"),
        ("function f(xs: int[]): boolean { requires(true); return xs.slice(0).every(x => x > 1); }", "slice(0, n)"),
        ("function f(xs: int[]): int { requires(true); return xs.at(0.5)!; }", ""),
    ] {
        let msg = refused(code);
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}

#[test]
fn a_loop_that_jumps_through_a_list_ends_the_proof_search() {
    // One item names the place of another one.
    let r = reports("function f(xs: int[]): int { ensures(r => r >= 0); for (const x of xs) { if (x >= 0 && x < xs.length && xs[x] === 3) return x; } return 0; }");
    assert!(r[1].ok(), "{r:?}");
    let r = reports("function f(xs: int[]): int { ensures(r => r >= 0); for (let i = 0; i < xs.length; i++) { const x = xs[i]; if (x >= 0 && x < xs.length && xs[x] === 3) return x; } return 0; }");
    assert!(r[1].ok(), "{r:?}");
}
