//! Lists as parameters: `length`, `every`, `some` and `filter(...).length`.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, isInt, idiv } from \"./proofonce.ts\";
interface Ship { id: string; size: int; isSunk: boolean; kind: \"big\" | \"small\"; hits: int[]; at: { x: int } }\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{code}\n{d:?}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

fn fails(code: &str) -> Vec<Fail> {
    reports(code).pop().unwrap().problems.iter().map(|p| p.fail).collect()
}

fn proved(code: &str) {
    let r = reports(code);
    assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
}

fn refused(code: &str) -> String {
    match front::parse(&format!("{HEAD}{code}")) {
        Ok(_) => panic!("must be refused: {code}"),
        Err(d) => d[0].msg.clone(),
    }
}

// `ships: { hits: int[] }[]` has lists in lists.
const S: &str = "type S = { size: int; isSunk: boolean; kind: \"big\" | \"small\"; name: number; at: { x: int } }; ";

#[test]
fn questions_about_lists_are_answered() {
    for code in [
        "function f(ships: S[]): boolean { ensures(r => r === (ships.length > 0 && !ships.some(s => !s.isSunk))); return ships.length > 0 && ships.every(ship => ship.isSunk); }",
        "function f(ships: S[]): int { ensures(r => r >= 0 && r <= ships.length); ensures(r => (r === 0) === ships.every(s => s.isSunk)); return ships.filter((ship) => !ship.isSunk).length; }",
        "function f(c: { x: int; y: int }, all: { x: int; y: int }[]): boolean { ensures(r => r || all.every(o => o.x !== c.x || o.y !== c.y)); return all.some(({ x, y }) => x === c.x && y === c.y); }",
        "function f(xs: int[], a: int): boolean { requires(xs.every(x => x > a)); ensures(r => r); return xs.every(x => x >= a) && !xs.some(x => x === a); }",
        "function f(xs: readonly int[]): int { requires(xs.length <= 5); ensures(r => r <= 10); return xs.length * 2; }",
        "function f(xs: Array<int>, ys: ReadonlyArray<boolean>): int { ensures(r => r >= 0); return xs.length + ys.length; }",
        "function f(ts: (\"a\" | \"b\")[]): boolean { ensures(r => r); return ts.every(t => t === \"a\" || t === \"b\"); }",
        "function f(ships: S[]): boolean { requires(ships.every(s => s.at.x > 2 && s.kind === \"big\")); ensures(r => !r); return ships.some(s => s.at.x === 1 || s.kind === \"small\"); }",
        "function f(g: { ships: S[]; n: int }): int { ensures(r => r <= g.ships.length); const { ships } = g; const all = ships; return all.filter(s => s.size > g.n).length; }",
        "function f({ ships, n }: { ships: S[]; n: int }): boolean { requires(ships.every(s => s.size < n)); ensures(r => !r); return ships.some(s => s.size === n); }",
        // Values from outside, also those that change.
        "function f(xs: int[], a: int): boolean { requires(a < 100 && xs.every(x => x > 100)); ensures(r => r); let low = a; low = Math.min(low, 5); return xs.every(x => x > low); }",
        "function f(xs: int[]): int { requires(xs.every(x => x !== 0 && x > -100)); ensures(r => r === xs.length); return xs.filter(x => 100 % x <= 100).length; }",
        "function g(xs: int[]): boolean { requires(xs.every(x => x > 0)); ensures(r => r === xs.some(x => x > 5)); return !xs.every(x => x <= 5); } function f(ys: int[]): boolean { requires(ys.every(y => y > 7) && ys.length > 0); ensures(r => r); return g(ys); }",
    ] {
        proved(&format!("{S}{code}"));
    }
}

#[test]
fn wrong_answers_are_refuted() {
    for (code, fail) in [
        // Nothing holds for an empty list, and everything does.
        ("function f(ships: S[]): boolean { ensures(r => ships.length > 0 || !r); return ships.every(s => s.isSunk); }", Fail::Ensures(0)),
        ("function f(xs: int[]): boolean { requires(xs.some(x => x > 5)); ensures(r => r); return xs.every(x => x > 5); }", Fail::Ensures(0)),
        ("function f(xs: int[]): boolean { requires(!xs.every(x => x > 5)); ensures(r => r); return xs.every(x => x <= 5); }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => r === 0 || r === xs.length); return xs.filter(x => x > 5).length; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => r < 3); return xs.length; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => true); return xs.filter(x => x * 2 > 5).length; }", Fail::Overflow),
        ("function f(xs: int[]): boolean { ensures(r => true); return xs.every(x => 5 % x === 1); }", Fail::DivByZero),
        ("function f(xs: int[]): boolean { requires(xs.every(x => 5 % x === 1)); ensures(r => true); return true; }", Fail::DivByZero),
        ("function g(xs: int[]): boolean { requires(xs.every(x => x > 0)); ensures(r => true); return true; } function f(ys: int[]): boolean { requires(ys.every(y => y >= 0)); ensures(r => true); return g(ys); }", Fail::CallRequires(0, 0)),
        // A field with this name says nothing about a list.
        ("function f(o: { length: int }): int { ensures(r => r >= 0); return o.length; }", Fail::Ensures(0)),
    ] {
        let r = reports(&format!("{S}{code}")).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == fail && matches!(p.verdict, Verdict::Refuted(_))), "{code}\n{r:?}");
    }
}

/// `every` on the left, on the right, and turned around: with what is known in
/// one direction only, all of these would be proved.
#[test]
fn both_directions_are_kept_apart() {
    let every = "xs.every(x => x > 5)";
    let weird = [
        format!("!{every}"), format!("{every} === false"), format!("({every} ? false : true)"), format!("!({every} || false)"),
        format!("({every}) !== true"), format!("!!!{every}"), "xs.some(x => x <= 5)".into(), "xs.filter(x => x > 5).length < xs.length".into(), "xs.filter(x => x <= 5).length !== 0".into(),
    ];
    for not in &weird {
        // One item is not above 5, but nobody knows which.
        assert!(!fails(&format!("function f(xs: int[]): boolean {{ requires({not}); ensures(r => r); return xs.every(x => x <= 5); }}")).is_empty(), "{not}");
        assert!(!fails(&format!("function f(xs: int[]): boolean {{ requires({not} || xs.length > 2); ensures(r => !r); return {every}; }}")).is_empty(), "{not}");
        proved(&format!("function f(xs: int[]): boolean {{ requires({not}); ensures(r => r); return xs.some(x => x < 6) && xs.length > 0; }}"));
        proved(&format!("function f(xs: int[]): boolean {{ ensures(r => r === ({not})); return !{every}; }}"));
        let r = &reports(&format!("function f(xs: int[]): int {{ requires({not}); requires({every}); return 1; }}"))[0];
        assert_eq!(r.feasible, Some(false), "{not}");
    }
}

#[test]
fn impossible_conditions_are_noticed() {
    for no in ["xs.length > 0 && xs.every(x => x > 5 && x < 5)", "xs.length < 0", "xs.length > 4294967295", "xs.filter(x => x > 1).length > xs.length", "xs.some(x => x > 5) && xs.every(x => x < 5)"] {
        let r = &reports(&format!("function f(xs: int[]): int {{ requires({no}); return 1; }}"))[0];
        assert_eq!(r.feasible, Some(false), "{no}");
    }
    // The conditions of one function say nothing about another list.
    assert!(!fails("function f(xs: int[], ys: int[]): boolean { requires(xs.every(x => x > 5)); ensures(r => r); return ys.every(y => y > 5); }").is_empty());
}

#[test]
fn loops_keep_what_is_known_about_lists() {
    proved("function f(xs: int[], n: int): int { requires(n >= 0 && n < 9 && xs.every(x => x > n)); ensures(r => r === n); let last = 0; for (let i = 0; i < n; i++) { invariant(() => last === i); invariant(() => i >= 0 && i <= n && xs.every(x => x > i)); last = i + 1; } return last; }");
    assert!(!fails("function f(xs: int[], n: int): int { requires(n >= 0 && n < 9 && xs.every(x => x > 3)); ensures(r => r === n); let last = 0; for (let i = 0; i < n; i++) { invariant(() => last === i); invariant(() => i >= 0 && i <= n && xs.every(x => x > i)); last = i + 1; } return last; }").is_empty());
    assert!(!fails("function f(xs: int[], n: int): boolean { requires(n > 0 && n < 9); ensures(r => r); let last = 0; const all = xs.every(x => x > last); for (let i = 0; i < n; i++) { last = i + 1; } return all === xs.every(x => x > last); }").is_empty());
}

const SAME: &str = "interface C { x: int; y: int; z?: int }
function same(a: C, b: C): boolean { ensures(r => r === (a.x === b.x && a.y === b.y)); return a.x === b.x && a.y === b.y; }
function ratio(a: int, b: int): int { requires(b > 0 && a >= 0 && a < 1000); ensures(r => r >= 0 && r <= 1000); ensures(r => a !== 0 || r === 0); return idiv(a, b); }
function big(a: int): boolean { ensures(r => !r || a > 100); return a > 200; }
";

#[test]
fn functions_are_called_for_each_item() {
    for code in [
        "function f(c: C, all: C[]): boolean { ensures(r => r === !all.every(o => o.x !== c.x || o.y !== c.y)); return all.some(o => same(o, c)); }",
        "function f(c: C, all: C[]): boolean { ensures(r => r === all.some(o => o.x === c.x && o.y === c.y)); for (const o of all) { if (same(o, c)) return true; } return false; }",
        "function f(c: C, all: C[]): int { ensures(r => r === all.filter(o => o.x === c.x && o.y === c.y).length); let n = 0; for (const o of all) { if (same(c, o)) n++; } return n; }",
        "function f(xs: int[]): boolean { ensures(r => !r || xs.every(x => x > 100)); return xs.every(big); }",
        "function f(xs: int[]): int { requires(xs.length < 100 && xs.every(x => x >= 0 && x < 1000)); ensures(r => r <= 100_000); return xs.reduce((s, x) => s + ratio(x, 2), 0) > 5 ? 1 : 0; }",
        // The same call gives the same.
        "function f(a: int): boolean { ensures(r => r); return big(a) === big(a); }",
        "function f(xs: int[]): boolean { ensures(r => r); return xs.every(big) === !xs.some(x => !big(x)); }",
    ] {
        proved(&format!("{SAME}{code}"));
    }
    for (code, fail) in [
        // Only the contract counts: it does not say when `big` is true.
        ("function f(xs: int[]): boolean { requires(xs.length > 0 && xs.every(x => x > 150)); ensures(r => r); return xs.every(big); }", Fail::Ensures(0)),
        ("function f(xs: int[]): boolean { requires(xs.length < 9); ensures(r => true); return xs.every(x => ratio(x, 2) > 1); }", Fail::CallRequires(1, 0)),
        ("function f(xs: int[]): boolean { requires(xs.every(x => x >= 0 && x < 1000)); ensures(r => true); return xs.every(x => ratio(1, x) > 1); }", Fail::CallRequires(1, 0)),
        ("function f(c: C, all: C[]): boolean { ensures(r => r === all.every(o => o.x === c.x)); return all.every(o => same(o, c)); }", Fail::Ensures(0)),
    ] {
        let r = reports(&format!("{SAME}{code}")).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == fail), "{code}\n{r:?}");
    }
    // The promise of `cap` cannot be kept for a number that is too large. That
    // must not become a fact about `n` when the call never happens.
    let cap = "function cap(a: int): int { ensures(r => r >= a); return a; }";
    for code in [
        "function f(xs: int[], n: int): boolean { requires(xs.length === 0); ensures(r => r); const none = xs.every(x => cap(n * n) > x); return none && n < 100_000_000; }",
        "function f(xs: int[], n: int): boolean { requires(xs.length === 0); ensures(r => r); for (const x of xs) { if (cap(n * n) > x) return false; } return n < 100_000_000; }",
        "function f(xs: int[], n: int): boolean { requires(xs.length === 0); ensures(r => r); let s = 0; for (const x of xs) { s += cap(n * n * n); } return n < 100_000_000; }",
        "function f(xs: int[], n: int): boolean { requires(xs.length === 0); ensures(r => r); const s = xs.reduce((s, x) => s + cap(n * n), 0); return s === 0 && n < 100_000_000; }",
        // Nor can it hide that the argument is too large.
        "function f(xs: int[]): int { ensures(r => r >= 0); let m = 0; for (const x of xs) { m = Math.max(m, cap(x + 1)); } return m; }",
        "function f(xs: int[]): int { ensures(r => true); for (const x of xs) { if (cap(x + 1) === 5) return 1; } return 0; }",
        "function f(xs: int[]): int { requires(xs.length < 9); ensures(r => true); return xs.reduce((a, x) => a + (cap(x + 1) > 0 ? 1 : 0), 0); }",
        "function f(xs: int[], n: int): int { ensures(r => r === 0); const b = n < 9007199254740991 && xs.every(x => cap(n + 1) > x); return n === 9007199254740991 ? 1 : 0; }",
    ] {
        let r = reports(&format!("{cap}{code}")).pop().unwrap();
        assert!(!r.ok() && r.feasible == Some(true), "{code}\n{r:?}");
    }
    // A call that is not allowed says nothing, and cannot help a proof.
    let r = reports(&format!("{SAME}function f(xs: int[]): boolean {{ ensures(r => r); return !xs.some(x => ratio(x, 0) > 1000); }}")).pop().unwrap();
    assert!(!r.ok());
}

#[test]
fn other_uses_are_refused() {
    for (code, part) in [
        ("return xs[0];", ""), ("return xs[a];", ""), ("xs.push(1); return 1;", ""), ("xs[0] = 1; return 1;", ""), ("xs.length = 0; return 1;", "cannot be changed"),
        ("const ys = xs; ys.sort(); return 1;", ""), ("let ys = xs; return 1;", ""), ("return xs.every((x, i) => x > i) ? 1 : 2;", "only the form"), ("return xs.every(x => { return x > 1; }) ? 1 : 2;", "only the form"),
        ("return xs.every(x => ys.some(y => y === x)) ? 1 : 2;", "for each item"), ("return xs?.every(x => x > 1) ? 1 : 2;", ""),
        ("return xs.every?.(x => x > 1) ? 1 : 2;", ""), ("return xs.every(ok2) ? 1 : 2;", "only the form"), ("return xs.every(both) ? 1 : 2;", "one item"), ("return xs.every(whole) ? 1 : 2;", "one item"), ("return xs.every(x => long(xs)) ? 1 : 2;", "takes a list"), ("const ok = 1; return xs.every(ok) ? 1 : 2;", "only the form"), ("return xs.some(x => recursive(x)) ? 1 : 2;", ""),
        ("return xs.every((x = 1) => x > 1) ? 1 : 2;", "only the form"),
        ("return xs.every((...x) => true) ? 1 : 2;", "only the form"), ("return xs.every(async x => x > 1) ? 1 : 2;", "only the form"), ("return xs.every(x => x > 1, 5) ? 1 : 2;", "only the form"),
        ("return xs.every(x => x) ? 1 : 2;", "boolean"), ("return xs.filter(x => x > 1).filter(x => x < 5).length;", ""), ("return xs.filter(x => x > 1)[0];", ""), ("return xs === ys ? 1 : 2;", "list"),
        ("return xs.map(x => x + 1).length;", ""), ("let n = 0; return xs.every(x => (n = x) > 1) ? 1 : 2;", ""), ("return xs.every(x => x++ > 1) ? 1 : 2;", ""), ("return xs.length2;", "list"),
        ("return x;", "not a parameter") , ("const b = xs.every(x => x > 1); return x;", "not a parameter"),
    ] {
        let msg = refused(&format!("function ok(a: int): boolean {{ requires(a > 0); return true; }} function both(a: int, b: int = 1): boolean {{ requires(a > 0); return true; }} function whole(a: int): int {{ requires(a > 0); return a; }} function long(xs: int[]): boolean {{ requires(xs.length > 0); return true; }} function f(xs: int[], ys: int[], a: int): int {{ requires(a > 0); {code} }}"));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
    assert!(refused("function f(xs: int[]): int[] { requires(true); return xs; }").contains("returning lists"));
    assert!(refused("function f(xs: number[]): int { requires(true); return xs.length; }").contains("fraction"));
    assert!(refused("function f(xs: Ship[]): int { requires(true); return xs.length; }").contains("lists in lists"));
    assert!(refused("function g(xs: { a: int }[]): int { requires(true); return 1; } function f(xs: { b: int }[]): int { requires(true); return g(xs); }").contains("have no `a`"));
    assert!(refused("function g(xs: (\"a\")[]): int { requires(true); return 1; } function f(xs: string[]): int { requires(true); return g(xs); }").contains("another type"));
    assert!(refused("type Array<T> = { length: T }; function f(xs: Array<int>): int { requires(true); return xs.length; }").contains("generic"));
}
