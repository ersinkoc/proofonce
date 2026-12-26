//! `for (const x of list)` and `reduce`.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, assert, isInt, idiv } from \"./proofonce.ts\";
type Line = { price: int; count: int; on: boolean; note: Date };\n";
/// Lines that cannot add up to too much.
const FEW: &str = "requires(lines.length <= 1000 && lines.every(l => l.price >= 0 && l.price <= 100_000 && l.count >= 1 && l.count <= 100));";
const SUM: &str = "lines.reduce((sum, l) => sum + l.price * l.count, 0)";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{code}\n{d:?}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

fn proved(code: &str) {
    let r = reports(code);
    assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
}

fn refuted(code: &str, fail: Fail) {
    let r = reports(code).pop().unwrap();
    assert!(r.problems.iter().any(|p| p.fail == fail && matches!(p.verdict, Verdict::Refuted(_))), "{code}\n{r:?}");
}

fn refused(code: &str) -> String {
    match front::parse(&format!("{HEAD}{code}")) {
        Ok(_) => panic!("must be refused: {code}"),
        Err(d) => d[0].msg.clone(),
    }
}

#[test]
fn sums_are_proved() {
    for code in [
        format!("function f(lines: Line[]): int {{ {FEW} ensures(r => r === {SUM}); ensures(r => r >= 0 && r <= 10_000_000_000); let total = 0; for (const line of lines) {{ total += line.price * line.count; }} return total; }}"),
        format!("function f(lines: Line[]): int {{ {FEW} ensures(r => r >= lines.length * 0); ensures(r => lines.length > 0 || r === 0); return {SUM}; }}"),
        format!("function f(lines: Line[]): int {{ {FEW} ensures(r => r >= 5); let total = 5; for (const {{ price, count, on }} of lines) {{ if (!on) continue; const part = price * count; total = total + part; }} return total; }}"),
        // The largest number of items that a list can have.
        "function f(xs: int[]): int { requires(xs.every(x => Math.abs(x) <= 1_000_000)); ensures(r => r === xs.reduce((a, x) => a + x, 0)); let s = 0; for (const x of xs) { s += x; } return s; }".into(),
        // Counting is adding ones.
        "function f(xs: int[], a: int): int { ensures(r => r === xs.filter(x => x > a).length); let n = 0; for (const x of xs) { if (x > a) { n++; } } return n; }".into(),
        "function f(xs: int[]): int { ensures(r => r === xs.length); let n = 0; for (const x of xs) { n += 1; } return n; }".into(),
        "function f(xs: int[]): int { ensures(r => r >= 0 && r <= 6); let n = 0; for (const x of xs) { invariant(() => n <= 5); n++; if (n > 5) break; } return n; }".into(),
        // Item by item, one sum is not above the other.
        "function f(xs: int[]): int { requires(xs.length < 100 && xs.every(x => x >= 0 && x < 1000)); ensures(r => r <= xs.reduce((s, x) => s + x, 0)); let s = 0; for (const x of xs) { s += Math.floor((x * 9) / 10); } return s; }".into(),
        "function f(xs: int[]): int { requires(xs.length < 100 && xs.every(x => x >= 0 && x < 1000)); ensures(r => r === xs.reduce((s, x) => s + 2 * x, 0)); return xs.reduce((s, x) => x + s + x, 0); }".into(),
        "function f(xs: int[]): int { requires(xs.length < 100 && xs.every(x => x >= 0 && x < 1000)); ensures(r => r <= 0); return xs.reduce((s, x) => s - x, 0); }".into(),
    ] {
        proved(&code);
    }
}

#[test]
fn wrong_sums_are_refuted() {
    for (code, fail) in [
        ("function f(xs: int[]): int { ensures(r => true); let s = 0; for (const x of xs) { s += x; } return s; }", Fail::Overflow),
        ("function f(xs: int[]): int { ensures(r => true); return xs.reduce((s, x) => s + x, 0); }", Fail::Overflow),
        ("function f(xs: int[]): int { requires(xs.length < 9 && xs.every(x => x > 0 && x < 9)); ensures(r => r > 0); let s = 0; for (const x of xs) { s += x; } return s; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { requires(xs.length < 9 && xs.every(x => x > 0 && x < 9)); ensures(r => r === xs.reduce((s, x) => s + x, 0)); let s = 0; for (const x of xs) { if (x > 1) { s += x; } } return s; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { requires(xs.length < 9 && xs.every(x => x > 0 && x < 9)); ensures(r => r === xs.reduce((s, x) => s + x, 0)); let s = 0; for (const x of xs) { s += x; if (s > 10) break; } return s; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => true); let n = 0; for (const x of xs) { n = idiv(5, x); } return n; }", Fail::DivByZero),
        ("function f(xs: int[]): int { ensures(r => true); for (const x of xs) { if (x === 3) throw 1; } return 1; }", Fail::Throw),
        ("function f(xs: int[]): int { ensures(r => true); for (const x of xs) { invariant(() => xs.length < 2); } return 1; }", Fail::InvariantInit),
    ] {
        refuted(code, fail);
    }
    // The sum is fine, but not every step on the way.
    let steps = "function f(xs: int[]): int { requires(xs.reduce((s, x) => s + x, 0) === 0); ensures(r => true); return xs.reduce((s, x) => s + x, 0); }";
    assert!(!reports(steps)[0].ok());
}

#[test]
fn searches_flags_and_extremes_are_proved() {
    for code in [
        "function f(xs: int[], a: int): boolean { ensures(r => r === xs.some(x => x === a)); for (const x of xs) { if (x === a) return true; } return false; }",
        "function f(xs: int[], a: int): boolean { ensures(r => r === xs.some(x => x === a)); let found = false; for (const x of xs) { if (x === a) { found = true; break; } } return found; }",
        "function f(xs: int[], a: int): boolean { ensures(r => r === xs.every(x => x > a)); let ok = true; for (const x of xs) { if (x <= a) ok = false; } return ok; }",
        "function f(xs: int[], a: int): boolean { ensures(r => r === xs.some(x => x > a)); let any = false; for (const x of xs) { any = any || x > a; } return any; }",
        "function f(xs: int[]): int { ensures(r => r >= 0 && xs.every(x => x <= r)); ensures(r => r === 0 || xs.some(x => x === r)); let max = 0; for (const x of xs) { if (x > max) max = x; } return max; }",
        "function f(xs: int[]): int { ensures(r => xs.every(x => x >= r)); ensures(r => r === 9 || xs.some(x => x === r)); let low = 9; for (const x of xs) { low = Math.min(low, x); } return low; }",
        "function f(lines: Line[]): int { ensures(r => lines.every(l => l.price <= r)); let max = 0; for (const l of lines) { max = max >= l.price ? max : l.price; } return max; }",
        "function f(ls: { price: int; qty: int }[]): int { requires(ls.every(i => i.price >= 0 && i.price <= 100_000 && i.qty >= 1 && i.qty <= 100)); ensures(r => ls.every(i => i.price * i.qty <= r)); ensures(r => r === 0 || ls.some(i => i.price * i.qty === r)); let max = 0; for (const { price, qty } of ls) { if (price * qty > max) max = price * qty; } return max; }",
        "function f(xs: int[]): boolean { requires(xs.every(x => x > 2)); ensures(r => r); for (const x of xs) { assert(x > 1); if (x === 1) return false; } return true; }",
        // The loop inside another one, and two after each other.
        "function f(xs: int[], n: int): int { requires(n >= 0 && n < 9 && xs.length < 9 && xs.every(x => x >= 0 && x < 9)); ensures(r => r >= 0); let s = 0; for (let i = 0; i < n; i++) { let t = 0; for (const x of xs) { t += x; } s = t; invariant; } return s; }",
        "function f(xs: int[]): boolean { requires(xs.length < 9 && xs.every(x => x >= 0 && x < 9)); ensures(r => r); let a = 0; for (const x of xs) { a += x; } let b = 0; for (const y of xs) { b = y + b; } return a === b; }",
        "function f(xs: int[]): int { ensures(r => true); for (const x of xs) { for (const y of xs) { if (x === y) return x; } } return 0; }",
    ] {
        proved(&code.replace(" invariant;", "").replace("for (let i = 0; i < n; i++) { let t", "for (let i = 0; i < n; i++) { invariant(() => s >= 0); let t"));
    }
    for (code, fail) in [
        ("function f(xs: int[], a: int): boolean { ensures(r => r === xs.every(x => x > a)); let ok = true; for (const x of xs) { ok = x > a; } return ok; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => xs.every(x => x <= r)); let max = 0; for (const x of xs) { if (x < max) max = x; } return max; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => xs.some(x => x === r)); let max = 0; for (const x of xs) { if (x > max) max = x; } return max; }", Fail::Ensures(0)),
        ("function f(xs: int[], a: int): boolean { ensures(r => r === xs.some(x => x === a)); for (const x of xs) { if (x === a) return true; return false; } return false; }", Fail::Ensures(0)),
    ] {
        refuted(code, fail);
    }
}

#[test]
fn what_was_found_is_said() {
    let p = front::parse(&format!("{HEAD}function f(lines: Line[]): int {{ {FEW} ensures(r => r >= 0); let total = 0; let max = 0; for (const l of lines) {{ total += l.price * l.count; if (l.price > max) max = l.price; }} return total; }}")).unwrap();
    let said: Vec<&str> = p.funcs[0].found.iter().map(|f| f.text.as_str()).collect();
    assert_eq!(said, ["`total` is a sum over the items so far", "`max` is the largest value so far"]);
    assert_eq!(proofonce::vc::range(&p, &p.funcs[0], p.funcs[0].found[0].term.as_ref().unwrap()), (0, 10_000_000));
}

#[test]
fn other_loops_and_sums_are_refused() {
    for (code, part) in [
        ("for (const xs of xs) {}", "before its declaration"), ("for (const { xs } of xs) {}", "before its declaration"), ("const q = xs; for (let q of q) {}", "before its declaration"),
        ("for (const x of [1, 2]) {}", "only a list"), ("for (let x in xs) {}", "only `while`"), ("for (var x of xs) {}", "only the form"), ("let y = 0; for (y of xs) {}", "`const`"),
        ("for (const x of xs) { xs.push(1); }", ""), ("for (const x of xs) { x = 1; }", ""), ("for (let x of xs) { x++; }", ""), ("for (const x of xs) { decreases(() => a); }", "not needed"),
        ("for (const x of xs) {} return x;", "not a parameter"), ("for (const x of xs) { const x = 1; const y = x; const z = x2; }", ""),
        ("return xs.reduce((s, x) => s * x, 1);", "only sums"), ("return xs.reduce((s, x) => x, 1);", "only sums"), ("return xs.reduce((s, x) => s + s, 1);", "only sums"), ("return xs.filter(x => x > 0).reduce((s, x) => s + x);", "without a start value"),
        ("return xs.reduce((s, x, i, all) => s + x, 0);", "only sums"), ("return xs.reduce((s, x) => { let y = x; return s + y; }, 0);", "can only have `const`"), ("return xs.reduce((s = 1, x) => s + x, 0);", "only sums"), ("return xs.reduce(add, 0);", "only sums"),
        ("return xs.reduce((s, x) => s > 5 ? s + x : s, 0);", "only sums"), ("return xs.reduce((s, x) => s + xs.length + xs.reduce((t, y) => t + y, 0), 0);", "for each item"), ("return xs.reduce((x, x) => x + x, 0);", ""),
        ("return xs.reduceRight((s, x) => s + x, 0);", "list"),
    ] {
        let msg = refused(&format!("function f(xs: int[], a: int): int {{ requires(a > 0); {code} return 1; }}"));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}
