//! Functions inside of a function, and small bodies for the methods of lists.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, idiv, assert } from \"./proofonce.ts\"; interface Item { id: int; price: int; qty: int }\n";
const MORE: &str = "\nfunction inc(x: int): int { requires(x < 5); ensures(r => true); return x; }";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn calls_are_proved() {
    for code in [
        r#"export function main(a: int): int { requires(a < 100 && a > -100); ensures(r => r === a * 2); const dbl = (x: int) => x * 2; return dbl(a); }"#,
        r#"export function main(a: int): int { requires(a < 100 && a > -100); ensures(r => r >= 0 && (r === a || r === -a)); function abs(x: int): int { if (x < 0) { return -x; } return x; } return abs(a); }"#,
        r#"export function main(xs: int[]): int { ensures(r => r === xs.filter(x => x > 0).length); const pos = (x: int) => x > 0; return xs.filter(pos).length; }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => r === xs.every(x => x > 0)); const pos = (x: int) => x > 0; return xs.every(x => pos(x)); }"#,
        r#"export function main(a: int, b: int): int { requires(a >= 0 && a < 10 && b >= 0 && b < 10); ensures(r => r === a * a + b * b); const sq = (x: int) => x * x; const add = (x: int, y: int) => sq(x) + sq(y); return add(a, b); }"#,
        r#"export function main(p: Item): int { requires(p.price >= 0 && p.price < 1000 && p.qty >= 0 && p.qty < 100); ensures(r => r === p.price * p.qty); const total = ({ price, qty }: Item): int => price * qty; return total(p); }"#,
        r#"export function main(n: int): int { requires(n >= 0 && n < 100); ensures(r => r === n + 1); let k = 0; const now = () => k; k = n + 1; return now(); }"#,
        r#"export function main(xs: Item[]): int[] { requires(xs.every(x => x.price >= 0 && x.price < 1000)); ensures(r => r.length === xs.length && r.every(x => x >= 0)); const twice = (i: Item) => i.price * 2; return xs.map(twice); }"#,
        r#"export function main(a: int): int { requires(a >= 0 && a < 100); ensures(r => r === a + a + 1); const mk = (x: int) => ({ lo: x, hi: x + 1 }); const r = mk(a); return r.lo + r.hi; }"#,
        r#"export function main(xs: int[], a: int, b: int): boolean { ensures(r => r === (xs.some(x => x === a) && xs.some(x => x === b))); const has = (v: int) => xs.some(x => x === v); return has(a) && has(b); }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => r.length === xs.length && r.every(x => x >= 0 && x <= 9)); return xs.map(x => { if (x < 0) return 0; const top = 9; return x > top ? top : x; }); }"#,
        r#"export function main(n: int): "low" | "high" { ensures(r => (r === "low") === (n < 10)); const size = (x: int): "low" | "high" => { if (x < 10) return "low"; return "high"; }; return size(n); }"#,
        r#"export function main(a: int): int { requires(a > 0 && a < 1000); ensures(r => r >= 0); const half = (x: int) => { const y = Math.floor(x / 2); return y; }; let t = 0; for (let i = 0; i < 3; i++) { invariant(() => t >= 0); t = half(a); } return t; }"#,
        r#"export function main(a: int | undefined): int { ensures(r => r === (a === undefined ? 0 : a)); const or0 = (x: int | undefined) => x ?? 0; return or0(a); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length < 10 && xs.every(x => x >= 0 && x < 9)); ensures(r => r >= 0); const w = (x: int) => x > 3 ? 1 : 0; let t = 0; for (const x of xs) { t += w(x); } return t; }"#,
        r#"export function main(xs: Item[]): int[] { ensures(r => r.length <= xs.length); const out: int[] = []; const ok = (i: Item) => i.qty > 0; for (const x of xs) { if (ok(x)) out.push(x.price); } return out; }"#,
        r#"export function main(a: int, b: int): int { ensures(r => r >= a && r >= b); const cmp = (x: int, y: int): int => { if (x > y) { return 1; } else if (x < y) { return -1; } return 0; }; return cmp(a, b) > 0 ? a : b; }"#,
        r#"export function main(xs: Item[]): int { requires(xs.length < 10 && xs.every(i => i.price >= 0 && i.price < 100 && i.qty >= 0 && i.qty < 100)); ensures(r => r >= 0); const line = (i: Item) => i.price * i.qty; return xs.reduce((s, i) => s + line(i), 0); }"#,
        r#"export function main(o: Item, a: int): boolean { ensures(r => r === (o.price > a)); function dear(o: Item) { return o.price > a; } return dear(o); }"#,
        r#"export function main(a: int): int { ensures(r => r === 5); const x = 5; const f = () => x; { const x = 6; return f() + (x - 6); } }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => r === xs.every(x => x > 1)); return xs.every(x => { const y = x; return y > 1; }); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length < 9 && xs.every(x => x >= 0 && x < 9)); ensures(r => r === xs.reduce((s, x) => s + x, 0)); return xs.reduce((s, x) => { const y = x; return s + y; }, 0); }"#,
        r#"export function main(a: int): int { ensures(r => r === (a > 0 ? a : 1)); const f = (x: int): int | undefined => x > 0 ? x : undefined; return f(a) ?? 1; }"#,
        r#"export function main(a: int): int { ensures(r => r === a); const f = (x: int): int | undefined => x; return f(a) ?? 1; }"#,
        r#"export function main(xs: Item[]): int { requires(xs.length < 9 && xs.every(x => x.price >= 0 && x.price < 99)); ensures(r => r >= 0); const add = (s: int, x: int) => s + x; return xs.reduce((s, x) => add(s, x.price), 0); }"#,
        r#"export function main(a: int): int { requires(a > 0 && a < 9); ensures(r => r === 2 * a + 1); const mk = (x: int) => ({ lo: x + 1, hi: x * 2 }); return mk(a).lo + mk(a - 1).hi + 2 - a; }"#,
        r#"export function main(a: int): int { requires(a > -99 && a < 99); ensures(r => r === a + 1); const f = (x: int) => ({ p0: x + 0, p1: x + 1, p2: x + 2, p3: x + 3, p4: x + 4, p5: x + 5, p6: x + 6, p7: x + 7, p8: x + 8, p9: x + 9, p10: x + 10, p11: x + 11, p12: x + 12, p13: x + 13, p14: x + 14, p15: x + 15, p16: x + 16, p17: x + 17, p18: x + 18, p19: x + 19 }); const o = f(a); const { p1 } = f(0); return o.p1 + p1 - 1; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

/// Values are those at the time of the call, names those around the function, and
/// whatever is computed can fail, also if nothing looks at it.
#[test]
fn wrong_claims_are_refuted() {
    for code in [
        r#"export function main(a: int): int { ensures(r => true); const dbl = (x: int) => x * 2; return dbl(a); }"#,
        r#"export function main(a: int): int { ensures(r => r === 0); let k = 0; const now = () => k; k = 1; return now(); }"#,
        r#"export function main(a: int): int { ensures(r => r === 1); const one = (x: int) => 1; return one(a * a); }"#,
        r#"export function main(a: int): int { requires(a >= 0 && a < 100); ensures(r => r === a); const mk = (x: int) => ({ lo: x, hi: idiv(1, x) }); return mk(1).hi - 1 + mk(a).lo; }"#,
        r#"export function main(a: int): int { ensures(r => r === a); const f = (x: int) => { const y = inc(x); return x; }; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => r === 5); const x = 5; const f = () => x; { const x = 6; return f() + (x - 6) + (a === 7 ? 1 : 0); } }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => r); const has = (v: int) => xs.some(x => x === v); return has(1) || !has(2); }"#,
        r#"export function main(xs: int[], i: int): int { ensures(r => true); const at = (k: int) => xs[k]; return at(i); }"#,
        r#"export function main(a: int): boolean { ensures(r => true); const f = (x: int, y: int) => x > 0 && y > 0; return f(a, a * a); }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => true); const f = (x: int, y: int) => x > 0; return xs.every(x => f(x, x * x)); }"#,
        r#"export function main(o: Item, q: Item): int { ensures(r => r === o.price); let best = o; const p = () => best.price; best = q; return p(); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length < 9); ensures(r => r === 0); let t = 0; const get = () => t; for (const x of xs) { t += 1; } return get(); }"#,
        r#"export function main(x: int, y: int): int { ensures(r => r === y); const f = () => x; const g = (x: int) => f(); return g(y); }"#,
        r#"export function main(a: int): int { ensures(r => r === a); const mk = (x: int) => ({ a: x, b: inc(x) }); const { a: v } = mk(a); return v; }"#,
        r#"export function main(a: int): int { ensures(r => true); const mk = (x: int) => ({ a: x, b: inc(x) }); const u = mk(1).b; return mk(a).a + 0 * u; }"#,
        r#"export function main(a: int): boolean { ensures(r => true); const m = (x: int) => x > 0 ? inc(x) : undefined; return m(a) === undefined; }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => true); return xs.map(x => { const y = inc(x); if (x > 0) return 1; return 0; }); }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); return xs.filter(x => { const y = inc(x); return x > 0; }).length; }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => r === xs.some(x => x === 1)); const h = (v: int) => xs.some(x => x === v); const g = (v: int) => h(v + 1); return g(1); }"#,
        r#"export function main(xs: int[], a: int): boolean { ensures(r => r); const h = (v: int) => xs.every(x => x !== v) || xs.some(x => x === a); return h(a) && h(1); }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_functions_are_refused() {
    for code in [
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int): int => x > 0 ? f(x - 1) : 0; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => r === 0); const out: int[] = []; const n = () => out.length; out.push(a); return n(); }"#,
        r#"export function main(a: int): int { ensures(r => true); const v = f(a); const f = (x: int) => x; return v; }"#,
        r#"export function main(xs: int[], ys: int[]): boolean { ensures(r => true); const has = (v: int) => ys.every(y => y > v); return xs.every(x => has(x)); }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => true); const at = (i: int) => xs[i] > 0; return xs.every(x => at(x)); }"#,
        r#"export function main(a: int): int { ensures(r => true); let f = (x: int) => x; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int) => x; const g = f; return g(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); let k = 0; const f = (x: int) => { k = x; return x; }; return f(a) + k; }"#,
        r#"export function main(a: int): int { requires(a < 5); ensures(r => true); const f = (x: int) => inc(x); assert(f(a) > 0); return a; }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int) => x; return f(a, 1); }"#,
        r#"export function main(a: int): int { ensures(r => true); return f(a); function f(x: int): int { return x; } }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int): int => { requires(x > 0); return x; }; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int) => { if (x > 0) { return y; } const y = 1; return y; }; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int) => { if (x > 0) return 1; }; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => r === 1); const o: int[] = [1]; const l = () => o.length; for (const x of [1, 2]) { o.push(x); } return l(); }"#,
        r#"export function main(a: int): int { ensures(r => true); if (a > 0) { function f(x: int) { return x; } } return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int, ...y: int[]) => x; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: number) => x; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); function f(a: int) { return arguments.length; } return f(a); }"#,
        r#"export function main(o: { v: int }): int { ensures(r => r === 0); const g = (b: { v: int; d?: int }) => b.d ?? 0; return g(o); }"#,
        r#"export function main(os: { v: int }[]): boolean { ensures(r => !r); const g = (b: { v: int; d?: int }) => b.d === 3; return os.some(g); }"#,
        r#"export function main(os: { v: int }[]): int[] { ensures(r => r.length === os.length); const g = (b: { v: int; d?: int }) => b.d ?? 0; return os.map(g); }"#,
        r#"export function main(o: { v: int }, q: { v: int; d?: int }): int { ensures(r => true); const g = (b: { v: int; d?: int }) => b.v; const h = g(o); return h + inc(1); }"#,
        r#"export function main(xs: int[]): int { ensures(r => r === 0); const o: int[] = []; const l = () => o.length; for (const x of xs) { o.push(x); } return l(); }"#,
        r#"export function main(xs: int[]): int { ensures(r => r === 0); const o: int[] = []; const l = () => o.length; for (const x of xs) { if (x > 0) o.push(x); } return o.length; }"#,
        r#"export function main(a: int): int { ensures(r => r >= 0); const f = (x: int) => { if (x > 0) { if (x < 0) return 0; } if (x > 1) { if (x < 2) return 1; } if (x > 2) { if (x < 4) return 2; } if (x > 3) { if (x < 6) return 3; } if (x > 4) { if (x < 8) return 4; } if (x > 5) { if (x < 10) return 5; } if (x > 6) { if (x < 12) return 6; } if (x > 7) { if (x < 14) return 7; } if (x > 8) { if (x < 16) return 8; } if (x > 9) { if (x < 18) return 9; } if (x > 10) { if (x < 20) return 10; } if (x > 11) { if (x < 22) return 11; } if (x > 12) { if (x < 24) return 12; } if (x > 13) { if (x < 26) return 13; } if (x > 14) { if (x < 28) return 14; } if (x > 15) { if (x < 30) return 15; } if (x > 16) { if (x < 32) return 16; } if (x > 17) { if (x < 34) return 17; } if (x > 18) { if (x < 36) return 18; } if (x > 19) { if (x < 38) return 19; } if (x > 20) { if (x < 40) return 20; } if (x > 21) { if (x < 42) return 21; } if (x > 22) { if (x < 44) return 22; } if (x > 23) { if (x < 46) return 23; } if (x > 24) { if (x < 48) return 24; } return 0; }; return f(a); }"#,
        r#"export function main(a: int): int { ensures(r => true); const one = (x: int) => 1; return one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(one(a + 1)))))))))))))))))))))))))))); }"#,
        r#"export function main(a: int): int { ensures(r => r === 1); const f = (x: int) => 1; switch (a) { case 1: return f(a); default: function f(x: int) { return 2; } return f(a); } }"#,
        r#"export function main(a: int): int { ensures(r => r === 1); function f(x: int) { return 1; } switch (a) { case 1: return f(a); case 2: function f(x: int) { return 2; } return 1; default: return 1; } }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int) => 1; let t = 0; for (let i = 0; i < 3; i++) { t = f(a); function f(x: int) { return 2; } } return t; }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); const f = (x: int) => 1; let t = 0; xs.forEach(x => { t = f(x); function f(x: int) { return 2; } }); return t; }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); const f = (x: int) => 1; let t = 0; for (const x of xs) { t = f(x); function f(x: int) { return 2; } } return t; }"#,
        r#"export function main(a: int): int { requires(a < 5); ensures(r => true); return inc(a); function inc(x: int) { return 7; } }"#,
        r#"export function main(a: int): int { ensures(r => true); const f = (x: int) => 1; let t = 0; do { decreases(() => 1); t = f(a); function f(x: int) { return 2; } } while (t < 0); return t; }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => true); const f = (x: int) => 1; const o: int[] = []; for (const x of xs) { o.push(f(x)); function f(x: int) { return 2; } } return o; }"#,
        r#"export function main(o: { v: int }, y: int): int { requires(o.v === 1); ensures(r => r === 1); const f = (x: int) => inc(x); const k = y > 0 ? { v: f(1), b: f(y) } : o; return k.v; }"#,
        r#"export function main(y: int): int { ensures(r => r === 1); const f = (x: int) => inc(x); const e = (x: int) => ({}); const o = e(f(y)); return f(1); }"#,
        r#"export function main(xs: int[]): int { ensures(r => r >= 0); const f = () => { const top = xs.reduce((m, x) => Math.max(m, x), 0); return xs.filter(x => x === top).length; }; return f(); }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => true); const f = () => { const n = xs.filter(x => x > 0).length; return xs.every(x => x < n); }; return f(); }"#,
        r#"export function main(y: int): int { requires(y === 1); ensures(r => r === y); let v = 0; switch (y) { case 1: v = inc(y); break; default: function inc(x: int) { return 0; } } return v; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
