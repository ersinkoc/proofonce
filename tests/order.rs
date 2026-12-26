//! Lists in another order: `toSorted`, `toReversed`, and `sort` and `reverse` of a new list.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = r#"import { type int, requires, ensures, invariant, decreases, idiv, assert } from "./proofonce.ts";
interface Item { id: int; price: int; qty: int }
"#;
const MORE: &str = r#"
function last(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[xs.length - 1]); return xs[xs.length - 1]; }
"#;

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn orders_are_proved() {
    for code in [
        r#"export function main(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.toReversed(); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[xs.length - 1]); return xs.toReversed()[0]; }"#,
        r#"export function main(xs: int[]): int[] { ensures((r: int[]) => r.every((x, i) => i === 0 || r[i - 1] <= x)); return xs.toSorted((a, b) => a - b); }"#,
        r#"export function main(xs: int[]): int[] { ensures((r: int[]) => r.every((x, i) => i === 0 || r[i - 1] >= x)); return [...xs].sort((a, b) => b - a); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x >= r)); const ys = xs.toSorted((a, b) => a - b); return ys[0]; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x <= r) && xs.includes(r)); const ys = xs.toSorted((a, b) => b - a); return ys[0]; }"#,
        r#"export function main(xs: Item[]): Item[] { ensures(r => r.length === xs.length); ensures((r: Item[]) => r.every((x, i) => i === 0 || r[i - 1].price <= x.price)); return [...xs].sort((a, b) => a.price - b.price); }"#,
        r#"export function main(xs: int[], a: int): boolean { requires(xs.includes(a)); ensures(r => r); return xs.toSorted((x, y) => x - y).includes(a); }"#,
        r#"export function main(xs: int[], a: int): boolean { requires(!xs.includes(a)); ensures(r => !r); return xs.toSorted((x, y) => x - y).includes(a); }"#,
        r#"export function main(xs: int[]): int[] { requires(xs.every(x => x > 0)); ensures((r: int[]) => r.every(x => x > 0)); const out: int[] = []; for (const x of xs) { out.push(x); } out.sort((a, b) => a - b); return out; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 2); ensures(r => r <= xs[0] || r <= xs[1]); const ys = [...xs]; ys.sort((a, b) => a - b); ys.reverse(); return ys[ys.length - 1]; }"#,
        r#"export function main(xs: Item[], n: int): Item[] { requires(n >= 0); ensures(r => r.length <= n && r.length <= xs.length); return xs.filter(x => x.qty > 0).toSorted((a, b) => b.price - a.price).slice(0, n); }"#,
        r#"export function main(): int[] { ensures(r => r.length === 3 && r[0] === 1 && r[1] === 2 && r[2] === 3); return [3, 1, 2].sort((a, b) => a - b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); const ys = xs.toReversed(); return last(ys); }"#,
        r#"export function main(xs: { p: { v: int } }[]): int { requires(xs.length > 1); ensures(r => r >= 0); const s = xs.toSorted((a, b) => a.p.v - b.p.v); return s[1].p.v >= s[0].p.v ? 1 : -1; }"#,
        r#"export function main(xs: int[]): int { ensures(r => r === xs.length); return xs.toSorted((a, b) => a - b).toReversed().length; }"#,
        r#"export function main(xs: int[]): boolean { requires(xs.every(x => x > 1)); ensures(r => r); return xs.toReversed().every(x => x > 0); }"#,
        r#"export function main(xs: Item[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x.price <= r)); return xs.toSorted((a, b) => b.price - a.price)[0].price; }"#,
        r#"export function main(xs: Item[]): int { ensures(r => r >= 0 || xs.some(x => x.price === r)); const best = xs.toSorted((a, b) => a.price - b.price).find(x => x.qty > 0); return best?.price ?? 0; }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => r.length <= 3); return [...xs].reverse().slice(0, 3); }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); return 1 + xs.toReversed().length; }"#,
        r#"export function main(xs: int[]): boolean { requires(xs.length > 0); ensures(r => r === xs.every(x => x > 3)); if (xs.toSorted((a, b) => a - b)[0] > 3) return true; return false; }"#,
        r#"export function main(xs: int[], c: boolean): int { ensures(r => r >= 0); let n = 0; if (c) { n = xs.toReversed().length; } return n; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 1); ensures(r => r === 0); const [a, b] = xs.toSorted((a, b) => a - b); return a <= b ? 0 : 1; }"#,
        r#"export function main(xs: { o?: { p: int } }[]): int { requires(xs.every(x => x.o !== undefined)); ensures(r => r === xs.length); return xs.toSorted((a, b) => a.o!.p - b.o!.p).length; }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => r.length <= xs.length); const out: int[] = []; for (const x of xs) { if (x > 0) out.push(x); } return out.sort((a, b) => a - b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 1); ensures(r => r === xs[0]); const ys = [...xs]; const s = ys.toSorted((a, b) => a - b); const t = [...ys]; ys.reverse(); ys.push(s[0]); return t[0]; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[xs.length - 1]); const ys = [...xs]; const zs = ys.toReversed(); ys.reverse(); return zs[0] === ys[0] ? ys[0] : 7; }"#,
        r#"export function main(xs: { o?: { p: int } }[]): int { requires(xs.length === 1); ensures(r => r === 1); return xs.toSorted((a, b) => a.o!.p - b.o!.p).length; }"#,
        r#"export function main(xs: { n?: int }[]): int { requires(xs.every(x => x.n !== undefined)); ensures(r => true); return xs.toSorted((a, b) => a.n! - b.n!).length; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

/// Only what the order says is known.
#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); return xs.toReversed()[0]; }"#,
        r#"export function main(xs: int[]): int[] { ensures((r: int[]) => r.every((x, i) => i === 0 || r[i - 1] >= x)); return xs.toSorted((a, b) => a - b); }"#,
        r#"export function main(xs: int[]): int[] { ensures((r: int[]) => r.every((x, i) => i === 0 || r[i - 1] < x)); return xs.toSorted((a, b) => a - b); }"#,
        r#"export function main(xs: Item[]): Item[] { ensures((r: Item[]) => r.every((x, i) => i === 0 || r[i - 1].qty <= x.qty)); return xs.toSorted((a, b) => a.price - b.price); }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); return xs.toSorted((a, b) => a - b)[0]; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); return xs.toSorted((a, b) => a - b)[0]; }"#,
        r#"export function main(a: int): int { ensures(r => r === a); const ys = [a, 1, 2]; ys.sort((a, b) => a - b); return ys[0]; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 1); ensures(r => false); const ys = xs.toSorted((a, b) => a - b); const zs = ys.toReversed(); return ys[0] + 0 * zs[0]; }"#,
        r#"export function main(xs: { n?: int }[]): int { ensures(r => true); const ys = xs.toSorted((a, b) => a.n - b.n); return ys.length; }"#,
        r#"export function main(xs: int[]): int { ensures(r => r === 0); let n = 1; while (n > 0) { decreases(() => n); invariant(() => n >= 0); n -= 1; } return xs.toReversed().length; }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); const [a] = xs.toSorted((a, b) => a - b); return a; }"#,
        r#"export function main(xs: { o?: { p: int } }[]): int { ensures(r => r === xs.length); return xs.toSorted((a, b) => a.o.p - b.o.p).length; }"#,
        r#"export function main(xs: { o: { p: int } | null }[]): int { ensures(r => r === xs.length); const ys = [...xs]; ys.sort((a, b) => b.o.p - a.o.p); return ys.length; }"#,
        r#"export function main(xs: ({ k: "a"; o: { p: int } } | { k: "b" })[]): int { ensures(r => r === xs.length); return xs.toSorted((a, b) => a.o.p - b.o.p).length; }"#,
        r#"export function main(xs: { t?: [int, int] }[]): int { ensures(r => r === xs.length); return xs.toSorted((a, b) => a.t.length - b.t.length).length; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_orders_are_refused() {
    for code in [
        r#"export function main(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.sort((a, b) => a - b); }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.toSorted(); }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.toSorted((a, b) => a - a); }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.toSorted((a, b) => a - b - 1); }"#,
        r#"export function main(xs: Item[]): Item[] { ensures(r => r.length === xs.length); return xs.toSorted((a, b) => a.price - b.qty); }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); const ys = [...xs]; const zs = ys.sort((a, b) => a - b); return ys.length + zs.length; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); const ys = [...xs]; const zs = ys; ys.sort((a, b) => a - b); return zs[0]; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); const ys = [...xs]; if (xs.length > 1) { ys.sort((a, b) => a - b); } return ys[0]; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); const ys = [...xs]; const f = (): int => ys[0]; ys.sort((a, b) => a - b); return f(); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); const ys = [...xs]; for (let i = 0; i < 3; i++) { ys.reverse(); } return ys[0]; }"#,
        r#"export function main(xs: { s: string }[]): int { ensures(r => true); return xs.toSorted((a, b) => a.s - b.s).length; }"#,
        r#"export function main(xs: int[], a: int): int { ensures(r => true); return xs.toSorted((a, b) => a - a).length; }"#,
        r#"export function main(xs: int[], c: int): int { ensures(r => true); return xs.toSorted((a, b) => c - b).length; }"#,
        r#"export function main(xs: readonly int[]): int { ensures(r => true); xs.reverse(); return 0; }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => r === (xs.toSorted((a, b) => a - b).length > 0)); return xs.length > 0; }"#,
        r#"export function main(xs: int[], c: boolean): int { ensures(r => true); return c ? 1 : xs.toReversed().length + xs[0]; }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); if (xs.sort((a, b) => a - b).length > 0) return 1; return 0; }"#,
        r#"export function main(xss: { v: int[] }[]): int { ensures(r => true); return xss.filter(o => o.v.toReversed().length > 0).length; }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); const f = (n: int): int => xs.toReversed().length + n; return f(1); }"#,
        r#"export function main(xs: int[] | undefined): int { ensures(r => true); return xs === undefined ? 0 : 1 + xs.toReversed().length; }"#,
        r#"export function main(xs: Item[]): int { ensures(r => r <= xs.length); const { length } = xs.toReversed(); return length; }"#,
        r#"export function main(xs: int[]): int { ensures(r => true); const ys = [...xs]; const zs = ys; const s = ys.toSorted((a, b) => a - b); ys.reverse(); return zs.length + s.length; }"#,
        r#"export function main(): int { ensures(r => r === 1); const ys = [3, 1, 2]; ys.sort((a, b) => a - b); return ys[0]; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
