//! Tuples such as `[int, string]`.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, idiv, assert } from \"./proofonce.ts\"; interface Item { id: int; price: int; qty: int }\n";
const MORE: &str = "\nfunction fst(p: [int, int]): int { ensures(r => r === p[0]); return p[0]; }\nfunction inc(x: int): int { requires(x < 5); ensures(r => true); return x; }";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn tuples_are_proved() {
    for code in [
        r#"export function main(p: [int, int]): int { ensures(r => r === p[0]); return p[0]; }"#,
        r#"export function main(a: int): [int, int] { ensures(r => r[0] === a && r[1] === 1); return [a, 1]; }"#,
        r#"export function main(a: int, b: int): [int, int] { ensures(r => r[0] <= r[1]); ensures(([x, y]) => x === a || y === a); return a < b ? [a, b] : [b, a]; }"#,
        r#"export function main(p: readonly [int, string]): string { ensures(r => r === p[1]); const [, s] = p; return s; }"#,
        r#"export function main(p: [x: int, y: int]): boolean { ensures(r => r === (p[0] === p[1])); const [x, y] = p; return x === y; }"#,
        r#"export function main(ps: [int, int][]): int { ensures(r => r <= ps.length); return ps.filter(([a, b]) => a > b).length; }"#,
        r#"export function main(xs: Item[]): [int, int][] { ensures(r => r.length === xs.length); ensures((r: [int, int][]) => r.length === 0 || r[0][0] === xs[0].id); return xs.map(x => [x.id, x.qty]); }"#,
        r#"export function main(a: int): int { requires(a >= 0 && a < 9); ensures(r => r === 2 * a + 1); const mk = (x: int): [int, int] => [x, x + 1]; const [lo, hi] = mk(a); return lo + hi; }"#,
        r#"export function main(a: int): int { ensures(r => r === a); let p: [int, int] = [a, 0]; p = [p[1], p[0]]; return p[1]; }"#,
        r#"export function main(p: [int, int | undefined]): int { ensures(r => r === (p[1] ?? p[0])); if (p[1] === undefined) return p[0]; return p[1]; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => r === 2); return p.length; }"#,
        r#"export function main(xs: int[]): [int, int][] { ensures(r => r.length === xs.length); const out: [int, int][] = []; for (const x of xs) { out.push([x, 1]); } return out; }"#,
        r#"export function main(ps: [string, int][]): int { requires(ps.length < 9 && ps.every(([, n]) => n >= 0 && n < 9)); ensures(r => r >= 0); let t = 0; for (const [k, n] of ps) { if (k === "a") t += n; } return t; }"#,
        r#"export function main(o: { at: [int, int] }): { at: [int, int] } { ensures(r => r.at[0] === o.at[1]); const [x, y] = o.at; return { at: [y, x] }; }"#,
        r#"export function main(a: int, b: int): int { ensures(r => r === b); const p: [int, int] = [a, b]; return p[1]; }"#,
        r#"export function main(a: int): int { requires(a < 5); ensures(r => true); const p: [int, int] = [inc(a), 2]; const [x] = p; return x; }"#,
        r#"export function main(ps: [string, int][]): string[] { ensures(r => r.length === ps.length); return ps.map(([k]) => k); }"#,
        r#"export function main(a: int): int { ensures(r => r === a); return fst([a, 2]); }"#,
        r#"export function main(ps: [int, int][]): int { requires(ps.length > 0); ensures(r => r === 2); return ps[0].length; }"#,
        r#"export function main(p: [int, int] | null): int { ensures(r => r === (p === null ? 0 : 2)); if (p === null) return 0; return p.length; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn the_items_are_told_apart() {
    for code in [
        r#"export function main(p: [int, int]): int { ensures(r => r === p[1]); return p[0]; }"#,
        r#"export function main(a: int): [int, int] { ensures(r => r[0] === 1); return [a, 1]; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => true); return idiv(p[0], p[1]); }"#,
        r#"export function main(a: int): int { ensures(r => true); const p: [int, int] = [inc(a), 2]; return p[1]; }"#,
        r#"export function main(ps: [int, int][]): int { ensures(r => r === ps.filter(p => p[1] > p[0]).length); return ps.filter(([a, b]) => a > b).length; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => r === 3); return p.length; }"#,
        r#"export function main(a: int): int { ensures(r => r === a); let p: [int, int] = [a, 0]; p = [p[1], p[0]]; return p[0]; }"#,
        r#"export function main(p: [boolean, int]): int { ensures(r => r === p[1]); return p[0] ? p[1] : 0; }"#,
        r#"export function main(ps: [int, int][]): int { ensures(r => r === 2); return ps[0].length; }"#,
        r#"export function main(p: [int, int] | null): int { ensures(r => r === 2); return p!.length; }"#,
        r#"export function main(ps: [int, [int, int]][]): int { ensures(r => r === 2); return ps[3][1].length; }"#,
        r#"export function main(ps: [int, int][]): int { ensures(r => r === 2); return ps.at(-1)!.length; }"#,
        r#"export function main(ps: [int, int][]): int { ensures(r => r === 2); return ps.find(p => p[0] > 1)!.length; }"#,
        r#"export function main(ps: [int, int][], i: int): int { ensures(r => r === 2); const h = (y: int) => ps[y].length; return h(i); }"#,
        r#"export function main(xs: int[], ps: [int, int][]): boolean { ensures(r => true); return xs.every(x => ps[4].length === 2); }"#,
        r#"export function main(c: boolean): int { ensures(r => r === 2); let p: [int, int]; if (c) p = [1, 2]; return p!.length; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_uses_are_refused() {
    for code in [
        r#"export function main(p: [int, int], i: int): int { ensures(r => true); return p[i]; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => true); return p[2]; }"#,
        r#"export function main(p: [int, int?]): int { ensures(r => true); return p[0]; }"#,
        r#"export function main(p: [int, ...int[]]): int { ensures(r => true); return p[0]; }"#,
        r#"export function main(a: int): [int, int] { ensures(r => true); return [a]; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => true); p[0] = 1; return p[0]; }"#,
        r#"export function main(p: [int, number]): int { ensures(r => true); return p[1]; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => true); return p.reduce((s, x) => s + x, 0); }"#,
        r#"export function main(p: [int, int]): int[] { ensures(r => true); return [...p, 1]; }"#,
        r#"export function main(p: [int, int]): boolean { ensures(r => true); return p.includes(1); }"#,
        r#"export function main(p: []): int { ensures(r => true); return 1; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => true); let t = 0; for (const x of p) { t = x; } return t; }"#,
        r#"export function main(p: { a: int }): int { ensures(r => true); const [a] = p; return a; }"#,
        r#"export function main(p: [int, int]): int { ensures(r => r === 2); const o = { ...p }; return o.length; }"#,
        r#"export function main(p: [int, int]): [int, int] { ensures(r => true); return { ...p }; }"#,
        r#"export function main(o: { at: [int, int] }): int { ensures(r => true); const [a] = { ...o.at }; return a; }"#,
        r#"export function main(a: int): int { ensures(r => r === 2); const o = { 0: a, 1: a }; return o.length; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
