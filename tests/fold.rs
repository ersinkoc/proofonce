//! `reduce` without a start value, and the larger one with `?:`.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, verify};

const HEAD: &str = r#"import { type int, requires, ensures, invariant, decreases, idiv, assert } from "./proofonce.ts";
interface Item { id: int; price: int; qty: int }
const DAYS = [31, 28, 31, 30];
const PLANS = Object.freeze([Object.freeze({ id: "a", p: 3 }), Object.freeze({ id: "b", p: 9 })]);
"#;
const MORE: &str = r#"
function inc(x: int): int { requires(x < 5); ensures(r => r === x); return x; }
"#;

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn the_first_item_can_be_the_start() {
    for code in [
        r#"export function main(xs: int[]): int { ensures(r => xs.every(x => x <= r) || xs.length === 0); if (xs.length === 0) return 0; return xs.reduce((a, b) => (a > b ? a : b)); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => r <= x) && xs.includes(r)); return xs.reduce((a, b) => a < b ? a : b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x <= r)); return xs.reduce((a, b) => b > a ? b : a); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x <= r)); return xs.reduce((a, b) => Math.max(a, b)); }"#,
        r#"export function main(xs: Item[]): int { ensures(r => xs.every(x => x.price <= r) && r >= 0); return xs.reduce((a, b) => a >= b.price ? a : b.price, 0); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0 && xs.every(x => x >= 0 && x < 1000)); ensures(r => r === xs.reduce((s, x) => s + x, 0)); return xs.reduce((s, x) => s + x); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x <= r)); return xs.reduce((a, b) => a <= b ? b : a); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => r <= x)); return xs.reduce((a, b) => b >= a ? a : b); }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => !r || xs.length > 0); return xs.length > 0 && xs.reduce((a, b) => a > b ? a : b) > 3; }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs.reduce((a, b) => Math.max(a, b))); let m = xs[0]; for (const x of xs) { if (x > m) m = x; } return m; }"#,
        r#"export function main(xs: int[]): int { ensures(r => r >= 0); return xs.reduce((m, x) => m > idiv(9, 4) + Math.abs(x) % 5 ? m : idiv(9, 4) + Math.abs(x) % 5, 0); }"#,
        r#"export function main(xs: Item[]): int { requires(xs.every(x => x.price >= 0 && x.price < 1000 && x.qty >= 0 && x.qty < 1000)); ensures(r => xs.every(x => x.price * x.qty <= r)); return xs.reduce((m, x) => m > x.price * x.qty ? m : x.price * x.qty, 0); }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(xs: int[]): int { ensures(r => true); return xs.reduce((a, b) => (a > b ? a : b)); }"#,
        r#"export function main(xs: int[]): int { requires(xs.every(x => x === 1)); ensures(r => r >= 0); return xs.reduce((a, b) => a + b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.every(x => x <= r)); return xs.reduce((a, b) => a < b ? a : b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => r >= 0); return xs.reduce((a, b) => a > b ? a : b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.reduce((a, b) => a + b); }"#,
        r#"export function main(xs: int[]): int { ensures(r => r === 0 || r === xs.reduce((a, b) => a > b ? a : b)); return 1 - 1 + xs.length; }"#,
        r#"export function main(xs: int[]): boolean { ensures(r => true); return xs.length >= 0 && xs.reduce((a, b) => a > b ? a : b) > 3; }"#,
        r#"export function main(xs: int[]): int { ensures(r => r >= 0); return xs.reduce((m, x) => m > idiv(9, x) ? m : idiv(9, x), 0); }"#,
        r#"export function main(xs: Item[]): int { ensures(r => r >= 0); return xs.reduce((m, x) => m > x.price * x.qty ? m : x.price * x.qty, 0); }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.reduce((a, b, i) => a + b + i); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.filter(x => x > 0).reduce((a, b) => a > b ? a : b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.reduce((a, b) => a > b ? a : a); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.reduce((a, b) => a > b ? a : b + 1); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.reduce((a, b) => Math.max(a, 2 * b)); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.reduce((a, b) => a + (b > 0 ? b : 0)); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.map(x => x + 0).reduce((a, b) => a + b); }"#,
        r#"export function main(xs: int[]): int { requires(xs.length > 0); ensures(r => true); return xs.reduce((a, b) => 5); }"#,
        r#"export function main(xs: { p: int }[]): string { requires(xs.length === 2 && xs[0].p === 5 && xs[1].p === 3); ensures(r => r === "5"); return String(xs.reduce((a: any, b) => (a > b.p ? a : b.p))); }"#,
        r#"export function main(xs: { p: int }[]): boolean { requires(xs.length === 2 && xs[0].p === 5 && xs[1].p === 3); ensures(r => r); return xs.reduce((a: any, b) => a + b.p) === 8; }"#,
        r#"export function main(xs: [int, int][]): string { requires(xs.length === 1 && xs[0][1] === 5); ensures(r => r === "5"); return String(xs.reduce((a: any, [k, v]) => (a > v ? a : v))); }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
