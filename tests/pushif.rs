//! `if (...) out.push(...)`.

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
fn items_can_be_added_under_a_condition() {
    for code in [
        r#"export function main(o: { name: string; age: int }): string[] { ensures(r => r.length <= 2); const e: string[] = []; if (o.name === "") e.push("name"); if (o.age < 18) e.push("age"); return e; }"#,
        r#"export function main(a: int, b: int): int[] { ensures(r => (r.length === 0) === (a <= 0 && b <= 0)); ensures((r: int[]) => r.every(x => x > 0)); const e: int[] = []; if (a > 0) { e.push(a); } if (b > 0) { e.push(b); } return e; }"#,
        r#"export function main(a: int): int[] { ensures(r => r.length === 2); const e: int[] = [1]; if (a > 0) e.push(a); else e.push(7); return e; }"#,
        r#"export function main(a: int): string[] { ensures(r => r.length === 1); const e: string[] = []; if (a > 9) e.push("big"); else if (a > 0) e.push("small"); else e.push("none"); return e; }"#,
        r#"export function main(a: int): int[] { ensures((r: int[]) => r.every(x => x >= 0)); const e: int[] = []; if (a > 0) { e.push(1, a); if (a > 5) { e.push(2); } e.push(3); } return e; }"#,
        r#"export function main(xs: int[]): int[] { ensures((r: int[]) => r.length === 0 || xs.length === 0 || r[0] === xs[0]); const e: int[] = []; if (xs.length > 0) e.push(xs[0]); return e; }"#,
        r#"export function main(xs: int[], a: int): int[] { ensures(r => r.length >= xs.length); const e = [...xs]; if (e.length > 2) e.push(a); return e; }"#,
        r#"export function main(o: { name: string; age: int }): boolean { ensures(r => r === (o.name !== "" && o.age >= 18)); const e: string[] = []; if (o.name === "") e.push("name"); if (o.age < 18) e.push("age"); return e.length === 0; }"#,
        r#"export function main(a: int): Item[] { ensures((r: Item[]) => r.every(x => x.qty === 1)); const e: Item[] = []; if (a > 0) e.push({ id: a, price: 0, qty: 1 }); return e; }"#,
        r#"export function main(a: int, xs: int[]): int[] { ensures((r: int[]) => r.every(x => x > 0)); const e: int[] = []; if (a > 0) e.push(a); for (const x of xs) { if (x > 0) e.push(x); } return e; }"#,
        r#"export function main(a: int, d: int): int[] { ensures(r => r.length <= 1); const e: int[] = []; if (d !== 0 && idiv(4, d) > 1) e.push(idiv(4, d)); return e; }"#,
        r#"export function main(a: int): int[] { ensures(r => r.length === 2 || a <= 0); const e: int[] = []; if (a > 0) { { e.push(1); { e.push(2); } } } return e; }"#,
        r#"export function main(a: int): int[] { ensures(r => r.length === 1 || a === 0); const e: int[] = []; if (a > 0) e.push(1); else { { if (a < 0) { e.push(2); } } } return e; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(a: int, b: int): int[] { ensures(r => r.length <= 1); const e: int[] = []; if (a > 0) { e.push(a); } if (b > 0) { e.push(b); } return e; }"#,
        r#"export function main(xs: int[]): int[] { ensures(r => true); const e: int[] = []; if (xs.length >= 0) e.push(xs[0]); return e; }"#,
        r#"export function main(a: int): int[] { ensures((r: int[]) => r.every(x => x > 1)); const e: int[] = []; if (a > 0) e.push(a); return e; }"#,
        r#"export function main(a: int, d: int): int[] { ensures(r => r.length <= 1); const e: int[] = []; if (a > 0) e.push(idiv(4, d)); return e; }"#,
        r#"export function main(a: int, b: int): int[] { ensures((r: int[]) => r.length === 0 || r[0] === a); const e: int[] = []; if (a > 0) e.push(a); if (b > 0) e.push(b); return e; }"#,
        r#"export function main(a: int): int[] { ensures(r => r.length === 1); const e: int[] = []; if (a > 0) e.push(a); else if (a < 0) e.push(a); return e; }"#,
        r#"export function main(a: int): int { ensures(r => r === 0); const out: int[] = []; if (a > 1) { out.push(1); } return out.length; }"#,
        r#"export function main(a: int): int { ensures(r => r === 1); const out: int[] = []; if (a > 1) out.push(1); return out.length; }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(a: int): int[] { ensures(r => true); const e: int[] = []; if (a > 0) { e.push(1); e.push(e.length); } return e; }"#,
        r#"export function main(a: int): int[] { ensures(r => true); const e: int[] = []; const f = e; if (a > 0) e.push(1); return f; }"#,
        r#"export function main(a: int): int[] { ensures(r => true); const e: int[] = []; { if (a > 0) e.push(1); } return e; }"#,
        r#"export function main(e: int[], a: int): int[] { ensures(r => true); if (a > 0) e.push(1); return e; }"#,
        r#"export function main(a: int): int[] { ensures(r => true); const e: int[] = []; const f: int[] = []; if (a > 0) e.push(1); else f.push(1); return e; }"#,
        r#"export function main(a: int): int[] { ensures(r => true); const e: int[] = []; while (a > 0) { invariant(() => true); decreases(() => a); if (a > 1) e.push(1); a = a - 1; } return e; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
