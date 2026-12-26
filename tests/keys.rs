//! Numbers as names in constant objects.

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
fn numbers_can_be_names() {
    for code in [
        r#"export function main(l: 1 | 2 | 3): int { ensures(r => r >= 5); return RATE[l]; } const RATE = { 1: 5, 2: 9, 3: 20 };"#,
        r#"export function main(u: Unit): string { requires(u === 0 || u === 1 || u === 10); ensures(r => r !== ""); return Unit[u]; } enum Unit { Piece, Box, Pallet = 10 }"#,
        r#"export function main(u: Unit): string { requires(u === Unit.Box); ensures(r => r === "Box"); return Unit[u]; } enum Unit { Piece, Box, Pallet = 10 }"#,
        r#"export function main(l: 1 | 2): int { ensures(r => r === l * 10); return T4[l].fee; } const T4 = Object.freeze({ 1: Object.freeze({ fee: 10 }), 2: Object.freeze({ fee: 20 }) });"#,
        r#"export function main(x: int): int { ensures(r => r === 7 || r === 8); if (x === 404 || x === 500) { return C5[x]; } return 7; } const C5 = { 404: 7, 500: 8, other: 3 };"#,
        r#"export function main(x: int, d: int): int { requires(d > 0 && x >= 0 && x < 2 * d); ensures(r => r >= 4); return C6[idiv(x, d)]; } const C6 = { 0: 4, 1: 6 };"#,
        r#"export function main(x: int): int { requires(x === -1); ensures(r => r === 4); return C7[x]; } const C7 = { "-1": 4, "01": 9, "1.5": 3, "-0": 2 };"#,
        r#"export function main(l: Level): string { requires(l === 1 || l === 2); ensures(r => r.length > 2); return `${N8[l]}!`; } enum Level { Low = 1, High } const N8 = { 1: "low", 2: "high" } as const; function z(l: Level): int { return l; }"#,
        r#"export function main(x: int): int { requires(x >= 0 && x < 9); ensures(r => r >= 4); return C9[k9(x)]; } const C9 = { 0: 4, 1: 6 }; function k9(x: int): 0 | 1 { ensures(r => true); return x > 3 ? 1 : 0; }"#,
        r#"export function main(l: 1 | 2, m: 1 | 2): int { ensures(r => r >= 1); return A10[A10[l] === 2 ? 1 : m]; } const A10 = { 1: 2, 2: 1 };"#,
        r#"export function main(xs: int[]): int { requires(xs.every(x => x === 1 || x === 2)); ensures(r => r >= 0); return xs.filter(x => C11[x] > 5).length; } const C11 = { 1: 2, 2: 9 };"#,
        r#"export function main(l: 1 | 2): int { ensures(r => r > 0); const k = l === 1 ? A12[l] : 3; return A12[k]; } const A12 = { 1: 2, 2: 7, 3: 1 };"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(l: Level): string { ensures(r => r.length > 2); return `${N8[l]}!`; } enum Level { Low = 1, High } const N8 = { 1: "low", 2: "high" } as const; function z(l: Level): int { return l; }"#,
        r#"export function main(l: int): int { ensures(r => r >= 5); return RATE[l]; } const RATE = { 1: 5, 2: 9 };"#,
        r#"export function main(u: Unit): string { ensures(r => r !== ""); return Unit[u]; } enum Unit { Piece, Box }"#,
        r#"export function main(l: 1 | 2): int { ensures(r => r === 5); return RATE[l]; } const RATE = { 1: 5, 2: 9 };"#,
        r#"export function main(x: int): int { requires(x === 1 || x === 0); ensures(r => r >= 0); return C7n[x]; } const C7n = { "01": 9, "1.5": 3, "-0": 2, 1: 1 };"#,
        r#"export function main(x: int, d: int): int { requires(x >= 0 && x < 2); ensures(r => r >= 4); return C5n[idiv(x, d)]; } const C5n = { 0: 4, 1: 6 };"#,
        r#"export function main(xs: int[]): int { ensures(r => r >= 0); return xs.filter(x => C12[x] > 5).length; } const C12 = { 1: 2, 2: 9 };"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(l: 1 | 2): int { ensures(r => true); return X1[l]; } const X1 = { a: 5, b: 9 };"#,
        r#"export function main(l: 1 | 2): int { ensures(r => true); return X2[l]; } const X2 = { 1: 5, 2: "a" };"#,
        r#"export function main(l: 1 | 2): int { ensures(r => true); return X3[l]; } const X3 = { 1: 5, 2: 6 }; (X3 as any)[l0] = 7; const l0 = 1;"#,
        r#"export function main(l: 1 | 2): string { ensures(r => true); return X4[l]; } const enum X4 { A = 1, B = 2 }"#,
        r#"export function main(n: 1 | 2): boolean { ensures(r => r); const t = X5[n]; return t.length === 2; } type P5 = { 0: int, 1: int, length?: int }; const X5: Readonly<Record<number, P5>> = Object.freeze({ 1: Object.freeze({ 0: 3, 1: 9 }), 2: Object.freeze({ 0: 4, 1: 9 }) });"#,
        r#"export function main(k: "a" | "b"): int { ensures(r => r === 2); const t = X6[k]; return t.length; } const X6: Readonly<Record<string, any>> = Object.freeze({ a: Object.freeze({ 0: 3, 1: 9 }), b: Object.freeze({ 0: 4, 1: 9 }) });"#,
        r#"export function main(n: 1 | 2): int { ensures(r => r >= 3); const [a, b] = X7[n]; return a; } const X7: Readonly<Record<number, any>> = Object.freeze({ 1: Object.freeze({ 0: 3, 1: 9 }), 2: Object.freeze({ 0: 4, 1: 9 }) });"#,
        r#"export function main(n: 0 | 1): int { ensures(r => r === 2); const t = X8[n]; return t.length; } const X8: readonly any[] = Object.freeze([Object.freeze({ 0: 3, 1: 9 }), Object.freeze({ 0: 4, 1: 9 })]);"#,
        r#"export function main(r: Record<"0" | "1", int>): int { ensures(x => x === 2); return (r as any).length; }"#,
        r#"export function main(r: Record<"0" | "1", int> & { length?: int }): boolean { ensures(x => x); return r.length === 2; }"#,
        r#"export function main(r: R11): boolean { ensures(x => x); return r.length === 2; } interface R11 extends Record<"0" | "1", int> { length?: int }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
