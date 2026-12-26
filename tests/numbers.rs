//! Types that are some whole numbers, and `enum`.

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
fn numbers_and_enums_as_types_are_proved() {
    for code in [
        r#"export function main(n: 1 | 2 | 3): int { ensures(r => r <= 3); return n; }"#,
        r#"export function main(vat: 7 | 19, net: int): int { requires(net >= 0 && net < 1000000); ensures(r => r >= net); return net + Math.floor((net * vat) / 100); }"#,
        r#"export function main(x: int): 0 | 1 { ensures(r => r === 0 || x > 0); return x > 0 ? 1 : 0; }"#,
        r#"export function main(l: Level): int { ensures(r => r >= 10); switch (l) { case 1: return 10; case 2: return 20; default: return 30; } } type Level = 1 | 2 | 3;"#,
        r#"export function main(x: int): int { ensures(r => r <= 2); return step(x > 5 ? 2 : 1); } function step(n: 1 | 2): int { ensures(r => r === n); return n; }"#,
        r#"export function main(o: { side: -1 | 1; q: int }): int { requires(o.q > 0 && o.q < 100); ensures(r => r !== 0); return o.side * o.q; }"#,
        r#"export function main(n?: 1 | 2): int { ensures(r => true); return n ?? 5; }"#,
        r#"export function main(l: Level): string { ensures(r => r !== ""); return NAMES[l]; } type Level = 0 | 1; const NAMES = ["a", "b"];"#,
        r#"export function main(n: 1 | 2): int { ensures(r => r >= 1 && r <= 3); n = n === 1 ? 2 : 1; const m: 1 | 2 = n; return m + 1; }"#,
        r#"export function main(xs: (1 | 2)[]): int { ensures(r => r >= 0); return xs.length; }"#,
        r#"export function main(x: 5): 5 { return x; }"#,
        r#"export function main(x: int | 5): int { ensures(r => r === x); return x; }"#,
        r#"export function main(c: Color): int { ensures(r => r >= 0); return c === Color.Red ? 0 : 1; } enum Color { Red, Green = 5, Blue }"#,
        r#"export function main(x: int): int { ensures(r => r === 6); return C21.Blue; } enum C21 { Red, Green = 5, Blue }"#,
        r#"export function main(m: Mode): int { ensures(r => r === 1 || r === 2); switch (m) { case Mode.On: return 1; case Mode.Off: return 2; } } enum Mode { On = "on", Off = "off" }"#,
        r#"export function main(x: int): string { ensures(r => r === "Green"); return C23[5]; } enum C23 { Red, Green = 5, Blue }"#,
        r#"export function main(x: int): string { requires(x === 0 || x === 1); ensures(r => r === "A" || r === "B"); return C24[x]; } enum C24 { A, B }"#,
        r#"export function main(x: int): Mode25 { ensures(r => r === "on" || x <= 0); return x > 0 ? Mode25.On : Mode25.Off; } enum Mode25 { On = "on", Off = "off" }"#,
        r#"export function main(s: S26): int { ensures(r => r >= 0); return s.kind === K26.A ? 1 : 0; } enum K26 { A = "a", B = "b" } interface S26 { kind: K26 }"#,
        r#"export function main(c: C27.A | C27.B): int { ensures(r => r === c); return c; } enum C27 { A, B, D }"#,
        r#"export function main(x: int): boolean { ensures(r => r); return C28.A === C28.B; } enum C28 { A = 1, B = 1 }"#,
        r#"export function main(n: 1 | 2 = 1): int { ensures(r => r < 3); return n; }"#,
        r#"export function main(x: int): string { ensures(r => r === "B"); return C30[1]; } enum C30 { A = 1, B = 1 }"#,
        r#"export function main(x: int): string { ensures(r => r === "safe"); return E38.B; } enum E38 { B = ("safe"), A = "B" }"#,
        r#"export function main(x: int): int { ensures(r => r === 7); return P37.All + P37.Same - P37.Same; } enum P37 { Read = 1 << 0, Write = 1 << 1, Run = 1 << 2, All = Read | Write | Run, Same = Write }"#,
        r#"export function main(x: int): string { ensures(r => r === "C"); return P38[1]; } enum P38 { A = 1, B = 2, C = A }"#,
        r#"export function main(n: int): boolean { requires(n > 50); ensures(r => !r); const f = (a: int) => P39.some(b => a + b === n); const y = f(1); return P39.some(a => f(a)) || y; } const P39 = [1, 2, 3, 4, 5, 6, 7, 8];"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(n: 1 | 2 | 3): int { ensures(r => r <= 2); return n; }"#,
        r#"export function main(x: int): 0 | 1 { ensures(r => true); return x; }"#,
        r#"export function main(x: int): int { ensures(r => true); return step(x); } function step(n: 1 | 2): int { ensures(r => r === n); return n; }"#,
        r#"export function main(x: int): { a: 1 | 2; b: int } { ensures(r => r.b === 0); return { a: x, b: 0 }; }"#,
        r#"export function main(c: Color20): int { ensures(r => r >= 0); return c; } enum Color20 { Red, Green }"#,
        r#"export function main(x: int): string { ensures(r => r === "A"); return C23n[1]; } enum C23n { A = 1, B = 1 }"#,
        r#"export function main(c: C24n): int { ensures(r => r >= 0); return f24(c); } enum C24n { A } function f24(n: 0 | 1): int { ensures(r => r === n); return n; }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(x: int): int { ensures(r => r === 0 || r === 1); return one(x) ; } function one(x: int): 0 | 1 { return x > 3 ? 1 : 0; }"#,
        r#"export function main(n: 1 | 1.5): int { ensures(r => true); return 1; }"#,
        r#"export function main(n: 1 | "a"): int { ensures(r => true); return 1; }"#,
        r#"export function main(x: int): int { ensures(r => r === 2); return Object.keys(C21n).length; } enum C21n { A, B }"#,
        r#"export function main(n: 1 | 2 = 3): int { ensures(r => r < 3); return n; }"#,
        r#"export function main(x: int): int { ensures(r => true); return C20x.B; } enum C20x { A = 1, B = f() } function f(): number { return 1; }"#,
        r#"export function main(x: int): int { ensures(r => r === 1); return C21x.B; } enum C21x { B = 1 } (C21x as any).B = 7;"#,
        r#"export function main(x: int): int { ensures(r => r === x); return Math.max(x, x); } enum Math { max = 1 }"#,
        r#"export function main(x: int): int { ensures(r => true); return C23x.Z; } enum C23x { B = 1 }"#,
        r#"export function main(x: int): int { ensures(r => true); return C24x.A; } enum C24x { A = 1 } enum C24x { B = 2 }"#,
        r#"export function main(x: int): int { ensures(r => true); return C25x.A; } declare enum C25x { A = 1 }"#,
        r#"export function main(c: C26x): int { ensures(r => true); return 1; } enum C26x { A = 1, B = "b" }"#,
        r#"export function main(C27x: int): int { ensures(r => r === 1); return C27x.A; } enum C27x { A = 1 }"#,
        r#"export function main(x: int): string { ensures(r => r === "5"); return String(5); } enum String { A = 1 }"#,
        r#"export function main(x: int): int { ensures(r => r === 1); enum C { A = 2 } return C.A; } enum C { A = 1 }"#,
        r#"export function main(x: int): string { ensures(r => r === "A"); return C34[1]; } const enum C34 { A = 1 }"#,
        r#"export function main(x: int): string { ensures(r => r === "safe"); return E35.B; } enum E35 { B = "safe", A = "B" as any }"#,
        r#"export function main(x: int): string { ensures(r => r === "safe"); return E36.B; } enum E36 { B = "safe", A = <any>"B" }"#,
        r#"export function main(x: int): string { ensures(r => r === "safe"); return E37.B; } enum E37 { B = "safe", A = "B"! }"#,
        r#"export function main(x: int): int { ensures(r => true); return X38.A; } enum X38 { A = 1, B = x9 } const x9 = 4;"#,
        r#"export function main(n: int): boolean { ensures(r => true); const f = (a: int) => X39.some(b => a + b === n); return X39.some(a => f(a)); } const X39 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];"#,
        r#"export function main(n: int): boolean { ensures(r => true); return X40.some(a => { const f = (c: int) => X40.some(b => c + b === n); return f(a); }); } const X40 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
