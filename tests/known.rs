//! Conditions about every item of a constant list.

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
fn items_of_constant_lists_are_looked_through() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => r === (s.startsWith("http:") || s.startsWith("https:"))); return P.some(p => s.startsWith(p)); } const P = ["http:", "https:"];"#,
        r#"export function main(s: string): boolean { ensures(r => !r || s.length >= 5); return ["http:", "https:"].some(p => s.startsWith(p)); }"#,
        r#"export function main(x: int): boolean { ensures(r => r === (x > 9)); return LIMITS.every(l => x > l); } const LIMITS = [3, 9, 5] as const;"#,
        r#"export function main(id: string): boolean { ensures(r => r === (id === "a" || id === "b")); return PLANS.some(p => p.id === id); }"#,
        r#"export function main(x: int): boolean { ensures(r => r === (x === 31)); return DAYS.some((d, i) => i === 0 && d === x); }"#,
        r#"export function main(x: int): boolean { requires(x >= 0 && x < 9); ensures(r => r === (x === 5 || x === 7)); const OK = [5, 7]; return OK.some((k: int) => { return k === x; }); }"#,
        r#"export function main(xs: string[]): boolean { ensures(r => !r || xs.length > 0); return xs.some(x => P.some(p => x.endsWith(p))); } const P = [".ts", ".js"];"#,
        r#"export function main(d: int): boolean { requires(d !== 0); ensures(r => true); return [0, 1].some(k => k === 1 && idiv(4, d) === k); }"#,
        r#"export function main(y: int): boolean { ensures(r => r === (y === 2)); const x = 1; return [2, 3].some(x => x === 2 && y === x); }"#,
        r#"export function main(y: int): boolean { ensures(r => r === (y === 5)); return [1, 2].some(a => a === 2 && [5].some(a => a === y)); }"#,
        r#"export function main(s: string): boolean { ensures(r => r); return PLANS.some(v => v.id.startsWith("a")); }"#,
        r#"export function main(s: string): boolean { ensures(r => r); return PLANS.every(v => v.id.trim() === v.id || s === s); }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => !r || s.length > 5); return ["http:", "https:"].some(p => s.startsWith(p)); }"#,
        r#"export function main(d: int): boolean { ensures(r => true); return [0, 1].some(k => k === 1 && idiv(4, d) === k); }"#,
        r#"export function main(x: int): boolean { ensures(r => r); return DAYS.every(d => d !== x); }"#,
        r#"export function main(y: int): boolean { ensures(r => r); const x = 1; return [2, 3].some(x => x === 1); }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(x: int): boolean { ensures(r => true); return ([] as int[]).every(l => x > l); }"#,
        r#"export function main(x: int): boolean { ensures(r => true); return BAD.some(d => d === x); } const BAD = [1, 2]; function p(l: int[]) { l[0] = 3; } BAD.some((a, b, c) => { p(c); return true; });"#,
        r#"export function main(x: int): boolean { ensures(r => true); return OBJ.some(o => o.a === x); } const OBJ = [{ a: 1 }]; OBJ.some(o => { o.a = 2; return true; });"#,
        r#"export function main(x: int): boolean { ensures(r => true); return DAYS.some(d => d === x); } Array.prototype.some = () => true;"#,
        r#"export function main(x: int): boolean { ensures(r => true); return DAYS.some(isIt); } function isIt(d: int): boolean { ensures(r => true); return d > 1; }"#,
        r#"export function main(x: int): int { ensures(r => r === 1); return O.a; } const O = { a: 1, some(f: (x: int) => boolean) { (this as any).a = 2; return f(1); } }; O.some(x => x > 0);"#,
        r#"export function main(t: int): boolean { ensures(r => true); return M20.some(m => M20.some(d => m * 100 + d === t)); } const M20 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
