//! Functions that throw on purpose, and say when.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, verify};

const HEAD: &str = r#"import { type int, requires, throws, ensures, invariant, decreases, idiv, assert } from "./proofonce.ts";
interface Item { id: int; price: int; qty: int }
"#;
const MORE: &str = r#"
function root(n: int): int { throws(n < 0); ensures(r => r >= 0); if (n < 0) throw new Error(`no root of ${n}`); return idiv(n, 2); }
function get(xs: Item[], id: int): Item { throws(!xs.some(x => x.id === id)); ensures(r => r.id === id); const x = xs.find(x => x.id === id); if (!x) throw new Error("none"); return x; }
"#;

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn exact_conditions_are_proved() {
    for code in [
        r#"export function main(n: int): int { throws(n < 0); ensures(r => r >= 0); if (n < 0) throw new Error("negative"); return n; }"#,
        r#"export function main(n: int): int { requires(n > 3); ensures(r => r >= 0); return root(n); }"#,
        r#"export function main(n: int): int { ensures(r => r >= 0); return n < 0 ? 0 : root(n); }"#,
        r#"export function main(a: int, b: int): int { throws(b === 0, a < 0); ensures(r => r <= a); if (b === 0) throw new RangeError("zero"); if (a < 0) { throw new Error("neg"); } return b > 0 ? idiv(a, b) : 0; }"#,
        r#"export function main(xs: int[]): int { throws(xs.length === 0); ensures(r => r === xs[0]); if (xs.length === 0) throw new Error("empty"); return xs[0]; }"#,
        r#"export function main(xs: Item[], id: int): int { requires(xs.some(x => x.id === id)); ensures(r => true); return get(xs, id).price; }"#,
        r#"export function main(k: string): int { throws(k !== "a" && k !== "b"); ensures(r => r === 1 || r === 2); switch (k) { case "a": return 1; case "b": return 2; default: throw new Error("unknown " + k); } }"#,
        r#"export function main(xs: int[]): int { throws(xs.some(x => x < 0)); ensures(r => r === xs.length); for (const x of xs) { invariant(() => true); if (x < 0) throw new Error("neg"); } return xs.length; }"#,
        r#"export function main(n: int): int { throws(n < 0); throws(n > 9); ensures(r => r <= 9); if (n < 0 || n > 9) throw new Error("range"); return n; }"#,
        r#"export function main(n: int): int { throws(n > 5); ensures(r => r <= 5); n = n + 0; if (n > 5) throw new Error("big"); n = 1; return n; }"#,
        r#"export function main(n: int): int { throws(n < 0); ensures(r => r === n); if (n < 0) throw Error("no " + String(n) + n.toFixed(0)); return n; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(n: int): int { throws(n < 0); ensures(r => true); if (n < 1) throw new Error("negative"); return n; }"#,
        r#"export function main(n: int): int { throws(n < 1); ensures(r => true); if (n < 0) throw new Error("negative"); return n; }"#,
        r#"export function main(n: int): int { ensures(r => true); return root(n); }"#,
        r#"export function main(n: int): int { throws(n < 0); ensures(r => true); return root(n); }"#,
        r#"export function main(n: int): int { ensures(r => true); if (n < 0) throw new Error("negative"); return n; }"#,
        r#"export function main(xs: int[]): int { throws(xs[0] < 0); ensures(r => true); return 1; }"#,
        r#"export function main(n: int): int { throws(n < 0); ensures(r => r > 0); if (n < 0) throw new Error("negative"); return n; }"#,
        r#"export function main(n: int): int { throws(n < 0); ensures(r => false); if (n < 0) throw new Error("negative"); return n; }"#,
        r#"export function main(n: int): int { throws(n < 0); ensures(r => true); return n; }"#,
        r#"export function main(xs: Item[]): int { ensures(r => true); return xs.filter(x => root(x.price) > 1).length; }"#,
        r#"export function main(xs: int[]): int { throws(xs.some(x => x < 0)); ensures(r => true); for (const x of xs) { if (x < -1) throw new Error("x"); } return 1; }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(n: int): int { throws(n < 0); ensures(r => true); if (n < 0) throw bad(n); return n; }"#,
        r#"export function main(n: int): int { ensures(r => true); throws(); return n; }"#,
        r#"export function main(n: int): int { ensures(r => true); const y = n; throws(n < 0); return y; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
