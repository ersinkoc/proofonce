//! Optional fields and parameters, `undefined` and `null`.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, assert, isInt, idiv } from \"./proofonce.ts\";
interface P { price: int; off?: int; tier?: \"gold\" | \"none\"; on?: boolean; nil: int | null; at?: Date }
interface U { price: int; nil: int | null }
interface D { at: Date; off?: int }
function id(n: int): int { requires(n > 0); ensures(r => r === n); return n; }
function opt(n?: int): int { ensures(r => r === (n === undefined ? 7 : n)); return n ?? 7; }
function off(p: P): int { ensures(r => r === (p.off ?? 0)); return p.off ?? 0; }
function price(p: P): int { ensures(r => r === p.price); return p.price; }\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{code}\n{d:?}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

fn refused(code: &str) -> String {
    match front::parse(&format!("{HEAD}{code}")) {
        Ok(_) => panic!("must be refused: {code}"),
        Err(d) => d[0].msg.clone(),
    }
}

#[test]
fn checks_are_followed() {
    for code in [
        "function f(p: P): int { requires(p.price > 0 && p.price < 100); requires(p.off === undefined || (p.off >= 0 && p.off <= p.price)); ensures(r => r >= 0 && r <= p.price); return p.price - (p.off ?? 0); }",
        "function f(p: P): int { ensures(r => p.off === undefined ? r === 0 : r === p.off); if (p.off === undefined) return 0; return p.off; }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 0)); if (p.off !== undefined) { return p.off; } return 0; }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 0)); return p.off == null ? 0 : p.off!; }",
        "function f(p: P): boolean { ensures(r => r === (p.off !== undefined && p.off > 3)); return p.off !== undefined && p.off > 3; }",
        "function f(p: P): boolean { ensures(r => r); return p.off === undefined || p.off === p.off; }",
        "function f(p: P): int { ensures(r => r === (p.nil ?? 1)); const n = p.nil; if (n === null) return 1; return n; }",
        "function f({ price, off }: P): int { ensures(r => off === undefined ? r === price : r === off); return off ?? price; }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 0)); const { off } = p; if (off === undefined) return 0; return off; }",
        // Comparing is always possible, and says that it is there.
        "function f(p: P): int { ensures(r => r === 0 || r === 5); if (p.off === 5) return p.off; return 0; }",
        "function f(p: P): boolean { ensures(r => !r || p.tier !== undefined); return p.tier === \"gold\"; }",
        "function f(p: P): boolean { ensures(r => r || p.tier === \"gold\"); return p.tier !== \"gold\"; }",
        "function f(p: P): boolean { ensures(r => !r || p.on !== undefined); return p.on === true; }",
        "function f(a?: int, b?: int): boolean { ensures(r => r === ((a === undefined && b === undefined) || (a !== undefined && b !== undefined && a === b))); return a === b; }",
        "function f(p: P): boolean { ensures(r => !r || (p.off !== undefined && p.nil !== null && p.off === p.nil)); return p.off === p.nil; }",
        "function f(a: int | null, b: int | undefined): int { ensures(r => r === 1 || r === 2 || r === 3); if (a === null) return 1; if (b === undefined) return 2; return a === b ? 3 : 1; }",
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn missing_values_are_passed_on() {
    for code in [
        "function f(): int { ensures(r => r === 14); return opt() + opt(undefined); }",
        "function f(a: int): int { requires(a < 99); ensures(r => r === a); return opt(a); }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 7)); return opt(p.off); }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 0)); return off(p); }",
        "function f(a: int): int { ensures(r => r === 0); return off({ price: a, nil: null }); }",
        "function f(a: int): int { ensures(r => r === a); return off({ price: 1, nil: 2, off: a }); }",
        "function f(p: P): int { ensures(r => r === 0); return off({ ...p, off: undefined }); }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 0)); const q = { ...p, price: 3 }; return off(q); }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 7)); const n: int | undefined = p.off; return opt(n); }",
        "function f(): int { ensures(r => r === 5); const n: int | undefined = 5; return n ?? 1; }",
        // It is known that this one is there.
        "function f(p: P): int { requires(p.off !== undefined && p.off > 0); ensures(r => r === p.off); return id(p.off); }",
        // A type that does not mention a field says nothing about it, which is fine as long as nobody asks.
        "function f(u: U): int { ensures(r => r === u.price); return price(u); }",
        "function f(u: U): int { ensures(r => r === u.price); const p: P = u; return price(p); }",
        "function all(ps: P[]): boolean { ensures(r => r === ps.every(p => p.price > 0)); return ps.every(p => p.price > 0); } function f(us: U[]): boolean { ensures(r => true); return all(us); }",
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn lists_have_items_with_missing_fields() {
    let small = "requires(ps.length < 100 && ps.every(p => p.off === undefined || (p.off >= 0 && p.off < 100)));";
    for code in [
        format!("function f(ps: P[]): int {{ {small} ensures(r => r === ps.reduce((s, p) => s + (p.off ?? 0), 0)); let s = 0; for (const p of ps) {{ if (p.off !== undefined) s += p.off; }} return s; }}"),
        format!("function f(ps: P[]): int {{ {small} ensures(r => r >= 0); let s = 0; for (const {{ off }} of ps) {{ if (off === undefined) continue; s += off; }} return s; }}"),
        format!("function f(ps: P[]): int {{ {small} ensures(r => ps.every(p => p.off === undefined || p.off <= r)); let m = 0; for (let i = 0; i < ps.length; i++) {{ m = Math.max(m, ps[i].off ?? 0); }} return m; }}"),
        "function f(ps: P[]): boolean { ensures(r => r === !ps.some(p => p.off === undefined)); return ps.every(p => p.off !== undefined); }".to_string(),
        "function f(ps: P[]): int { requires(ps.length > 0 && ps.every(p => p.off !== undefined && p.off > 3)); ensures(r => r > 3); return ps[0].off!; }".to_string(),
        "function f(ps: P[]): boolean { ensures(r => true); return ps.every(p => p.off === undefined || p.off < 1 || id(p.off) > 0); }".to_string(),
    ] {
        let r = reports(&code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn unchecked_uses_and_wrong_claims_are_refuted() {
    for (code, fail) in [
        ("function f(p: P): int { ensures(r => true); return p.off!; }", Fail::Missing),
        ("function f(n: int | null): int { ensures(r => true); return n!; }", Fail::Missing),
        ("function f(p: P): boolean { ensures(r => true); return p.off! > 3 && p.off !== undefined; }", Fail::Missing),
        ("function f(p: P): int { ensures(r => true); if (p.off === undefined) return p.off!; return 1; }", Fail::Missing),
        ("function f(p: P): int { requires(p.off! > 0); ensures(r => r > 0); return p.off!; }", Fail::Missing),
        ("function f(p: P): int { ensures(r => r === p.off!); return 1; }", Fail::Missing),
        ("function f(p: P): int { requires(p.off === undefined || p.off > 0); ensures(r => true); return id(p.off!); }", Fail::Missing),
        ("function f(p: P): int { ensures(r => true); return opt(p.nil!); }", Fail::Missing),
        ("function f(ps: P[]): boolean { ensures(r => true); return ps.every(p => p.off! > 0); }", Fail::Missing),
        ("function f(ps: P[]): int { requires(ps.length < 9); ensures(r => true); return ps.reduce((s, p) => s + (p.off! > 0 ? 1 : 0), 0); }", Fail::Missing),
        ("function f(ps: P[]): int { ensures(r => true); let n = 0; for (const p of ps) { if (p.off! > 0) n = 1; } return n; }", Fail::Missing),
        ("function f(ps: P[]): boolean { ensures(r => true); return ps[1].off === undefined; }", Fail::Place),
        ("function f(ps: P[]): int { ensures(r => true); return ps[1].off ?? 1; }", Fail::Place),
        ("function f(ps: P[]): int { ensures(r => true); const { off } = ps[1]; return 1; }", Fail::Place),
        ("function f(ps: P[]): int { ensures(r => true); return opt(ps[1].off); }", Fail::Place),
        // The other side is computed, whether or not the value is there.
        ("function f(p: P, a: int): boolean { ensures(r => true); return p.off === id(a); }", Fail::CallRequires(0, 0)),
        ("function f(p: P, a: int): boolean { ensures(r => true); if (p.off !== undefined) return true; return p.off === id(a); }", Fail::CallRequires(0, 0)),
        ("function f(p: P, a: int): boolean { ensures(r => true); if (p.off !== undefined) return true; return id(a) === p.off; }", Fail::CallRequires(0, 0)),
        ("function f(p: P, a: int): boolean { ensures(r => true); return id(a) !== p.off; }", Fail::CallRequires(0, 0)),
        ("function f(p: P, a: int): int { ensures(r => true); return p.off ?? id(a); }", Fail::CallRequires(0, 0)),
        ("function f(p: P): int { ensures(r => r !== 7); return opt(p.off); }", Fail::Ensures(0)),
        ("function f(p: P): int { ensures(r => r !== 0); return p.off ?? 0; }", Fail::Ensures(0)),
        ("function f(p: P): boolean { ensures(r => p.off !== undefined || r); return p.off === 0; }", Fail::Ensures(0)),
        ("function f(p: P): boolean { ensures(r => p.tier !== undefined || !r); return p.tier !== \"gold\"; }", Fail::Ensures(0)),
        ("function f(p: P): int { ensures(r => p.off === undefined); return 1; }", Fail::Ensures(0)),
        ("function f(p: P): boolean { ensures(r => r); return p.off === p.nil; }", Fail::Ensures(0)),
        ("function f(a?: int, b?: int): boolean { ensures(r => !r || a !== undefined); return a === b; }", Fail::Ensures(0)),
        ("function f(p: P): int { ensures(r => r === (p.nil ?? 0)); return p.nil === null ? 1 : p.nil; }", Fail::Ensures(0)),
    ] {
        let r = reports(code).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == fail && matches!(p.verdict, Verdict::Refuted(_) | Verdict::Suspect { .. })), "{code}\n{r:?}");
    }
}

#[test]
fn what_is_not_known_is_refused() {
    for (code, part) in [
        // TypeScript lets these through, but the field can hold anything.
        ("function f(u: U): int { ensures(r => true); return off(u); }", "does not mention `u.off`"),
        ("function f(u: U): int { ensures(r => true); const p: P = u; return off(p); }", "does not mention"),
        ("function f(u: U): int { ensures(r => true); const p: P = u; return p.off ?? 0; }", "does not mention"),
        ("function f(u: U): int { ensures(r => true); return off({ ...u, price: 1 }); }", "does not mention"),
        ("function f(u: U): int { ensures(r => true); const q = { ...u }; return off(q); }", "does not mention"),
        ("function has(p: P): boolean { ensures(r => r === (p.off === undefined)); return p.off === undefined; } function f(us: U[]): boolean { ensures(r => true); return us.every(has); }", "does not mention"),
        ("function any(ps: P[]): boolean { ensures(r => r === ps.some(p => p.off === 1)); return ps.some(p => p.off === 1); } function f(us: U[]): boolean { ensures(r => true); return any(us); }", "does not mention"),
        // Reading it through another function is reading it.
        ("function deep(p: P): int { ensures(r => true); return off(p); } function f(u: U): int { ensures(r => true); return deep(u); }", "does not mention"),
        ("function f(p: P): boolean { ensures(r => true); return p.nil === undefined; }", "never `undefined`"),
        ("function f(p: P): boolean { ensures(r => true); return p.off === null; }", "never `null`"),
        ("function f(p: P): int { ensures(r => true); return opt(p.nil); }", "but not `null`"),
        ("function f(p: P): int { ensures(r => true); return opt(null); }", "but not `null`"),
        ("function f(a: int): boolean { ensures(r => true); return a === undefined; }", "never missing"),
        ("function f(a: int): int { ensures(r => true); return a ?? 1; }", "only supported after"),
        ("function f(a: int): int { ensures(r => true); return a!; }", "only supported for"),
        ("function f(p: P): int { ensures(r => true); if (!p.off) return 1; return 2; }", "but also `0`"),
        ("function f(p: P): int { ensures(r => true); if (p.off) return 1; return 2; }", "but also `0`"),
        ("function f(p: P): int { ensures(r => true); return id(undefined); }", "`undefined` can only"),
        ("function f(): int { ensures(r => true); const x = undefined; return 1; }", "always `undefined`"),
        ("function f(): int { ensures(r => true); const x = null; return 1; }", "always `null`"),
        ("function f(p: P): int { ensures(r => true); let x = p.off; x = 1; return 1; }", "cannot be reassigned"),
        ("function f(a: int | null | undefined): int { ensures(r => true); return 1; }", "also `undefined`"),
        ("function f(a?: int | null): int { ensures(r => true); return 1; }", "also `undefined`"),
        ("function f(p: P | null): int { ensures(r => true); return 1; }", "can be `null` is not supported"),
        ("function f(p?: P): int { ensures(r => true); return 1; }", "can be `undefined` is not supported"),
        ("function f(xs: (int | undefined)[]): int { ensures(r => true); return 1; }", "items that may be missing"),
        ("function f(a: int): int | undefined { ensures(r => true); return a; }", "returning `undefined`"),
        ("function f(a: int): { x?: int } { ensures(r => true); return { x: a }; }", "returning `undefined`"),
        ("function f(p: P): boolean { ensures(r => true); return p.at === undefined; }", "`Date` is not declared"),
        ("function f(ds: D[]): int { requires(true); const d: { at: Date } = ds[5]; return 1; }", "none of the fields"),
        ("function f(undefined: int): int { requires(true); return 1; }", ""),
    ] {
        let msg = refused(code);
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}
