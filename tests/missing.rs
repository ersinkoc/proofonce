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
        ("function f(xs: int[] | null): int { ensures(r => true); return 1; }", "that can be `null` is not supported"),
        ("function f(b?: { xs: int[] }): int { ensures(r => true); return 1; }", "that can be `undefined` is not supported"),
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

const USER: &str = "interface A { zip: int; floor?: int } interface E { at: Date } interface N { k: int; e: E }
interface Us { age: int; addr?: A; e?: E; n?: N; up?: A | undefined }
function zip(a?: A): int { ensures(r => r === (a?.zip ?? 3)); if (!a) return 3; return a.zip; }
function plain(a: A): int { ensures(r => r === a.zip); return a.zip; }
function nothing(e: E): int { ensures(r => r === 1); return 1; }
function maybe(e: E | undefined): boolean { ensures(r => r === (e === undefined)); return e === undefined; }\n";

#[test]
fn objects_can_be_missing() {
    for code in [
        "function f(u: Us | null): int { ensures(r => u === null ? r === 0 : r === u.age); if (!u) return 0; return u.age; }",
        "function f(u?: Us): int { ensures(r => r === (u?.age ?? 0)); return u ? u.age : 0; }",
        "function f(u: Us | null): int { ensures(r => r === (u?.addr?.floor ?? 7)); if (u && u.addr && u.addr.floor !== undefined) return u.addr.floor; return 7; }",
        "function f(u: Us | null): int { ensures(r => r === (u?.addr?.zip ?? 7)); const a = u?.addr; if (a === undefined) return 7; const { zip } = a; return zip; }",
        "function f(u: Us | null): boolean { ensures(r => r === (u !== null && u.age === 5)); return u?.age === 5; }",
        "function f(u: Us | null): boolean { ensures(r => r === (u === null || u.addr === undefined)); return u?.addr === undefined; }",
        "function f(u: Us | null): boolean { ensures(r => r === (u !== null && u.addr !== undefined && u.addr.zip > 3)); const a = u?.addr; return a !== undefined && a.zip > 3; }",
        "function f(u: Us): int { ensures(r => r === (u.addr?.zip ?? 3)); return zip(u.addr); }",
        "function f(u: Us): int { requires(u.addr !== undefined); ensures(r => r === u.addr!.zip); return plain(u.addr); }",
        "function f(): int { ensures(r => r === 3); return zip() + zip(undefined) - zip(undefined); }",
        "function f(): int { ensures(r => r === 8); return zip({ zip: 5 }) + zip(); }",
        "function f(u: Us | null): int { ensures(r => u === null || r === u.age); if (u === null) return 1; const v = { ...u, addr: undefined }; return v.age; }",
        "function f(u: Us): int { ensures(r => r === (u.addr?.zip ?? 3)); const a: A | undefined = u.addr; return zip(a); }",
        "function f(us: Us[]): boolean { ensures(r => r === us.every(u => u.addr?.zip === 1)); return !us.some(u => !u.addr || u.addr.zip !== 1); }",
        "function f(us: Us[]): int { ensures(r => us.every(u => (u.addr?.zip ?? 0) <= r)); let m = 0; for (const u of us) { if (u.addr && u.addr.zip > m) m = u.addr.zip; } return m; }",
        "function f(us: Us[]): int { requires(us.length < 99 && us.every(u => u.addr === undefined || (u.addr.zip > 0 && u.addr.zip < 9))); ensures(r => r === us.reduce((s, u) => s + (u.addr?.zip ?? 0), 0)); let s = 0; for (const u of us) { if (!u.addr) continue; s += u.addr.zip; } return s; }",
        "function f(us: Us[]): int { requires(us.length > 0); ensures(r => r === (us[0].addr?.zip ?? 3)); return zip(us[0].addr); }",
        "function f(u: Us): boolean { ensures(r => r === (u.e === undefined)); return maybe(u.e); }",
    ] {
        let r = reports(&format!("{USER}{code}"));
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn missing_objects_are_noticed() {
    for (code, fail) in [
        ("function f(u: Us | null): int { ensures(r => true); return u!.age; }", Fail::Missing),
        ("function f(u: Us | null): int { ensures(r => true); return u!.addr?.zip ?? 1; }", Fail::Missing),
        ("function f(u: Us): int { ensures(r => true); return u.addr!.zip; }", Fail::Missing),
        ("function f(u: Us): int { ensures(r => true); return u.addr!.floor ?? 1; }", Fail::Missing),
        ("function f(u: Us): boolean { ensures(r => true); return u.addr!.floor === undefined; }", Fail::Missing),
        ("function f(u: Us): int { ensures(r => true); const { zip } = u.addr!; return 1; }", Fail::Missing),
        ("function f(u: Us): int { ensures(r => true); const a = u.addr!; return 1; }", Fail::Missing),
        ("function f(u: Us): int { ensures(r => true); return plain(u.addr!); }", Fail::Missing),
        ("function f(u: Us): int { ensures(r => true); return plain(u.addr); }", Fail::Missing),
        ("function f(u: Us): int { ensures(r => true); const a: A = u.addr; return 1; }", Fail::Missing),
        ("function f(u: Us | null): int { ensures(r => true); const a = u!.addr; return 1; }", Fail::Missing),
        ("function f(u: Us | null): int { ensures(r => true); return zip(u!.addr); }", Fail::Missing),
        ("function f(u: Us | null): int { ensures(r => true); const v = { ...u!, age: 1 }; return v.age; }", Fail::Missing),
        ("function f(u: Us | null): int { requires(u!.age > 0); ensures(r => true); return 1; }", Fail::Missing),
        ("function f(u: Us | null): int { ensures(r => u!.age === r); return 1; }", Fail::Missing),
        ("function f(us: Us[]): boolean { ensures(r => true); return us.every(u => u.addr!.zip > 0); }", Fail::Missing),
        ("function f(us: Us[]): int { ensures(r => true); return us[0].addr?.zip ?? 1; }", Fail::Place),
        ("function f(us: Us[]): int { ensures(r => true); return zip(us[0].addr); }", Fail::Place),
        ("function f(us: Us[]): int { ensures(r => true); const a = us[0].addr; return 1; }", Fail::Place),
        ("function f(u: Us | null): int { ensures(r => r !== 3); return u?.addr?.zip ?? 3; }", Fail::Ensures(0)),
        ("function f(u: Us | null): boolean { ensures(r => !r || u !== null); return u?.addr === undefined; }", Fail::Ensures(0)),
        ("function f(u: Us | null): boolean { ensures(r => r || u !== null); return u?.age === 5; }", Fail::Ensures(0)),
        ("function f(u: Us): int { ensures(r => r !== 3); return zip(u.addr); }", Fail::Ensures(0)),
    ] {
        // `...u!` may be refused as well.
        let code = format!("{USER}{code}");
        let Ok(_) = front::parse(&format!("{HEAD}{code}")) else {
            assert!(code.contains("...u!"), "{code}\n{}", refused(&code));
            continue;
        };
        let r = reports(&code).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == fail && matches!(p.verdict, Verdict::Refuted(_) | Verdict::Suspect { .. })), "{code}\n{r:?}");
    }
}

#[test]
fn nothing_about_missing_objects_is_dropped() {
    for (code, part) in [
        ("function f(u: Us): int { ensures(r => true); return nothing(u.e!); }", "can be used"),
        ("function f(u: Us): int { ensures(r => true); if (u.e === undefined) return nothing(u.e); return 1; }", "none of the fields"),
        ("function f(u: Us): int { ensures(r => true); const e = u.e!; return 1; }", ""),
        ("function f(u: Us): int { ensures(r => true); const e = u.n!.e; return 1; }", ""),
        ("function f(u: Us): int { ensures(r => true); const o = { a: 1, e: u.n!.e }; return o.a; }", ""),
        ("function f(u: Us): int { ensures(r => true); return nothing(u.n!.e); }", ""),
        ("function f(u: Us): int { ensures(r => true); const { n: { k } } = u; return 1; }", "check it first"),
        ("function f({ n: { k } }: Us): int { ensures(r => true); return 1; }", "check it first"),
        ("function f(us: Us[]): boolean { ensures(r => true); return us.every(({ n: { k } }) => true); }", "check it first"),
        ("function f({ age }: Us | null): int { ensures(r => true); return 1; }", "plain name"),
        ("function f({ age }?: Us): int { ensures(r => true); return 1; }", ""),
        ("function f(u: Us | null, v: Us | null): boolean { ensures(r => true); return u === v; }", "objects can only be compared"),
        ("function f(u: Us | null): int { ensures(r => true); return u; }", "use its fields"),
        // This is `undefined`, and not `false`, if there is no `u`.
        ("function f(u: Us | null): boolean { ensures(r => true); return (u && u.age > 3) === false; }", "use its fields"),
        ("function f(u: Us | null): boolean { ensures(r => true); return u && u.age > 3; }", "use its fields"),
        ("function f(u: Us): int { ensures(r => true); return u?.age ?? 1; }", "never missing"),
        ("function f(u: Us): int { ensures(r => true); return u.age?.zip ?? 1; }", ""),
        ("function f(u: Us | null): int { ensures(r => true); return u?.addr!.zip; }", ""),
        ("function f(u: Us | null): int { ensures(r => true); return (u?.addr).zip; }", "MISSING"),
        ("function f(u: Us | null): int { ensures(r => true); return u?.[\"age\"] ?? 1; }", ""),
        ("function f(u: Us | null): int { ensures(r => true); return u?.missing ?? 1; }", "no field"),
        ("function f(u: Us | null): int { ensures(r => true); let v = u; v = null; return 1; }", "cannot be reassigned"),
        ("function f(u: { m: int | null } | null): int { ensures(r => true); return u?.m ?? 1; }", "also `undefined`"),
        ("function g(q?: { b?: int }): int { ensures(r => true); return q?.b ?? 1; } function f(x: { a: int }): int { ensures(r => true); return g(x); }", "does not mention"),
        ("function g(q?: { b?: int }): int { ensures(r => true); return q?.b ?? 1; } function f(x: { y: { a: int } }): int { ensures(r => true); const q: { b?: int } | undefined = x.y; return g(q); }", "does not mention"),
    ] {
        let code = format!("{USER}{code}");
        if part == "MISSING" {
            let r = reports(&code).pop().unwrap();
            assert!(r.problems.iter().any(|p| p.fail == Fail::Missing), "{code}\n{r:?}");
            continue;
        }
        let msg = refused(&code);
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}
