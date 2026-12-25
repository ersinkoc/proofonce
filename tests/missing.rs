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
        // A missing boolean counts as `false`, and there is no `0` to take it for.
        "function f(p: P): int { ensures(r => (r === 1) === (p.on === true)); if (p.on) return 1; return 0; }",
        "function f(p: P): int { ensures(r => (r === 1) === (p.on === undefined || p.on === false)); return !p.on ? 1 : 0; }",
        "function f(p: P): boolean { ensures(r => r === !(p.on ?? false)); return !p.on; }",
        // Default values in patterns.
        "function f({ price, off = 3 }: P): int { ensures(r => r === off); return off; }",
        "function f({ off = 3, on = true, tier = \"none\" }: P): int { ensures(r => r === 1 || off === 3 || !on || tier === \"none\"); return off === 3 || !on || tier === \"none\" ? 2 : 1; }",
        "function f(p: P): int { ensures(r => r === (p.off ?? 3)); const { off = 3 } = p; return off; }",
        "function f(p: P): int { ensures(r => r === (p.off ?? -3)); let { off: x = -3 } = p; const y = x; x = 9; return y; }",
        "function f(ps: P[]): boolean { ensures(r => r === ps.every(p => (p.off ?? 1) > 0)); return ps.every(({ off = 1 }) => off > 0); }",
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
        ("function f(p: P): boolean { ensures(r => !r || p.on !== undefined); return !p.on; }", Fail::Ensures(0)),
        ("function f(p: P): boolean { ensures(r => true); return p.on!; }", Fail::Missing),
        ("function f({ off = 3 }: P): int { ensures(r => r !== 3); return off; }", Fail::Ensures(0)),
        ("function f({ off = 3 }: P): int { ensures(r => r === 3); return off; }", Fail::Ensures(0)),
        ("function f({ off = 3 }: P): int { ensures(r => true); return off + 1; }", Fail::Overflow),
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
        ("function f({ nil = 3 }: P): int { ensures(r => true); return nil!; }", "never `undefined`"),
        ("function f({ price = 3 }: P): int { ensures(r => true); return price; }", "never `undefined`"),
        ("const N = 5; function f({ off = N }: P): int { ensures(r => true); return off; }", "default value"),
        ("function f({ off = 1 + id(3) }: P): int { ensures(r => true); return off; }", "default value"),
        ("function f({ off = true }: P): int { ensures(r => true); return 1; }", "another type"),
        ("function f({ at = 3 }: P): int { ensures(r => true); return 1; }", "`Date` is not declared"),
        ("function f({ off: { x } = 3 }: P): int { ensures(r => true); return 1; }", ""),
        ("function f(): int { ensures(r => true); const x = undefined; return 1; }", "always `undefined`"),
        ("function f(): int { ensures(r => true); const x = null; return 1; }", "always `null`"),
        ("function f(p: P): int { ensures(r => true); const x = p.off; x = 1; return 1; }", "cannot be reassigned"),
        ("function f(a: int | null | undefined): int { ensures(r => true); return 1; }", "also `undefined`"),
        ("function f(a?: int | null): int { ensures(r => true); return 1; }", "also `undefined`"),
        ("function f(xs: int[] | null): int { ensures(r => true); return 1; }", "that can be `null` is not supported"),
        ("function f(b?: { xs: int[] }): int { ensures(r => true); return 1; }", "that can be `undefined` is not supported"),
        ("function f(xs: (int | undefined)[]): int { ensures(r => true); return 1; }", "items that may be missing"),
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
        ("function f(u: Us | null): int { ensures(r => true); const v = u; v = null; return 1; }", "cannot be reassigned"),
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

const GIVE: &str = "function find(ps: P[], a: int): P2 | undefined { ensures(r => r === undefined || (r.price === a && r.off === 1)); ensures(r => (r !== undefined) === ps.some(p => p.price === a)); if (!ps.some(p => p.price === a)) return; return { price: a, off: 1 }; }
interface P2 { price: int; off?: int } interface A { zip: int; floor?: int }
function even(n: int): int | null { ensures(r => (r === null) === (n % 2 !== 0)); ensures(r => r === null || 2 * r === n); return n % 2 === 0 ? idiv(n, 2) : null; }
function where(a: int): { at?: A; n: int | null } { ensures(r => r.at === undefined || r.at.zip === a); ensures(r => (r.at !== undefined) === (a > 0) && r.n === a); if (a > 0) return { at: { zip: a }, n: a }; return { n: a }; }\n";

#[test]
fn missing_values_are_returned() {
    for code in [
        "function f(n: int): int { ensures(r => 2 * r === n || (r === 0 && n % 2 !== 0)); return even(n) ?? 0; }",
        "function f(n: int): boolean { ensures(r => r === (n % 2 === 0)); return even(n) !== null; }",
        "function f(n: int): int { requires(n % 2 === 0); ensures(r => 2 * r === n); return even(n)!; }",
        "function f(n: int): int { ensures(r => r === 1 || 2 * r === n); const h = even(n); if (h === null) return 1; return h; }",
        "function f(ps: P[], a: int): int { ensures(r => r === a || r === 0); const p = find(ps, a); if (!p) return 0; return p.price; }",
        "function f(ps: P[], a: int): int { ensures(r => r === a || r === 0); return find(ps, a)?.price ?? 0; }",
        "function f(ps: P[], a: int): int { requires(a < 99 && ps.some(p => p.price === a)); ensures(r => r === a + 1); return find(ps, a)!.price + (find(ps, a)?.off ?? 7); }",
        "function f(ps: P[], a: int): boolean { ensures(r => r === ps.some(p => p.price === a)); if (find(ps, a)) return true; return false; }",
        "function f(ps: P[], a: int): boolean { ensures(r => !r || a > 5); return a > 5 && !!find(ps, a); }",
        "function f(ps: P[], a: int): P2 | undefined { ensures(r => r === undefined || r.price === a); return find(ps, a); }",
        "function f(a: int): int { ensures(r => r === (a > 0 ? a : 5)); return where(a).at?.zip ?? 5; }",
        "function f(a: int): int { requires(a > 0); ensures(r => r === a); const w = where(a); if (w.at) return w.at.zip; return 0; }",
        "function f(a: int): int { ensures(r => r === a); return where(a).n!; }",
        "function f(a: int): int { requires(a > 0); ensures(r => r === a); const { at } = where(a); return at!.zip; }",
        "function f(a?: int, b?: int): int | undefined { ensures(r => (r === undefined) === (a === undefined && b === undefined)); return a ?? b; }",
        "function f(on: boolean, b?: int): int | undefined { ensures(r => on ? r === b : r === undefined); return on ? b : undefined; }",
        "function f(on: boolean, b?: int): int | undefined { ensures(r => on ? r === b : r === undefined); const x = on ? b : undefined; return x; }",
        "function f(on: boolean): int { ensures(r => r === (on ? 3 : 7)); return opt(on ? 3 : undefined); }",
        "function f(p: P): int | undefined { ensures(r => r === p.off); return p.off; }",
        "function f(p: P): int | undefined { ensures(r => r === p.price); return p.price; }",
        "function f(p: P): \"gold\" | \"none\" | undefined { ensures(r => r === p.tier); if (p.tier === undefined) return undefined; return p.tier; }",
        "function f(xs: int[]): int | undefined { ensures(r => r === undefined ? xs.length === 0 : xs.every(x => x <= r)); if (xs.length === 0) return; let m = xs[0]; for (const x of xs) { if (x > m) m = x; } return m; }",
        "function f(ps: P[]): boolean { ensures(r => true); return ps.every(p => (even(p.price) ?? 0) === 0 || even(p.price) !== null); }",
    ] {
        let r = reports(&format!("{GIVE}{code}"));
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn wrong_returns_are_refuted() {
    for (code, fail) in [
        ("function f(n: int): int { ensures(r => true); return even(n)!; }", Fail::Missing),
        ("function f(ps: P[], a: int): int { ensures(r => true); return find(ps, a)!.price; }", Fail::Missing),
        ("function f(a: int): int { ensures(r => true); return where(a).at!.zip; }", Fail::Missing),
        ("function f(a: int): int { ensures(r => true); const { at } = where(a); return at!.zip; }", Fail::Missing),
        ("function f(n: int): int { ensures(r => r !== 0); return even(n) ?? 0; }", Fail::Ensures(0)),
        ("function f(n: int): int | undefined { ensures(r => r !== undefined); return n > 5 ? n : undefined; }", Fail::Ensures(0)),
        ("function f(n: int): int | undefined { ensures(r => r === undefined); return n > 5 ? n : undefined; }", Fail::Ensures(0)),
        ("function f(n: int): int | undefined { ensures(r => r! > 0); return n; }", Fail::Missing),
        ("function f(p: P): int | undefined { ensures(r => r === p.off); return p.off ?? 1; }", Fail::Ensures(0)),
        ("function f(n: int): { a?: int } { ensures(r => r.a !== undefined); if (n > 5) return { a: n }; return {}; }", Fail::Ensures(0)),
        ("function f(n: int): int | undefined { ensures(r => true); if (n > 5) return 1; }", Fail::MissingReturn),
        ("function f(on: boolean, a: int): int | undefined { ensures(r => true); return on ? id(a) : undefined; }", Fail::CallRequires(0, 0)),
        ("function f(on: boolean, a: int): int | undefined { ensures(r => true); const x = on ? a + 1 : undefined; return x; }", Fail::Overflow),
    ] {
        let r = reports(&format!("{GIVE}{code}")).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == fail && matches!(p.verdict, Verdict::Refuted(_) | Verdict::Suspect { .. })), "{code}\n{r:?}");
    }
    // Two functions with the same arguments are not the same.
    let two = "function few(xs: int[], a: int): int { ensures(r => r === a); return a; } function many(xs: int[], a: int): int { requires(a < 99); ensures(r => r === a + 1); return a + 1; }
function low(a: int): int { ensures(r => r === a); return a; } function high(a: int): int { requires(a < 99); ensures(r => r === a + 1); return a + 1; }";
    for (code, ok) in [
        ("function f(xs: int[]): int { ensures(r => r === 5); return many(xs, 5) === few(xs, 5) ? 1 : few(xs, 5); }", true),
        ("function f(xs: int[]): int { ensures(r => r === 1); return many(xs, 5) === few(xs, 5) ? 1 : few(xs, 5); }", false),
        ("function f(a: int): int { requires(a < 9); ensures(r => r === a); return high(a) === low(a) ? 99 : low(a); }", true),
        ("function f(a: int): int { requires(a < 9); ensures(r => r === 99); return high(a) === low(a) ? 99 : low(a); }", false),
        ("function f(xs: int[], ys: int[]): boolean { ensures(r => r); return first(xs) === first(ys); } function first(xs: int[]): int { ensures(r => r >= 0); return xs.length; }", false),
    ] {
        let r = reports(&format!("{two}{code}"));
        let at = if code.contains("first") { r.len() - 2 } else { r.len() - 1 };
        assert_eq!(r[at].ok(), ok, "{code}\n{:?}", r[at]);
    }
    // A wrong promise about a missing result does not help a caller to a proof that stands alone.
    let r = reports("function lie(a: int): int | undefined { ensures(r => r !== undefined); return undefined; } function f(a: int): int { ensures(r => true); return lie(a)!; }");
    assert!(!r[r.len() - 2].ok());
}

#[test]
fn other_returns_are_refused() {
    for (code, part) in [
        ("function f(p: P): P | undefined { ensures(r => true); return p; }", "`Date` is not declared"),
        ("function f(xs: int[]): int[] | undefined { ensures(r => true); return xs; }", "a list"),
        ("function f(a: int): int { ensures(r => true); return; }", "needs a value"),
        ("function f(a: int): int | null { ensures(r => true); return; }", "needs a value"),
        ("function f(a: int): int | null { ensures(r => true); return undefined; }", "but not `undefined`"),
        ("function f(a: int): int { ensures(r => true); return undefined; }", "`undefined` can only"),
        ("function f(a: int): int { ensures(r => true); return find; }", ""),
        ("function f(ps: P[]): int { ensures(r => true); return find(ps, 1); }", "put it into a `const`"),
        ("function f(ps: P[]): int { ensures(r => find(ps, 1) === undefined); return 1; }", "inside contracts"),
        ("function f(on: boolean, a?: int, b: int | null = null): int { ensures(r => true); return 1; }", "default value"),
        ("function f(on: boolean, a: int | undefined, b: int | null): boolean { ensures(r => true); const x = on ? a : b; return true; }", "also `undefined`"),
        ("function f(u: { off?: int }, w: { price: int }): { price: int; off?: int } { ensures(r => true); return w; }", "does not mention"),
    ] {
        let msg = refused(&format!("{GIVE}{code}"));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
    // Copies of copies have to end somewhere.
    let mut e = "a".to_string();
    for _ in 0..40 {
        e = format!("(even({e}) ?? 0)");
    }
    assert!(refused(&format!("{GIVE}function f(a: int): int {{ ensures(r => true); return {e}; }}")).contains("const"));
}

/// Whether something is there can be asked without using it, but it is computed.
#[test]
fn nothing_that_is_computed_is_dropped() {
    let give = "function give(n: int): { inner: { zip: int }; k: int } { requires(n > 0); ensures(r => true); return { inner: { zip: n }, k: 1 }; }
function odd(o: { x: int; d: { q?: Date } }): int { ensures(r => r === o.x); return o.x; }
function may(n: int): { zip: int } | undefined { requires(n > 0); ensures(r => true); return { zip: n }; }\n";
    for (code, fail) in [
        ("function f(on: boolean, a: int): boolean { ensures(r => true); return (on ? id(a) : undefined) !== undefined; }", Fail::CallRequires(0, 0)),
        ("function f(on: boolean, a: int, b?: int): boolean { ensures(r => true); if (b !== undefined) return true; return b === (on ? id(a) : undefined); }", Fail::CallRequires(0, 0)),
        ("function f(on: boolean, a: int, b?: int): boolean { ensures(r => true); if (b !== undefined) return true; return (on ? id(a) : undefined) === b; }", Fail::CallRequires(0, 0)),
        ("function f(on: boolean, a: int, b?: int): boolean { ensures(r => true); return (b ?? (on ? id(a) : undefined)) === undefined; }", Fail::CallRequires(0, 0)),
        ("function f(on: boolean, a: int, n: int | null): boolean { ensures(r => true); if (n !== null) return true; return n === (on ? id(a) : undefined); }", Fail::CallRequires(0, 0)),
        ("function f(on: boolean, a: int): boolean { ensures(r => true); return (on ? a + 1 : undefined) == null; }", Fail::Overflow),
        ("function f(on: boolean, xs: int[]): boolean { ensures(r => true); return (on ? xs[3] : undefined) === undefined; }", Fail::Place),
        ("function f(on: boolean, p: P): boolean { ensures(r => true); return (on ? p.off! : undefined) === undefined; }", Fail::Missing),
        ("function f(a: int): boolean { ensures(r => true); return may(a) === undefined; }", Fail::CallRequires(8, 0)),
        ("function f(a: int): boolean { ensures(r => true); return !may(a); }", Fail::CallRequires(8, 0)),
    ] {
        let r = reports(&format!("{give}{code}")).pop().unwrap();
        let same = |x: Fail| x == fail || matches!((x, fail), (Fail::CallRequires(..), Fail::CallRequires(8, _)));
        assert!(r.problems.iter().any(|p| same(p.fail) && matches!(p.verdict, Verdict::Refuted(_))), "{code}\n{r:?}");
    }
    for (code, part) in [
        ("function f(a: int): int { ensures(r => r === 1); return (a > 0 ? f(a) : undefined) === undefined ? 1 : 1; }", "recursion"),
        ("function f(a: int): int { ensures(r => true); return odd({ x: 1, d: give(a).inner }); }", ""),
        ("function f(a: int): int { ensures(r => true); return odd({ x: 1, d: may(a)! }); }", ""),
    ] {
        let msg = refused(&format!("{give}{code}"));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
    // The same is fine if it works.
    let r = reports("function f(on: boolean, a: int): boolean { requires(a > 0); ensures(r => r === on); return (on ? id(a) : undefined) !== undefined; }");
    assert!(r.iter().all(Report::ok), "{r:?}");
}

/// TypeScript lets more values through than the types seem to say.
#[test]
fn types_are_not_taken_at_their_word() {
    for (code, part) in [
        // A text has a `length`, and an empty one counts as `false`.
        ("function f(u: { length: int } | undefined): int { ensures(r => r === (u === undefined ? 0 : 1)); if (u) return 1; return 0; }", "empty text"),
        ("function f(u: {} | null): boolean { ensures(r => r === (u === null)); return !u; }", "empty text"),
        ("function f(u: { off?: int } | null): boolean { ensures(r => r === (u === null)); return !u; }", "empty text"),
        ("function f(us: { length: int }[]): int { ensures(r => r === 1 || us.length === 0); if (us.find(u => true)) return 1; return 0; }", "empty text"),
        ("function g(u: { length: int }): { length: int } | null { ensures(r => r !== null); return { length: u.length }; } function f(): int { ensures(r => r === 1); return g({ length: 1 }) ? 1 : 0; }", "empty text"),
        // Every object has these.
        ("function f(): boolean { ensures(r => r); const o: { a: int; __lookupGetter__?: boolean } = { a: 1 }; return o.__lookupGetter__ === undefined; }", "every object has one"),
        ("function f(o: { a: int; constructor?: int }): boolean { ensures(r => r); return o.constructor === undefined; }", "every object has one"),
        ("(Object.prototype as any).d = 5; function f(): int { ensures(r => r === 0); const o: { a: int; d?: int } = { a: 1 }; return o.d ?? 0; }", "may replace a part"),
        ("Object.assign(Object.getPrototypeOf({}), { d: 5 }); function f(): int { ensures(r => r === 0); const o: { a: int; d?: int } = { a: 1 }; return o.d ?? 0; }", "may replace a part"),
        // `...` leaves out the `length` of a list.
        ("function f(u: { length: int }): { length: int; b: int } { ensures(r => r.length === u.length); return { ...u, b: 1 }; }", "`length`"),
    ] {
        let msg = refused(code);
        assert!(msg.contains(part), "{code}\n{msg}");
    }
    for code in [
        "function f(u: { length: int } | undefined): int { ensures(r => r === (u === undefined ? 0 : 1)); if (u !== undefined) return 1; return 0; }",
        "function f(u: { length: int; b: int }): { length: int; b: int } { ensures(r => r.length === 2 && r.b === u.b); return { ...u, length: 2 }; }",
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

/// The code stops before it gets to the item that would fail.
#[test]
fn an_early_end_is_no_contradiction() {
    for code in [
        "function f(xs: int[]): boolean { requires(xs.length === 2 && xs[0] === 1); ensures(r => r); return xs.some(x => x * x === 1); }",
        "function f(xs: int[]): boolean { requires(xs.length === 2 && xs[0] === 1); ensures(r => !r); return xs.every(x => idiv(5, x) === 1); }",
        "function f(xs: int[]): int { requires(xs.length === 2 && xs[0] === 1); ensures(r => r === 0); return xs.findIndex(x => idiv(5, x) === 5); }",
        "function f(ps: P[]): boolean { requires(ps.length === 2 && ps[0].off === 1); ensures(r => r); return ps.some(p => p.off! === 1); }",
        "function f(xs: int[]): int { requires(xs.length === 2 && xs[0] === 1); ensures(r => r === 1); return xs.find(x => x * x === 1) ?? 1; }",
    ] {
        assert!(!reports(code).pop().unwrap().ok(), "{code}");
    }
}

/// `...` only copies what the object itself has.
#[test]
fn getters_of_classes_are_not_copied() {
    let f = "function f(u: { a: int; c: int }): { a: int; b: int; c: int } { ensures(r => r.a === u.a); return { ...u, b: 1 }; }";
    for (class, ok) in [
        ("class A { get a(): number { return 1; } }", false),
        ("const A = class { accessor a = 1; };", false),
        ("class A { static get a(): number { return 1; } }", true),
        ("class A { a = 1; get other(): number { return 1; } }", true),
    ] {
        let code = format!("{class} {f}");
        if ok {
            assert!(reports(&code).iter().all(Report::ok), "{code}");
        } else {
            let msg = refused(&code);
            assert!(msg.contains("computes it with `get`"), "{msg}");
        }
    }
    let written = "class A { get b(): number { return 1; } } function f(u: { a: int; b: int }): { a: int; b: int } { ensures(r => r.a === u.a); return { ...u, b: 1 }; }";
    assert!(reports(written).iter().all(Report::ok));
}
