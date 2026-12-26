//! `find`, `findIndex`, `indexOf` and `includes` of lists that are parameters.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, assert, isInt, idiv } from \"./proofonce.ts\";
interface A { zip: int }
interface P { id: int; price: int; off?: int; tier: \"gold\" | \"none\"; addr?: A; at: Date }
function id(n: int): int { requires(n > 0); ensures(r => r === n); return n; }
function big(n: int): boolean { ensures(r => r === (n > 9)); return n > 9; }
function price(p?: P): int { ensures(r => r === (p?.price ?? 0)); return p ? p.price : 0; }\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{code}\n{d:?}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

#[test]
fn what_is_found_is_the_first_match() {
    for code in [
        "function f(ps: P[], a: int): int { ensures(r => r === (ps.find(p => p.id === a)?.price ?? 0)); const p = ps.find(p => p.id === a); if (!p) return 0; return p.price; }",
        "function f(ps: P[], a: int): int { ensures(r => r === 0 || ps.some(p => p.id === a && p.price === r)); return ps.find(p => p.id === a)?.price ?? 0; }",
        "function f(ps: P[], a: int): boolean { ensures(r => r === !ps.some(p => p.id === a)); return ps.find(p => p.id === a) === undefined; }",
        "function f(ps: P[]): int { requires(ps.some(p => p.id === 1) && ps.every(p => p.price > 5)); ensures(r => r > 5); return ps.find(p => p.id === 1)!.price; }",
        "function f(ps: P[]): int { ensures(r => r >= 0); const p = ps.find(p => p.off !== undefined && p.off > 0); if (p === undefined) return 0; return p.off!; }",
        "function f(ps: P[]): int { ensures(r => r === (ps.find(p => p.tier === \"gold\")?.addr?.zip ?? 3)); const p = ps.find(({ tier }) => tier === \"gold\"); if (p && p.addr) { const { zip } = p.addr; return zip; } return 3; }",
        "function f(ps: P[], a: int): int { ensures(r => r === (ps.find(p => p.id === a)?.price ?? 0)); return price(ps.find(p => p.id === a)); }",
        "function f(ps: P[]): int { requires(ps.length > 0); ensures(r => r === ps[0].price); const { price } = ps.find(p => true)!; return price; }",
        "function f(xs: int[]): int { ensures(r => r === 0 || r > 9); return xs.find(big) ?? 0; }",
        "function f(xs: int[]): int { ensures(r => r === (xs.find(x => x > 9) ?? xs.find(x => x < 0) ?? 1)); const x = xs.find(x => x > 9); return x ?? xs.find(x => x < 0) ?? 1; }",
        "function f(xs: int[], a: int): int { ensures(r => r === xs.findIndex(x => x === a)); for (let i = 0; i < xs.length; i++) { if (xs[i] === a) return i; } return -1; }",
        "function f(xs: int[], a: int): int { ensures(r => r === -1 ? !xs.includes(a) : r >= 0 && r < xs.length && xs[r] === a && xs.slice(0, r).every(x => x !== a)); return xs.indexOf(a); }",
        "function f(xs: int[], a: int): boolean { ensures(r => r === xs.some(x => x === a)); return xs.includes(a); }",
        "function f(xs: int[], a: int): boolean { ensures(r => r === (xs.indexOf(a) >= 0)); return xs.includes(a); }",
        "function f(xs: int[], a: int): boolean { requires(xs.length > 0 && a < 9); ensures(r => !r || a + 1 === xs[0]); return xs.slice(0, 1).includes(a + 1); }",
        "function f(ts: (\"a\" | \"b\")[]): boolean { requires(ts.every(t => t === \"a\")); ensures(r => !r); return ts.includes(\"b\"); }",
        "function f(ps: P[]): int { ensures(r => r === 1 || ps.every(p => p.price < 5)); const i = ps.findIndex(p => p.price >= 5); if (i < 0) return 0; return ps[i].price >= 5 ? 1 : 0; }",
        "function f(ps: P[]): boolean { ensures(r => true); return ps.find(p => id(p.price > 0 ? p.price : 1) === 5) !== undefined; }",
        "function tier(t: \"gold\" | \"none\"): int { ensures(r => r === (t === \"gold\" ? 2 : 1)); return t === \"gold\" ? 2 : 1; } function f(ps: P[], a: int): int { ensures(r => r <= 2); const p = ps.find(p => p.id === a); return p ? tier(p.tier) : 0; }",
        // The place is asked for once, also if what is compared with changes later.
        "function f(xs: int[]): boolean { ensures(r => r); let a = 1; const x = xs.find(x => x === a); a = 2; return x === undefined || x === 1; }",
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
}

#[test]
fn wrong_claims_are_refuted() {
    for (code, fail) in [
        ("function f(ps: P[], a: int): int { ensures(r => true); return ps.find(p => p.id === a)!.price; }", Fail::Missing),
        ("function f(ps: P[], a: int): int { ensures(r => true); const p = ps.find(p => p.id === a); return p!.price; }", Fail::Missing),
        ("function f(xs: int[]): int { ensures(r => true); return xs.find(x => x > 1)!; }", Fail::Missing),
        ("function f(xs: int[]): int { ensures(r => true); return xs[xs.indexOf(3)]; }", Fail::Place),
        ("function f(xs: int[]): int { ensures(r => true); return xs[xs.findIndex(x => x > 3)]; }", Fail::Place),
        ("function f(ps: P[]): int { ensures(r => true); return ps.find(p => p.off! > 1)?.price ?? 1; }", Fail::Missing),
        // What is looked for is computed, also for an empty list.
        ("function f(xs: int[], a: int): boolean { requires(xs.length === 0); ensures(r => true); return xs.includes(id(a)); }", Fail::CallRequires(0, 0)),
        ("function f(xs: int[], a: int): int { requires(xs.length === 0); ensures(r => true); return xs.indexOf(a + 1); }", Fail::Overflow),
        ("function f(xs: int[], n: int): boolean { ensures(r => true); return xs.slice(0, n).includes(1); }", Fail::Place),
        // The first one, and not any.
        ("function f(xs: int[]): int { requires(xs.length > 1 && xs[0] > 3 && xs[1] > 3); ensures(r => r === 1); return xs.findIndex(x => x > 3); }", Fail::Ensures(0)),
        ("function f(xs: int[], a: int): int { ensures(r => r === xs.indexOf(a)); let at = -1; for (let i = 0; i < xs.length; i++) { if (xs[i] === a) at = i; } return at; }", Fail::Ensures(0)),
        ("function f(xs: int[], a: int): boolean { ensures(r => !r); return xs.includes(a); }", Fail::Ensures(0)),
        ("function f(xs: int[], a: int): boolean { ensures(r => r || xs.length > 0); return xs.includes(a); }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => r !== 7); return xs.find(x => x > 6) ?? 0; }", Fail::Ensures(0)),
        ("function f(xs: int[]): int { ensures(r => r !== 0); return xs.find(x => x > 6) ?? 0; }", Fail::Ensures(0)),
        ("function f(ps: P[]): boolean { ensures(r => r); return ps.find(p => p.id === 1) === ps.find(p => p.id === 1) || true; }", Fail::Ensures(9)),
        ("function f(xs: int[]): boolean { ensures(r => r); return xs.find(x => x > 1) === xs.find(x => x > 2); }", Fail::Ensures(0)),
        ("function f(ps: P[]): boolean { ensures(r => !r); return ps.find(p => p.off === 1)?.addr === undefined; }", Fail::Ensures(0)),
    ] {
        // Objects are not compared.
        if fail == Fail::Ensures(9) {
            assert!(front::parse(&format!("{HEAD}{code}")).unwrap_err()[0].msg.contains("objects can only be compared"));
            continue;
        }
        let r = reports(code).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == fail && matches!(p.verdict, Verdict::Refuted(_) | Verdict::Suspect { .. })), "{code}\n{r:?}");
    }
}

#[test]
fn other_forms_are_refused() {
    for (code, part) in [
        ("function f(ps: P[], p: P): boolean { ensures(r => true); return ps.includes(p); }", "compares objects themselves"),
        ("function f(ps: P[], p: P): int { ensures(r => true); return ps.indexOf(p); }", "compares objects themselves"),
        ("function f(xs: int[]): int { ensures(r => true); return xs.indexOf(1, 2); }", "one value"),
        ("function f(xs: int[]): int { ensures(r => true); return xs.findIndex((x, i, all) => i > 2); }", ""),
        ("function f(xs: int[]): int { ensures(r => true); return xs.findLast(x => x > 2) ?? 1; }", "a list can only be used"),
        ("function f(xs: int[]): int { ensures(r => true); return xs.lastIndexOf(2); }", "a list can only be used"),
        ("function f(xs: int[], ys: int[]): boolean { ensures(r => true); return xs.every(x => ys.includes(x)); }", "for each item"),
        ("function f(xs: int[], ys: int[]): boolean { ensures(r => true); return xs.includes(ys.indexOf(1)); }", "for each item"),
        ("function f(xs: int[], ys: int[]): boolean { ensures(r => true); return xs.some(x => ys.find(y => y === x) === 1); }", "for each item"),
        ("function f(xs: int[]): int { ensures(r => true); if (xs.find(x => x > 1)) return 1; return 0; }", "but also `0`"),
        ("function f(xs: int[]): boolean { ensures(r => true); return xs.includes(\"a\"); }", "expected"),
        ("function f(ts: (\"a\" | \"b\")[], n: int): boolean { ensures(r => true); return ts.includes(n); }", "expected"),
        ("function f(ps: P[]): int { ensures(r => true); return ps.find(p => p.id === 1); }", "use its fields"),
        ("function f(ps: P[]): int { ensures(r => true); return ps.find(p => p.id === 1)?.at ?? 1; }", "`Date` is not declared"),
        ("function f(xs: int[]): int { ensures(r => true); return xs?.find(x => x > 1) ?? 1; }", ""),
        ("function f(xs: int[]): int { ensures(r => true); return xs.find<int>(x => x > 1) ?? 1; }", ""),
        ("function f(xs: int[]): int { ensures(r => true); return xs.find(async x => x > 1) ?? 1; }", ""),
    ] {
        let msg = match front::parse(&format!("{HEAD}{code}")) {
            Ok(_) => panic!("must be refused: {code}"),
            Err(d) => d[0].msg.clone(),
        };
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}
