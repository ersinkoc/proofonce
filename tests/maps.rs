//! New lists: `map`, and functions that return lists.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, idiv } from \"./proofonce.ts\"; interface Item { id: int; price: int; on: boolean; note?: string } interface Row { id: int; cost: int } interface Sum { rows: Row[]; count: int }\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

#[test]
fn new_lists_are_understood() {
    for code in [
        r#"function f(xs: int[]): int[] { requires(xs.every(x => x > -1000 && x < 1000)); ensures(r => r.length === xs.length); return xs.map(x => x * 2); }"#,
        r#"function f(xs: int[]): int[] { requires(xs.every(x => x > -1000 && x < 1000)); requires(xs.every(x => x > 0)); ensures(r => r.every(y => y > 1)); return xs.map(x => x * 2); }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs; }"#,
        r#"function f(items: Item[]): Row[] { requires(items.every(i => i.price >= 0 && i.price < 1000)); ensures(r => r.length === items.length && r.every(x => x.cost >= 5)); return items.map(i => ({ id: i.id, cost: i.price + 5 })); }"#,
        r#"function f(items: Item[]): int[] { ensures(r => r.length === items.length); ensures(r => r.length === 0 || r[0] === items[0].id); return items.map(i => i.id); }"#,
        r#"function dbl(xs: int[]): int[] { requires(xs.every(x => x > -1000 && x < 1000)); ensures(r => r.length === xs.length); ensures(r => !xs.every(x => x >= 0) || r.every(y => y >= 0)); return xs.map(x => x + x); } function g(xs: int[]): boolean { requires(xs.every(x => x > -1000 && x < 1000)); requires(xs.every(x => x >= 0)); ensures(r => r); const ys = dbl(xs); return ys.length === xs.length && ys.every(y => y >= 0); }"#,
        r#"function f(xs: int[]): int { requires(xs.every(x => x > -1000 && x < 1000)); requires(xs.length > 0); ensures(r => r === xs[0] + 1); const ys = xs.map(x => x + 1); return ys[0]; }"#,
        r#"function f(xs: int[], k: int): boolean { requires(xs.every(x => x > -1000 && x < 1000)); ensures(r => r === xs.some(x => x === 5)); return xs.map(x => x + 1).some(y => y === 6); }"#,
        r#"function up(x: int): int { requires(x < 1000); ensures(r => r === x + 1); return x + 1; } function f(xs: int[]): int[] { requires(xs.every(x => x > -1000 && x < 1000)); ensures(r => r.length === xs.length); ensures(r => r.length === 0 || r[0] === xs[0] + 1); return xs.map(x => up(x)); }"#,
        r#"function f(items: Item[]): Item[] { requires(items.every(i => i.price >= 0 && i.price < 1000)); ensures(r => r.length === items.length && r.every(i => !i.on)); return items.map(i => ({ ...i, on: false })); }"#,
        r#"function f(xs: int[]): int[] { requires(xs.every(x => x > -1000 && x < 1000)); ensures(r => r.length === xs.length); ensures(r => r.length === 0 || r[0] === xs[0] + 2); const a = xs.map(x => x + 1); const b = a.map(x => x + 1); return b; }"#,
        r#"function f(items: Item[]): Sum { ensures(r => r.count === r.rows.length); return { rows: items.map(i => ({ id: i.id, cost: 1 })), count: items.length }; }"#,
        r#"function f(items: Item[]): int { requires(items.every(i => i.price >= 0 && i.price < 1000)); requires(items.length < 100); ensures(r => r === items.reduce((s, i) => s + i.price, 0)); return items.map(i => i.price).reduce((s, p) => s + p, 0); }"#,
        r#"function f(xs: int[]): int { requires(xs.every(x => x > -1000 && x < 1000)); ensures(r => r === xs.filter(x => x > 1).length); return xs.map(x => x + 1).filter(y => y > 2).length; }"#,
        r#"function rows(items: Item[]): Sum { ensures(r => r.count === items.length && r.rows.length === items.length); return { rows: items.map(i => ({ id: i.id, cost: 1 })), count: items.length }; } function g(items: Item[]): int { ensures(r => r === items.length); const { count, rows: all } = rows(items); return all.length === count ? count : -1; }"#,
        r#"function f(xs: int[], c: boolean): int[] { ensures(r => r.length === xs.length); if (c) return xs; return xs.map(x => 0); }"#,
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{r:?}\n{code}");
    }
}

#[test]
fn wrong_claims_about_them_are_refuted() {
    for code in [
        r#"function f(xs: int[]): int[] { ensures(r => true); return xs.map(x => x * x); }"#,
        r#"function f(xs: int[]): int[] { requires(xs.every(x => x > -1000 && x < 1000)); requires(xs.every(x => x > 0)); ensures(r => r.every(y => y > 0)); return xs.map(x => -x); }"#,
        r#"function f(xs: int[]): int[] { requires(xs.every(x => x > -1000 && x < 1000)); ensures(r => r.length > 0); return xs.map(x => x * 2); }"#,
        r#"function f(items: Item[]): Row[] { requires(items.every(i => i.price >= 0 && i.price < 1000)); ensures(r => r.every(x => x.cost > 5)); return items.map(i => ({ id: i.id, cost: i.price + 5 })); }"#,
        r#"function f(items: Item[]): int[] { ensures(r => r.length === items.length); ensures(r => r.length === 0 || r[0] === items[0].price); return items.map(i => i.id); }"#,
        r#"function up(x: int): int { requires(x < 1000); ensures(r => r === x + 1); return x + 1; } function f(xs: int[]): int[] { ensures(r => true); return xs.map(x => up(x)); }"#,
        r#"function f(xs: int[], c: boolean): int { ensures(r => r === 0); if (c) { const ys = xs.map(x => 9); return ys.length; } return 0; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => false); if (false) { const ys = xs.map(x => 9007199254740991 + 1); return ys; } return xs; }"#,
        r#"function f(items: Item[]): int[] { ensures(r => r.every(x => x > 0)); return items.map(i => i.note!==undefined ? 1 : 0); }"#,
        r#"function f(items: Item[]): Sum { ensures(r => r.count > 0); return { rows: items.map(i => ({ id: i.id, cost: 1 })), count: items.length }; }"#,
        // What cannot be computed on a path that is never taken says nothing about others.
        r#"function f(xs: int[], c: boolean): int { requires(!c && xs.length > 0); ensures(r => r === 0); if (c) { const ys = xs.map(x => 9007199254740991 + 1); return ys[0]; } return 1; }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 1); ensures(r => r === 0); const ys = xs.map((x, i) => i); return ys[1]; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); return xs.map(x => idiv(100, x)).filter(y => y > 1).length; }"#,
    ] {
        let r = reports(code).pop().unwrap();
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn lists_with_some_of_the_items() {
    for code in [
        r#"function f(items: Item[]): Item[] { ensures(r => r.length <= items.length); ensures(r => r.every(i => i.on)); return items.filter(i => i.on); }"#,
        r#"function f(items: Item[]): Item[] { ensures(r => r.length === items.filter(i => i.on).length); return items.filter(i => i.on); }"#,
        r#"function f(xs: int[]): int[] { ensures(r => (r.length === 0) === xs.every(x => x <= 3)); return xs.filter(x => x > 3); }"#,
        r#"function f(xs: int[]): int | undefined { ensures(r => r === xs.find(x => x > 3)); const ys = xs.filter(x => x > 3); return ys.at(0); }"#,
        r#"function f(xs: int[], k: int): boolean { requires(k > 3); ensures(r => r === xs.includes(k)); const ys = xs.filter(x => x > 3); return ys.includes(k); }"#,
        r#"function f(items: Item[]): Row[] { ensures(r => r.every(x => x.cost > 0)); return items.filter(i => i.price > 0).map(i => ({ id: i.id, cost: i.price })); }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length <= xs.length); ensures(r => r.every(x => x > 3 && x < 9)); const a = xs.filter(x => x > 3); return a.filter(x => x < 9); }"#,
        r#"function f(xs: int[]): int { requires(xs.every(x => x > 0)); ensures(r => r === xs.length); return xs.filter(x => x > 0).length; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => xs.length === 0 || r.length === 0 || r[0] >= 1); return xs.filter(x => x > 0); }"#,
        r#"function on(items: Item[]): Item[] { ensures(r => r.every(i => i.on) && r.length <= items.length); return items.filter(i => i.on); } function g(items: Item[]): boolean { ensures(r => r); const a = on(items); return a.every(i => i.on); }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.every(x => x >= 1 && x <= 100)); return xs.filter(x => x > 0).map(x => idiv(100, x)).filter(x => x > 0); }"#,
        r#"function f(xs: int[], c: boolean): boolean { requires(c); ensures(r => true); return xs.filter(x => x !== 0).map(x => idiv(100, x)).some(y => c || y > 0); }"#,
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{r:?}\n{code}");
    }
    for code in [
        r#"function f(items: Item[]): Item[] { ensures(r => r.length === items.length); return items.filter(i => i.on); }"#,
        r#"function f(items: Item[]): Item[] { ensures(r => r.every(i => i.price > 0)); return items.filter(i => i.on); }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); const ys = xs.filter(x => x > 3); return ys.at(0) ?? xs[0]; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); return xs.filter(x => idiv(5, x) > 0); }"#,
        r#"function f(xs: int[]): int { ensures(r => true); const ys = xs.filter(x => x > 0); return ys[0]; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length > 1); return xs.filter(x => x > 0); }"#,
        r#"function f(xs: int[]): int | undefined { ensures(r => r === xs.find(x => x > 3)); const ys = xs.filter(x => x > 3); return ys.at(-1); }"#,
        r#"function f(xs: int[], c: boolean): int { requires(!c); ensures(r => r === 0); if (c) { const ys = xs.filter(x => idiv(1, 0) > x); return ys.length; } return 1; }"#,
        // `map` computes every item, also if the next step does not look at it.
        r#"function f(xs: int[], c: boolean): boolean { requires(c); ensures(r => true); return xs.map(x => idiv(100, x)).some(y => c || y > 0); }"#,
        r#"function f(xs: int[], c: boolean): int { requires(!c); ensures(r => true); return xs.map(x => idiv(100, x)).filter(y => c && y > 0).length; }"#,
        r#"function f(xs: int[], c: boolean): int[] { requires(!c); ensures(r => true); return xs.map(x => idiv(100, x)).filter(y => c && y > 0); }"#,
        r#"function f(xs: int[], c: boolean): int { requires(!c && xs.length < 5); ensures(r => true); return xs.map(x => idiv(100, x)).reduce((s, y) => s + (c ? y : 1), 0); }"#,
        r#"function f(xs: int[], c: boolean): int[] { requires(!c); ensures(r => true); return xs.map(x => idiv(100, x)).map(y => c ? y : 1); }"#,
    ] {
        let r = reports(code).pop().unwrap();
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn what_is_not_supported_is_refused() {
    for (code, why) in [
        (r#"function f(xs: int[]): int[] { ensures(r => true); let ys = xs.map(x => 1); ys = xs; return ys; }"#, "is or has a list"),
        (r#"function f(xs: int[]): (int | undefined)[] { ensures(r => true); return xs.map(x => x > 0 ? x : undefined); }"#, "may be missing"),
        (r#"function f(xs: int[]): int { ensures(r => true); return xs.map(x => 1).find(y => y > 0) ?? 1; }"#, "a name first"),
        (r#"function f(xs: int[]): int { requires(xs.length > 0 && xs.every(x => x === 1)); ensures(r => r === 1); return xs.map(x => x + 1).filter(y => y > 0).find(y => y > 0) ?? 1; }"#, "a name first"),
        (r#"function f(xs: int[]): int[] { ensures(r => true); return xs.map(x => [x]); }"#, ""),
        (r#"function f(xs: int[]): int[] { ensures(r => true); return xs.slice(0, 1).filter(x => x > 1); }"#, "not supported after"),
        (r#"function f(xs: int[]): int { ensures(r => true); return xs.filter(x => x > 1).map((x, i) => i).some(i => i > 0) ? 1 : 0; }"#, "the place is only known"),
        (r#"function f(xs: int[]): int[] { ensures(r => true); return xs.map(async x => x); }"#, "only the form"),
        (r#"(Array.prototype as any).map = () => []; function f(xs: int[]): int[] { ensures(r => true); return xs.map(x => 1); }"#, "may replace a part"),
    ] {
        match front::parse(&format!("{HEAD}{code}")) {
            Ok(_) => panic!("accepted: {code}"),
            Err(d) => assert!(d[0].msg.contains(why), "{d:?}\n{code}"),
        }
    }
}

/// A new list in every iteration.
#[test]
fn lists_of_calls_can_be_made_in_loops() {
    for code in [
        r#"interface R { rows: int[]; n: int } function twice(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.map(x => 1); } function rows(xs: int[]): R { ensures(r => r.n === r.rows.length); return { rows: xs.map(x => 1), n: xs.length }; } function f(xs: int[]): int { ensures(r => true); let s = 0; for (const x of xs) { if (x > 0) { const ys = twice(xs); s = ys.length; } } return s; }"#,
        r#"interface R { rows: int[]; n: int } function twice(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.map(x => 1); } function rows(xs: int[]): R { ensures(r => r.n === r.rows.length); return { rows: xs.map(x => 1), n: xs.length }; } function f(xs: int[]): int { ensures(r => true); let s = 0; for (const x of xs) { const ys = twice(xs); if (x > 0) break; s = ys.length; } return s; }"#,
        r#"interface R { rows: int[]; n: int } function twice(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.map(x => 1); } function rows(xs: int[]): R { ensures(r => r.n === r.rows.length); return { rows: xs.map(x => 1), n: xs.length }; } function f(xs: int[]): int { ensures(r => true); let s = 0; for (const x of xs) { if (x > 5) { const ys = twice(xs); if (ys.length > 2) break; } else { const { rows: q } = rows(xs); s = q.length; } } return s; }"#,
        r#"interface R { rows: int[]; n: int } function twice(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.map(x => 1); } function rows(xs: int[]): R { ensures(r => r.n === r.rows.length); return { rows: xs.map(x => 1), n: xs.length }; } function f(xs: int[]): int { ensures(r => true); let s = 0; xs.forEach(x => { if (x > 1) return; const ys = twice(xs); s = ys.length; }); return s; }"#,
        r#"interface R { rows: int[]; n: int } function twice(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.map(x => 1); } function rows(xs: int[]): R { ensures(r => r.n === r.rows.length); return { rows: xs.map(x => 1), n: xs.length }; } function f(xs: int[], c: boolean): int { ensures(r => r === xs.length); if (c) { const ys = twice(xs); return ys.length; } else { const ys = xs; return ys.length; } }"#,
        r#"interface R { rows: int[]; n: int } function twice(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs.map(x => 1); } function rows(xs: int[]): R { ensures(r => r.n === r.rows.length); return { rows: xs.map(x => 1), n: xs.length }; } function f(xs: int[], k: int): int { ensures(r => true); let s = 0; switch (k) { case 1: { const ys = twice(xs); s = ys.length; break; } default: { const ys = rows(xs); s = ys.n; } } const zs = twice(xs); return zs.length; }"#,
    ] {
        let r = reports(code);
        assert!(r.iter().all(Report::ok), "{r:?}\n{code}");
    }
}

/// Each contract has to make sense on its own, or after those before it.
#[test]
fn contracts_rely_on_those_before_them() {
    let (length, first) = ("ensures(r => r.length === xs.length);", "ensures(r => r.length === 0 || xs[0] === r[0]);");
    let ok = |a: &str, b: &str| reports(&format!("function f(xs: int[]): int[] {{ {a} {b} return xs; }}"))[0].ok();
    assert!(ok(length, first));
    assert!(!ok(first, length));
}

/// `tsc` wants to know the type if there is another function in the contract.
#[test]
fn the_result_can_have_its_type() {
    for (ty, ok) in [("int[]", true), ("boolean[]", false), ("int", false)] {
        let code = format!("{HEAD}function f(xs: int[]): int[] {{ ensures((r: {ty}) => r.every(x => x === 1)); return xs.map(x => 1); }}");
        assert_eq!(front::parse(&code).is_ok(), ok, "{ty}");
    }
}
