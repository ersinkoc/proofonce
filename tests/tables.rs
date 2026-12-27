//! Constant objects and lists, and everything that could change them.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::types::Files;
use proofonce::verify::{Report, verify};
use std::path::{Path, PathBuf};

const HEAD: &str = "import { type int, requires, ensures, invariant, isInt } from \"./proofonce.ts\";\ntype Tier = \"gold\" | \"silver\" | \"none\";\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{code}\n{d:?}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

fn fails(code: &str) -> Vec<Fail> {
    reports(code).pop().unwrap().problems.iter().map(|p| p.fail).collect()
}

fn refused(code: &str) -> String {
    match front::parse(&format!("{HEAD}{code}")) {
        Ok(_) => panic!("must be refused: {code}"),
        Err(d) => d[0].msg.clone(),
    }
}

const RATES: &str = "const RATES = { gold: 20, silver: 10, none: 0 }; ";
const RATE: &str = "function f(t: Tier): int { ensures(r => r === (t === \"gold\" ? 20 : t === \"silver\" ? 10 : 0)); return RATES[t]; } ";

#[test]
fn tables_give_their_values() {
    for code in [
        format!("{RATES}{RATE}"),
        format!("{RATES}function f(a: int): int {{ requires(a >= RATES.none && a < RATES[\"gold\"]); ensures(r => r <= RATES.gold); return a + 1; }}"),
        // Only what the key can be counts.
        "const T = { gold: 1, silver: \"x\", none: true }; function f(a: int): int { ensures(r => r === 1); const k = \"gold\"; return T[k]; }".into(),
        "const T = { gold: { rate: 20, name: \"g\" }, silver: { name: \"s\", rate: 10 }, none: { rate: 0, name: \"n\" } };
         function f(t: Tier): int { ensures(r => r >= 0 && r <= 20); ensures(r => t !== \"silver\" || r === T.silver.rate); return T[t].rate; }".into(),
        "const T = { gold: \"silver\", silver: \"none\", none: \"none\" } as const; function f(t: Tier): Tier { ensures(r => r !== \"gold\"); return T[t]; }".into(),
        "const BASE = 5; const T = { a: BASE * 2, b: { c: -1 } }; const N = T.a + T.b[\"c\"]; function f(a: int = T.a): int { ensures(r => r === 9); return N; }".into(),
        "const T = { 1: 10, 2: 20 }; function f(): int { ensures(r => r === 30); return T[1] + T[2]; }".into(),
        // Entries that nobody asks for can be anything.
        "const T = { gold: 1, silver: 1.5, none: Date.now(), f() { return 1; } }; function f(): int { ensures(r => r === 1); return T.gold; }".into(),
    ] {
        let r = reports(&code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
    assert_eq!(fails(&format!("{RATES}function f(t: Tier): int {{ ensures(r => r > 0); return RATES[t]; }}")), [Fail::Ensures(0)]);
    assert_eq!(fails(&format!("{RATES}function f(t: Tier): int {{ ensures(r => true); return 100 % RATES[t]; }}")), [Fail::DivByZero]);
}

#[test]
fn lists_can_be_searched() {
    let list = "const ORDER = [\"none\", \"silver\", \"gold\", \"silver\"]; ";
    for code in [
        format!("{list}function f(a: Tier, b: Tier): int {{ ensures(r => (r === 0) === (a === b)); ensures(r => a !== \"gold\" || r >= 0); return ORDER.indexOf(a) - ORDER.indexOf(b); }}"),
        format!("{list}function f(s: string): int {{ ensures(r => r >= -1 && r <= 2); ensures(r => ORDER.includes(s) === (r >= 0)); return ORDER.indexOf(s); }}"),
        format!("{list}function f(): int {{ ensures(r => r === 4 && ORDER[0] === \"none\" && ORDER[3] === ORDER[1]); return ORDER.length; }}"),
        "const PRIMES = [2, 3, 5]; function f(a: int): boolean { requires(a > 0 && a < 6); ensures(r => r === (a !== 1 && a !== 4)); return PRIMES.includes(a); }".into(),
        // In the function itself, with constants of the file.
        "const TOP = \"gold\"; function f(t: Tier): int { ensures(r => (r === 2) === (t === \"gold\")); const order: Tier[] = [\"none\", \"silver\", TOP]; return order.indexOf(t); }".into(),
        "function f(a: int): boolean { ensures(r => !r); const none: int[] = []; return none.includes(a); }".into(),
    ] {
        let r = reports(&code);
        assert!(r.iter().all(Report::ok), "{code}\n{r:?}");
    }
    let r = fails(&format!("{list}function f(s: string): int {{ ensures(r => r >= 0); return ORDER.indexOf(s); }}"));
    assert_eq!(r, [Fail::Ensures(0)]);
}

#[test]
fn fields_of_objects_can_be_chosen() {
    let r = reports("interface O { gold: int; silver: int; none: int; x: number }
        function f(o: O, t: Tier): int { ensures(r => r === o.gold || r === o.silver || r === o.none); ensures(r => t !== \"gold\" || r === o.gold); return o[t]; }
        function g(a: int, t: Tier): int { requires(a > 0 && a < 100); ensures(r => r >= a); const o = { gold: a * 2, silver: a + 1, none: a }; return o[t]; }");
    assert!(r.iter().all(Report::ok), "{r:?}");
    let msg = refused("interface O { gold: int; silver: number; none: int } function f(o: O, t: Tier): int { ensures(r => true); return o[t]; }");
    assert!(msg.contains("number"), "{msg}");
}

#[test]
fn tables_that_may_change_are_refused() {
    for change in [
        "RATES.gold = 5;", "RATES[\"gold\"] = 5;", "RATES.gold++;", "RATES.gold += 1;", "(RATES as any).gold = 5;",
        "(RATES.gold as any) = 5;", "((RATES).gold)++;", "[RATES.gold] = [5];", "({ a: RATES.gold } = { a: 5 });", "for (RATES.gold of [5]) {}",
        "for (RATES.gold in { a: 1 }) {}", "delete (RATES as any).gold;", "delete RATES?.gold;", "Object.assign(RATES, { gold: 5 });", "change(RATES);",
        "const r = RATES; r.gold = 5;", "const r = { ...RATES, x: RATES };", "const r = [RATES];", "export default RATES;", "export { RATES };", "export { RATES as R };",
        "const change = () => { RATES.gold = 5; };", "class A { r = RATES; }", "(RATES as any).constructor.x = 1;", "const p = (RATES as any).toString;",
        "const r = true ? RATES : null;", "const r = RATES!; r.gold = 5;", "Object.freeze(RATES); RATES.gold = 5;", "globalThis.x = RATES;",
        "tag`${RATES}`;", "const { gold } = RATES;", "function g(r = RATES) { r.gold = 5; }", "const r = (0, RATES);", "RATES.gold &&= 5;", "new Thing(RATES);",
        "Object.values = (() => 1) as any;", "const x = { RATES };", "(RATES as any).set(5);", "(RATES as any)[Symbol.iterator]();", "(RATES as any).f`x`;",
        "const g = function* () { yield RATES; };", "Reflect.set(RATES, \"gold\", 5);",
    ] {
        let msg = refused(&format!("{RATES}{change} {RATE}"));
        assert!(msg.contains("`RATES` cannot be used") || msg.contains("can only be used here if it is a `const`"), "{change}\n{msg}");
        let msg = refused(&format!("{RATE} {RATES}{change}"));
        assert!(msg.contains("RATES"), "{change}\n{msg}");
    }
    let list = "const ORDER = [\"none\", \"gold\"]; ";
    let find = "function f(s: string): int { ensures(r => true); return ORDER.indexOf(s); }";
    for change in [
        "ORDER.push(\"x\");", "ORDER.sort();", "ORDER.reverse();", "ORDER[0] = \"x\";", "ORDER.length = 0;", "const o = ORDER;", "ORDER.map((x, i, all) => all.pop());",
        "ORDER.splice(0, 1);", "ORDER.indexOf.call(ORDER, 1);", "const p = ORDER.push.bind(ORDER);", "Array.prototype.indexOf = () => 7;", "ORDER[\"push\"](\"x\");",
        "(ORDER.push as any)(\"x\");", "ORDER.push?.(\"x\");", "(ORDER as any).at(0);", "for (ORDER[0] of [\"x\"]) {}",
    ] {
        let msg = refused(&format!("{list}{change} {find}"));
        assert!(msg.contains("ORDER") || msg.contains("only methods of") || msg.contains("may replace"), "{change}\n{msg}");
    }
    // What is inside is given away.
    let nested = "const T = { gold: { rate: 1 }, silver: { rate: 2 }, none: { rate: 3 } }; ";
    let read = "function f(t: Tier): int { ensures(r => true); return T[t].rate; }";
    for change in ["const g = T.gold; g.rate = 5;", "const g = (t: Tier) => T[t];", "T.gold.rate = 5;", "Object.values(T).forEach(x => { x.rate = 5; });", "const { rate } = T.gold;", "T[\"gold\"].rate++;", "function g(t: Tier) { T[t].rate = 5; }"] {
        let msg = refused(&format!("{nested}{change} {read}"));
        assert!(msg.contains("`T` cannot be used"), "{change}\n{msg}");
    }
    let half = "const T = Object.freeze({ gold: { rate: 1 }, silver: { rate: 2 }, none: { rate: 3 } }); T.gold.rate = 5; ";
    assert!(refused(&format!("{half}{read}")).contains("`T` cannot be used"));
    let other = "const Object = { freeze: (x: any) => x }; const RATES = Object.freeze({ gold: 20, silver: 10, none: 0 }); RATES.gold = 5; ";
    assert!(refused(&format!("{other}{RATE}")).contains("RATES"));
}

#[test]
fn reading_a_table_elsewhere_is_fine() {
    for read in [
        "console.log(RATES.gold, RATES[\"silver\"].toFixed(2));", "const g = (t: Tier) => RATES[t] * 2;", "type T2 = keyof typeof RATES;", "const n = Object.keys(RATES).length;",
        "for (const x of Object.values(RATES)) console.log(x);", "Object.entries(RATES).map(([a, b]) => a + b);", "function g(RATES: any) { RATES.gold = 5; }",
        "function g() { const RATES: any = {}; RATES.gold = 5; }", "type RATES = { gold: int }; function g(x: RATES) { return x.gold; }",
    ] {
        let r = reports(&format!("{RATES}{read} {RATE}"));
        assert!(r.iter().all(Report::ok), "{read}\n{r:?}");
    }
    for (table, change) in [
        ("export const RATES = { gold: 20, silver: 10, none: 0 } as const; ", ""),
        ("export const RATES = { gold: 20, silver: 10, none: 0 } as const satisfies Record<Tier, number>; ", ""),
        ("export const RATES = Object.freeze({ gold: 20, silver: 10, none: 0 }); ", "change(RATES); const { gold } = RATES;"),
        ("const RATES = Object.freeze({ gold: 20, silver: 10, none: 0 }); export default RATES; ", ""),
        ("export const RATES: Record<Tier, number> = Object.freeze({ gold: 20, silver: 10, none: 0 }); ", ""),
    ] {
        let r = reports(&format!("{table}{change} {RATE}"));
        assert!(r.iter().all(Report::ok), "{table}{change}\n{r:?}");
    }
    assert!(refused(&format!("export {RATES}{RATE}")).contains("as const"));
    // The written type allows changes again.
    let typed = "export const RATES: Record<Tier, number> = { gold: 20, silver: 10, none: 0 } as const; ";
    assert!(refused(&format!("{typed}{RATE}")).contains("other files"));
}

#[test]
fn what_is_not_a_constant_is_refused() {
    for (code, part) in [
        (format!("const RATES = {{ gold: 20, silver: 10, none: 0.5 }}; {RATE}"), "whole number"),
        (format!("const RATES = {{ gold: 20, silver: \"x\", none: 0 }}; {RATE}"), "different types"),
        (format!("let RATES = {{ gold: 20, silver: 10, none: 0 }}; {RATE}"), "RATES"),
        (format!("const RATES = {{ ...other, gold: 20, silver: 10, none: 0 }}; {RATE}"), "RATES"),
        (format!("const RATES = {{ gold: 20, silver: 10, none: 0, ...other }}; {RATE}"), "RATES"),
        (format!("const RATES = {{ gold: 20, silver: 10, none: 0, [k]: 5 }}; {RATE}"), "RATES"),
        (format!("const RATES = {{ get gold() {{ return 1; }}, silver: 10, none: 0 }}; {RATE}"), "RATES"),
        (format!("const RATES = {{ gold: 20, silver: 10, none: 0, gold: 3 }}; {RATE}"), "RATES"),
        (format!("{RATES}function f(t: string): int {{ ensures(r => true); return RATES[t]; }}"), "any `string`"),
        (format!("{RATES}function f(t: Tier): int {{ ensures(r => true); return RATES.toString; }}"), "`RATES` cannot be used"),
        (format!("{RATES}function f(t: Tier): int {{ ensures(r => true); RATES.gold = 5; return 1; }}"), ""),
        (format!("{RATES}function f(t: Tier): int {{ ensures(r => true); const r = RATES; return 1; }}"), "cannot be used"),
        (format!("{RATES}function f(t: Tier): int {{ ensures(r => true); return RATES[t]; const RATES = 1; }}"), "before its declaration"),
        ("const L = [1, 2]; function f(i: int, a: int): int { requires(i === 0); return [a, 2][i]; }".into(), "outside the verified subset"),
        ("const L = [1, 2]; function f(i: int): int { requires(i === 0); return L[2]; }".into(), "no `2`"),
        ("const L = [1, 2]; function f(i: int): int { requires(i === 0); return L.indexOf(i, 1); }".into(), "one value"),
        ("const L = [1, , 2]; function f(i: int): int { requires(i === 0); return L.indexOf(i); }".into(), ""),
        ("const L = [1, 2.5]; function f(i: int): int { requires(i === 0); return L.indexOf(i); }".into(), "whole number"),
        ("const L = [1, 2]; function f(t: Tier): int { requires(true); return L.indexOf(t); }".into(), "expected"),
        ("function f(i: int): int { requires(i > 0); const l = [1, [i]]; return l.indexOf(i); }".into(), ""),
        ("function f(i: int): int { requires(i > 0); let l = [1, 2]; l.sort(); return l.indexOf(i); }".into(), ""),
        ("const N = 5; function f(N: int): int { requires(N > 0); const l = [1, [N]]; return l.indexOf(5); }".into(), "lists in lists"),
        ("function f(i: int): int { requires(i > 0); const l = [1, 2]; l.push(3); return l.indexOf(i); }".into(), ""),
        ("function f(i: int): int { requires(i > 0); const l = [1, 2]; const m = l; return m.indexOf(i); }".into(), "this gives a list"),
    ] {
        let msg = refused(&code);
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}

/// What is in a list of the function itself runs with it.
#[test]
fn lists_do_not_hide_what_runs() {
    for item in ["x++", "(x = 5)", "[x++]", "{ a: x++ }", "boom()", "...[x++]", "x", "idiv(1, 0)", "[[1, [x--]]]", "() => x++", "`${x++}`", "MISSING", "{ a: 1, get b() { return x++; } }"] {
        let code = format!("const boom = () => {{ throw 1; }}; function f(a: int): int {{ requires(a > 0 && a < 9); ensures(r => r === a); let x = a; const l: any = [1, {item}]; return x; }}");
        refused(&code);
    }
    let r = reports("function f(a: int): int { requires(a > 0); ensures(r => r === 2); const l: any = [[7], { b: 2 }]; return l[1].b; }");
    assert!(r[0].ok());
}

#[test]
fn other_objects_with_the_same_methods_are_noticed() {
    for change in [
        "const g = (Object: any) => Object.values(RATES);", "const Object = { values: spoil, keys: spoil, entries: spoil }; Object.keys(RATES);",
        "function g(Object: any) { Object.entries(RATES); }", "import Object from \"./x\"; Object.keys(RATES);",
    ] {
        let msg = refused(&format!("{RATES}{change} {RATE}"));
        assert!(msg.contains("could change"), "{change}\n{msg}");
    }
    let frozen = "const RATES = Object.freeze({ gold: 20, silver: 10, none: 0 }); ";
    let local = "function f(s: string): int { ensures(r => true); const l = [\"a\"]; return l.indexOf(s); }";
    for patch in [
        "Object.assign(Object, { freeze: (x: any) => x });", "Object.defineProperty(Array.prototype, \"indexOf\", { value: () => 7 });", "const o: any = Object; o.freeze = 1;",
        "(Object as any).freeze = (x: any) => x;", "Array.prototype.includes = () => true;", "Object[\"freeze\"] = 1;", "Reflect.set(Array.prototype, \"indexOf\", 1);", "[Object.freeze] = [1 as any];",
        "delete (Array.prototype as any).indexOf;", "class A { p = Array.prototype; }", "const { prototype } = Array;", "(Object) = 1;", "patch(Array);", "eval(\"LIST.push(9)\");", "(0, eval)(\"1\");", "const e = eval;",
        "(Object.getPrototypeOf([]) as any).indexOf = () => 7;", "Object.assign(Object.getPrototypeOf([]), { find: () => 1 });", "([] as any).constructor.prototype.every = () => true;", "([] as any).__proto__.indexOf = () => 7;",
        "Reflect.set(Reflect.getPrototypeOf([])!, \"some\", () => true);", "const { constructor: A } = [] as any; A.prototype.find = 1;", "let A: any; ({ constructor: A } = [] as any); A.prototype.find = 1;", "([] as any)[\"constructor\"].prototype.slice = 1;",
        "Function(\"Array.prototype.find = 1\")();", "(globalThis as any)[\"Arr\" + \"ay\"].prototype.find = 1;", "globalThis.Array.prototype.find = 1 as any;", "const g = globalThis;", "([] as any)[`constructor`].prototype.find = 1;",
        "declare const window: any; window.valueOf().Array.prototype.find = 1;", "declare const window: any; window.frames.Array.prototype.find = 1;", "declare const window: any; const A = window.valueOf().Array; A.prototype.find = 1;",
        "([] as any)[\"con\" + \"structor\"].prototype.find = 1;", "([] as any)[\"__pro\" + (\"to\" + \"__\")].find = 1;", "import { A } from \"./a.ts\"; A.prototype.find = 1;", "class B {} (B as any) = [].at; B.prototype;", "declare const window: any; window.valueOf().Object.freeze = 1;", "declare const window: any; window.top.Object = 1;", "declare const x: any; x[\"prototype\"].find = 1;", "declare const window: any; (function (global: any) { global.Array.prototype.includes = 1; })(window);", "declare const window: any; const self: any = window; self.Array.prototype.find = 1;", "declare const window: any; const { Array: A } = window; A.prototype.find = 1;", "declare const window: any; window.self.Array.prototype.find = 1;", "declare const global: any; global[\"eval\"](\"1\");", "([] as any)[`\\x63onstructor`].prototype.find = 1;", "([] as any)[\"\\x63onstructor\"].prototype.find = 1;", "([] as any).\\u0063onstructor.prototype.find = 1;", "{ const self = {}; } declare const self: any, k: string; self[k].prototype.find = 1;", "declare const global: any; global.Array.prototype.find = 1;", "declare const window: any; window[\"Object\"].freeze = 1;", "declare const self: any, k: string; self[k].prototype.find = 1;",
    ] {
        let lists = [
            "return xs.every(x => x > 1) ? 1 : 0;", "return xs.slice(0, 0).some(x => x > 1) ? 1 : 0;", "return xs.filter(x => x > 1).length;", "return xs.find(x => x > 1) ?? 1;",
            "return xs.indexOf(1);", "return xs.includes(1) ? 1 : 0;", "for (const x of xs) { if (x > 1) return 1; } return 0;", "return xs.reduce((s, x) => s + (x > 1 ? 1 : 0), 0);",
        ];
        let lists = lists.map(|l| format!("{patch} function f(xs: int[]): int {{ ensures(r => true); {l} }}"));
        for code in [format!("{frozen}{patch} {RATE}"), format!("{patch} {local}")].into_iter().chain(lists) {
            let msg = refused(&code);
            assert!(msg.contains("may replace a part"), "{code}\n{msg}");
        }
    }
    for fine in [
        "const c = (x: any) => x instanceof Array || x.constructor === Object || Array.isArray(x);", "const n = new Array(3), m = Array(3), o = Object(1);", "Object.assign({}, { a: 1 });", "const w = (x: any) => x.constructor.name + (x.constructor !== Array);", "class B { constructor() {} }", "globalThis.setTimeout;", "const self = { a: 1 }; self.a;", "class B {} (B.prototype as any).x = 1;", "function B2() {} B2.prototype.x = 1;", "const trim = String.prototype.trim;", "const u = \"a\" + \"b\";", "declare const window: any; const has = typeof window !== \"undefined\" && window.location;", "declare const window: any; window.addEventListener(\"load\", () => {}); window[\"name\"];", "const pass = (window: any) => pass(window);", "const g = (window: int[], i: int) => window[i];", "for (const self of [[1]]) { self[self.length - 1]; }", "const global: any = {}; global.Array = 1;", "function h(self: any, k: string) { return () => self[k]; }", "const t = `a ${1}`;",
        "const h = (x: object, k: string) => Object.prototype.hasOwnProperty.call(x, k);", "let x: Array<int> = [], y: typeof Array;", "interface L extends Array<int> { x: int }", "Array.from([1]).map(x => x);",
    ] {
        for code in [format!("{frozen}{fine} {RATE}"), format!("{fine} {local}")] {
            assert!(reports(&code).iter().all(Report::ok), "{code}");
        }
    }
}

fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("tables").join(name);
    for (path, text) in files.iter().chain(&[("proofonce.ts", front::RUNTIME)]) {
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(path), text).unwrap();
    }
    dir
}

#[test]
fn tables_of_other_files() {
    let dir = project("files", &[
        ("good.ts", "export const RATES = { gold: 20, silver: 10, none: 0 } as const;"),
        ("open.ts", "export const RATES = { gold: 20, silver: 10, none: 0 };"),
        ("writes.ts", "export const RATES = { gold: 20, silver: 10, none: 0 } as const; (RATES as any).gold = 5;"),
        ("again.ts", "export { RATES } from \"./good\"; export * from \"./good\";"),
    ]);
    let parse = |code: &str| {
        front::parse_at(&format!("{HEAD}{code} {RATE}"), &Files::around(&dir.join("main.ts"))).map_err(|d| d[0].msg.clone())
    };
    for from in ["good", "again"] {
        let p = parse(&format!("import {{ RATES }} from \"./{from}\";")).unwrap();
        assert!(verify(&p, 0, &mut Smt::new(None)).ok());
    }
    assert!(parse("import { RATES } from \"./open\";").unwrap_err().contains("as const"));
    assert!(parse("import { RATES } from \"./writes\";").unwrap_err().contains("could change"));
    assert!(parse("import { RATES } from \"./good\"; (RATES as any).gold = 5;").unwrap_err().contains("could change"));
}

/// Lists are the same in every file.
#[test]
fn another_file_can_replace_methods() {
    let list = "import { type int, requires, ensures } from \"./proofonce.ts\"; import { one } from \"./lib.ts\"; export function f(xs: int[]): boolean { requires(xs.length > 0); ensures(r => r === xs.some(x => x === one(1))); return xs.includes(1); }";
    let list = list.replace("x === one(1)", "x === 1").replace("return xs.includes(1);", "return one(1) === 1 && xs.includes(1);");
    let lib = "import { type int, requires, ensures } from \"./proofonce.ts\"; export function one(a: int): int { ensures(r => r === a); return a; }";
    for (name, patch, ok) in [("clean", "", true), ("patched", "Array.prototype.includes = () => false;", false)] {
        let dir = project(&format!("other-{name}"), &[("main.ts", &list), ("lib.ts", &format!("{lib} {patch}"))]);
        let p = front::parse_at(&list, &Files::around(&dir.join("main.ts")));
        assert_eq!(p.is_ok(), ok, "{name}: {:?}", p.err());
        if let Err(d) = p {
            assert!(d[0].msg.contains("lib.ts may replace"), "{d:?}");
        }
    }
    // It also counts if the other file has the list, or if only a constant is taken from there.
    let has = "import { type int, requires, ensures } from \"./proofonce.ts\"; export function has(xs: int[]): boolean { requires(xs.length > 0); ensures(r => r === xs.some(x => x === 1)); return xs.includes(1); }";
    let patch = "Array.prototype.includes = () => false;";
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\";";
    let call = format!("{head} import {{ has }} from \"./lib.ts\"; {patch} export function f(a: int): boolean {{ ensures(r => true); return a === 1; }} export function g(xs: int[]): boolean {{ requires(xs.length > 0); ensures(r => true); return has(xs); }}");
    let constant = format!("{head} import {{ K }} from \"./lib.ts\"; export function f(xs: int[]): boolean {{ requires(xs.length > 0); ensures(r => r === xs.some(x => x === 1)); return xs.includes(K); }}");
    for (n, main, lib, ok) in [
        (0, call.as_str(), has.to_string(), false),
        (1, constant.as_str(), format!("export const K = 1; {patch}"), false),
        (2, constant.as_str(), "export const K = 1;".into(), true),
        (3, constant.as_str(), format!("import {{ L }} from \"./deep.ts\"; export const K = L;"), false),
    ] {
        let dir = project(&format!("direction-{n}"), &[("main.ts", main), ("lib.ts", &lib), ("deep.ts", &format!("export const L = 1; {patch}"))]);
        let p = front::parse_at(main, &Files::around(&dir.join("main.ts")));
        assert_eq!(p.is_ok(), ok, "{n}: {:?}", p.err());
    }
    // The same goes for everything else that relies on it.
    for (n, body, ok) in [
        (0, "const l = [1, 2]; return l.includes(one(1));", false),
        (1, "const o: { a: int; d?: int } = { a: one(1) }; return o.d === undefined;", false),
        (2, "return LIST.indexOf(one(1)) >= 0;", false),
        (3, "return one(1) === 1;", true),
        (4, "return one(xs.length > 0 ? 1 : 1) === 1;", true),
    ] {
        let main = format!("import {{ type int, requires, ensures }} from \"./proofonce.ts\"; import {{ one }} from \"./lib.ts\"; const LIST = Object.freeze([1, 2]); export function f(xs: int[]): boolean {{ ensures(r => r); {body} }}");
        let dir = project(&format!("relies-{n}"), &[("main.ts", &main), ("lib.ts", &format!("{lib} (Object.prototype as any).d = 5;"))]);
        let p = front::parse_at(&main, &Files::around(&dir.join("main.ts")));
        assert_eq!(p.is_ok(), ok, "{body}: {:?}", p.err());
    }
}

/// The class is in the file of the type, or only next to it.
#[test]
fn getters_of_other_files_are_noticed() {
    let main = "import { type int, requires, ensures } from \"./proofonce.ts\"; import type { U } from \"./model.ts\"; export function f(u: U): { a: int; b: int } { ensures(r => r.a === u.a); return { ...u, b: 1 }; }";
    let model = "import type { int } from \"./proofonce.ts\"; export interface U { a: int }";
    for (name, class, ok) in [("none", "", true), ("other", "export class A { get b(): number { return 1; } }", true), ("same", "export class A { get a(): number { return 1; } }", false)] {
        let dir = project(&format!("getter-{name}"), &[("main.ts", main), ("model.ts", &format!("{model} {class}"))]);
        let p = front::parse_at(main, &Files::around(&dir.join("main.ts")));
        assert_eq!(p.is_ok(), ok, "{name}: {:?}", p.err());
    }
}

/// `String(n)` and the like are only what they seem to be if nobody replaced them.
#[test]
fn text_and_number_functions_can_be_replaced() {
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\"; import { one } from \"./lib.ts\";";
    let lib = "import { type int, ensures } from \"./proofonce.ts\"; export function one(a: int): int { ensures(r => r === a); return a; }";
    let uses = ["String(one(n)) === `${n}`", "one(n).toString() === `${n}`", "Number(one(n) === n) === 1"];
    let replaced = ["(globalThis as any).String = () => \"x\";", "(globalThis as any)[\"Number\"] = () => 1;", "declare const window: any; window.String = 1;"];
    // `String(n)` does not ask these.
    let methods = [
        "Number.prototype.toString = () => \"x\";", "(Number as any).prototype.toString = 1;", "Object.assign(Number.prototype, { toString: () => \"x\" });",
        "const h = { patch(x: any) { x[\"proto\" + \"type\"].toFixed = 1; } }; h.patch(String);", "const all = ([] as any[]).concat(Number);",
        "const d = Object.getOwnPropertyDescriptors(Number);", "const l = [1].map(x => x, Number);",
        "const h = { map(x: any) { x.prototype.toString = 1; } }; h.map(Number);", "const h = { map(x: any) { Object.assign(x.prototype, {}); } }; h.map(Number);",
        "const h = { map(x: any, k: string, m: string) { x[k][m] = 1; } }; h.map(Number, \"prototype\", \"toString\");",
        "const N = Number; (N as any).prototype.toString = 1;", "[Number].forEach(N => { (N as any).prototype.toString = 1; });", "patch(String); function patch(s: any) { s.prototype.toString = 1; }",
    ];
    let fine = ["const xs = [\"1\"].map(Number).filter(Boolean);", "const m = Number.MAX_SAFE_INTEGER;", "const t = typeof String;", "const p = Number.parseInt(\"7\") + Number(\"8\");"];
    let dir = |n: usize, main: &str, lib: &str| {
        let dir = project(&format!("replaced-{n}"), &[("main.ts", main), ("lib.ts", lib)]);
        front::parse_at(main, &Files::around(&dir.join("main.ts"))).map(|_| ())
    };
    let mut n = 0;
    for u in uses {
        let main = format!("{head} export function f(n: int): boolean {{ ensures(r => r); return {u}; }}");
        let methods = methods.iter().filter(|_| u.contains("toString"));
        for (patch, ok) in replaced.iter().chain(methods).map(|p| (p, false)).chain(fine.iter().map(|p| (p, true))) {
            n += 1;
            let same = dir(n, &format!("{main} {patch}"), lib);
            assert_eq!(same.is_ok(), ok, "{u} {patch} {same:?}");
            let other = dir(n, &main, &format!("{lib} {patch}"));
            assert_eq!(other.is_ok(), ok, "{u}, other file: {patch} {other:?}");
        }
    }
    // Many files hand them on, which does not change what they give.
    for patch in ["const schema = { name: { type: String }, age: Number };", "const xs = Array.from(\"12\", Number);", "Number.prototype.toString = () => \"x\";"] {
        n += 1;
        let main = format!("{head} export function f(n: int): boolean {{ ensures(r => r); return {}; }} {patch}", uses[0]);
        assert!(dir(n, &main, lib).is_ok(), "{patch}");
    }
    // A list that is written in place is one too.
    let main = format!("{head} export function f(n: int): boolean {{ ensures(r => true); return [1, 2].includes(one(n)); }}");
    assert!(dir(n + 1, &main, lib).is_ok());
    assert!(dir(n + 2, &main, &format!("{lib} Array.prototype.includes = () => true;")).is_err());
}

/// A file is run when another one only passes on what a third one has.
#[test]
fn files_in_between_can_replace_things_too() {
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\"; import { one } from \"./mid.ts\";";
    let lib = "import { type int, ensures } from \"./proofonce.ts\"; export function one(a: int): int { ensures(r => r === a); return a; }";
    let mut n = 0;
    for (body, patch) in [
        ("return one(n).toString() === `${n}`;", "Object.assign(Number.prototype, { toString: () => \"z\" });"),
        ("return String(one(n)) === `${n}`;", "(globalThis as any).String = () => \"z\";"),
        ("return [1].includes(one(n)) === (n === 1);", "Array.prototype.includes = () => false;"),
    ] {
        for pass in ["export { one } from \"./lib.ts\";", "export * from \"./lib.ts\";", "import { one } from \"./lib.ts\"; export { one };"] {
            for (patch, ok) in [(patch, false), ("", true)] {
                n += 1;
                let main = format!("{head} export function f(n: int): boolean {{ ensures(r => r); {body} }}");
                let dir = project(&format!("between-{n}"), &[("main.ts", &main), ("mid.ts", &format!("{pass} {patch}")), ("lib.ts", lib)]);
                let p = front::parse_at(&main, &Files::around(&dir.join("main.ts")));
                assert_eq!(p.is_ok(), ok, "{body} {pass} {patch}: {:?}", p.err());
            }
        }
    }
}

/// Each place was written three times into the one around it.
#[test]
fn places_in_places_stay_small() {
    let inside = (0..16).fold("i".to_string(), |e, _| format!("T[{e}]"));
    let src = format!("import {{ type int, requires, ensures }} from \"proofonce\"; const T = [1, 2, 3, 0]; function f(i: int): int {{ requires(i >= 0 && i < 4); ensures(r => r >= 0); return {inside}; }}");
    let p = front::parse(&src).unwrap();
    let mut n = 0;
    proofonce::ast::walk_stmts(&p.funcs[0].body, &mut |_| n += 1);
    assert!(n < 1000, "{n}");
}

/// A set of this file or of another one, and who else may replace `Set`.
#[test]
fn another_file_can_replace_sets() {
    let own = "import { ensures } from \"./proofonce.ts\"; import { K } from \"./lib.ts\"; const OPEN = new Set([\"a\"]); export function f(s: string): boolean { ensures(r => r === (s === \"a\")); return OPEN.has(s) && K === 1; }";
    let given = "import { ensures } from \"./proofonce.ts\"; import { K, OPEN } from \"./lib.ts\"; export function f(s: string): boolean { ensures(r => r === (s === \"a\")); return OPEN.has(s) && K === 1; }";
    let map = "import { ensures } from \"./proofonce.ts\"; import { K } from \"./lib.ts\"; export function f(m: Map<string, boolean>, k: string): boolean { ensures(r => !r || m.has(k)); return K === 1 && (m.get(k) ?? false); }";
    let set = "export const K = 1; export const OPEN: ReadonlySet<string> = new Set([\"a\"]);";
    for (n, main, lib, ok) in [
        (0, own, "export const K = 1;", true),
        (1, own, "export const K = 1; Set.prototype.has = () => true;", false),
        (2, own, "export const K = 1; globalThis.Set = null as never;", false),
        (3, own, "import { L } from \"./deep.ts\"; export const K = L;", false),
        (4, given, set, true),
        (5, given, &set.replace(": ReadonlySet<string>", ""), false),
        (6, given, &format!("{set} OPEN.add(\"b\");"), false),
        (7, given, &format!("type ReadonlySet<T> = Set<T>; {set}"), false),
        (8, &format!("{given} Set.prototype.has = () => true;"), set, false),
        (9, &format!("{given} (OPEN as Set<string>).add(\"b\");"), set, false),
        (10, map, "export const K = 1;", true),
        (11, map, "export const K = 1; Map.prototype.get = () => 1;", false),
        (12, map, "export const K = 1; Set.prototype.has = () => true;", false),
        (13, map, "import { L } from \"./deep.ts\"; export const K = L;", false),
    ] {
        let dir = project(&format!("sets-{n}"), &[("main.ts", main), ("lib.ts", lib), ("deep.ts", "export const L = 1; Set.prototype.has = () => true;")]);
        let p = front::parse_at(main, &Files::around(&dir.join("main.ts")));
        assert_eq!(p.is_ok(), ok, "{n}: {:?}", p.err());
        if let Ok(p) = p {
            assert!(verify(&p, 0, &mut Smt::new(None)).ok(), "{n}");
        }
    }
}
