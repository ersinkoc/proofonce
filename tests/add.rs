//! Contracts written for functions that have none.

use proofonce::add::{Added, Options, add};
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::verify;

fn run(src: &str) -> Added {
    run_with(src, false)
}

fn run_with(src: &str, int: bool) -> Added {
    let mut smt = Smt::new(None);
    let a = add(src, Options { int, ..Options::default() }, &mut smt).unwrap_or_else(|d| panic!("{d:?}"));
    let p = front::parse(&a.source).unwrap_or_else(|d| panic!("{d:?}\n{}", a.source));
    for i in 0..p.funcs.len() {
        assert!(verify(&p, i, &mut smt).ok(), "{}", a.source);
    }
    assert!(!a.source.contains("/*proofonce*/"), "{}", a.source);
    a
}

/// The lines written into the last function.
fn lines(code: &str) -> Vec<String> {
    let mut a = run(&format!("import {{ type int, idiv }} from \"proofonce\";\n{code}"));
    assert!(a.skipped.is_empty(), "{:?}", a.skipped);
    a.done.pop().unwrap().1
}

fn why(code: &str) -> String {
    let mut a = run(&format!("import {{ type int, idiv }} from \"proofonce\";\n{code}"));
    a.skipped.pop().expect("something is left alone").1
}

#[test]
fn division_needs_a_divisor() {
    assert_eq!(lines("function f(a: int, b: int): int { return a % b; }")[0], "requires(b !== 0);");
}

#[test]
fn locals_are_written_in_terms_of_parameters() {
    let got = lines("function f(t: int, a: int, b: int): int { let n = a; n += b; const m = n; return idiv(t, m); }");
    assert_eq!(got, ["requires(isInt(a + b));", "requires(a + b !== 0);"]);
}

#[test]
fn does_not_forbid_calls_that_work() {
    let got = lines("function f(total: int, used: int): int { if (used >= total) return 0; return total - used; }");
    assert_eq!(got, ["requires(used >= total || isInt(total - used));", "draft(r => r >= 0);"]);
}

#[test]
fn a_throw_becomes_a_condition() {
    let got = lines("function f(x: int, lo: int, hi: int): int { if (lo > hi || x === 3) throw 1; return Math.max(lo, Math.min(hi, x)); }");
    assert_eq!(got, ["throws(lo > hi || x === 3);", "draft(r => r >= lo);", "draft(r => r <= hi);"]);
}

#[test]
fn a_throw_has_its_exact_condition_or_none() {
    let got = lines("function f(n: int): string { if (n < 0) throw 1; if (n > 9) throw 2; return `${n}`; }");
    assert_eq!(got, ["throws(n < 0, n > 9);"]);
    let got = lines("function f(k: string): int { switch (k) { case \"a\": return 1; default: throw new Error(\"unknown \" + k); } }");
    assert_eq!(got[0], "throws(k !== \"a\");");
    // The other conditions are not for calls that throw already.
    let got = lines("function f(a: int, b: int): int { if (a < 0) throw new Error(\"negative\"); return Math.floor(a / b); }");
    assert_eq!(got[..2], ["requires(a < 0 || b !== 0);", "throws(a < 0);"]);
    let got = lines("function f(name: string): int { if (name.length > 50) throw Error(\"long: \" + String(name.length)); return name.length; }");
    assert_eq!(got[0], "throws(name.length > 50);");
    let got = lines("function f(a: int): int { if (a * 0 === 1) throw new Error(\"never\"); return a; }");
    assert_eq!(got, ["draft(r => r === a);"]);
    // What is thrown is not only made there.
    let got = lines("function g(a: int): int { return a; } function f(n: int): int { if (n < 0) throw g(n); return n; }");
    assert_eq!(got[0], "requires(n >= 0);");
}

#[test]
fn conditions_of_callees_are_passed_on() {
    let got = lines("function g(a: int): int { if (a < 1) throw 1; return a; }
        function f(n: int, on: boolean): int { return on ? g(n) : 0; }");
    assert_eq!(got, ["requires(!on || n >= 1);"]);
}

#[test]
fn the_order_of_functions_does_not_matter() {
    let a = run("import { type int } from \"proofonce\";
        function f(n: int): int { return g(n); }
        function g(a: int): int { if (a < 1) throw 1; return a; }");
    assert_eq!(a.done.len(), 2);
}

#[test]
fn says_the_strongest_simple_facts_once() {
    assert_eq!(lines("function f(a: int): int { return a; }"), ["draft(r => r === a);"]);
    assert_eq!(lines("function f(a: int): int { return Math.max(a, 5); }"), ["draft(r => r >= a);", "draft(r => r >= 5);"]);
    assert_eq!(lines("function f(r: int): int { return Math.abs(r); }")[0], "draft(result => result >= r);");
}

#[test]
fn loops_get_their_invariants() {
    let got = lines("function f(n: int): int { let c = 0; for (let i = 0; i < n; i++) { if (i % 3 === 0) c++; } return c; }");
    assert_eq!(got, ["draft(r => r >= 0);", "invariant(() => c >= 0);", "invariant(() => c <= i);"]);
}

#[test]
fn existing_contracts_and_code_are_left_as_they_are() {
    let src = "import { type int, requires, ensures } from \"proofonce\";
export function g(a: int): int { requires(a > 0); ensures(r => r > 0); return a; }
// keep
function f(a: int): int { return g(a); }
";
    let a = run(src);
    assert_eq!(a.done[0].1, ["requires(a > 0);", "draft(r => r > 0);"]);
    let without: String = a.source.replace("\n  requires(a > 0);\n  draft(r => r > 0);\n", "").replace(" draft,", "");
    assert_eq!(without, src);
}

#[test]
fn adds_an_import_next_to_a_type_import() {
    let a = run("import type { int } from \"proofonce\";\nfunction f(a: int): int { return a % a; }\n");
    assert!(a.source.starts_with("import type { int } from \"proofonce\";\nimport { requires, draft } from \"proofonce\";\n"), "{}", a.source);
}

#[test]
fn does_not_guess_when_no_call_was_seen_working() {
    // Every call runs longer than the sampling allows.
    let got = lines("function f(a: int, b: int): int {
        for (let i = 0; i < 1000; i++) {}
        if (a > b) return a - b;
        return 0; }");
    assert_eq!(got[0], "requires(a <= b || isInt(a - b));");
}

#[test]
fn writes_nothing_when_the_runtime_is_an_older_one() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("add-stale");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("code.ts");
    let src = "import { type int } from \"./proofonce.ts\";\nfunction f(a: int): int { return a % a; }\n";
    let run = |runtime: &str| {
        std::fs::write(&file, src).unwrap();
        std::fs::write(dir.join("proofonce.ts"), runtime).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_proofonce"))
            .args(["add", "--no-cache"])
            .arg(&file)
            .output()
            .unwrap();
        (out.status.code(), std::fs::read_to_string(&file).unwrap())
    };
    let old = front::RUNTIME.replace("export function draft", "function draft");
    assert_eq!(run(&old), (Some(2), src.to_string()));
    let (code, text) = run(front::RUNTIME);
    assert_eq!(code, Some(0));
    assert!(text.contains("requires(a !== 0);"));
}

#[test]
fn says_why_a_function_is_left_alone() {
    assert!(why("function f(a: number): int { return 1; }").contains("no trace of fractions"));
    assert!(why("function f(a: int): int { return f(a); }").contains("recursion"));
    assert!(why("function f(a: int): int { throw 1; }").contains("no condition"));
    assert!(why("function g(a: number): int { return 1; } function f(a: int): int { return g(a); }").contains("no contract"));
    let untouched = "import { type int } from \"proofonce\";\nfunction f(a: number): int { return 1; }";
    assert_eq!(run(untouched).source, untouched);
}

#[test]
fn a_file_without_the_library_is_not_changed() {
    let src = "function f(a: number): number { return a; }";
    let a = run(src);
    assert_eq!(a.source, src);
    assert!(a.skipped[0].1.contains("no trace of fractions"));
    assert_eq!(a.unclear, ["f"]);
}

/// The lines written into each function with `--int`.
fn whole(code: &str) -> Vec<(String, Vec<String>)> {
    run_with(code, true).done
}

fn guarded(rest: &str) -> bool {
    let code = format!("function f(a: number): number {{ return Math.max(a, 5); }}\n{rest}");
    whole(&code).iter().find(|d| d.0 == "f").unwrap().1.contains(&"requires(isInt(a));".to_string())
}

#[test]
fn guards_only_what_unverified_code_can_call() {
    assert!(!guarded("function g(n: number): number { return f(n); }"));
    assert!(!guarded(""), "nobody calls it");
    for rest in [
        "export { f };",
        "export { f as other };",
        "export default f;",
        "class C { m(x: any) { return f(x); } }",
        "const all = [1.5].map(f);",
        "const alias = f;",
        "console.log(f(1));",
        "function g(s: string): number { return f(s.length); }",
        "function g(n: number): number { return f(n); } const x = f(3);",
    ] {
        assert!(guarded(rest), "{rest}");
    }
    let code = "export const f = (a: number): number => { return Math.max(a, 5); };";
    assert_eq!(whole(code)[0].1[0], "requires(isInt(a));");
}

#[test]
fn a_guard_alone_is_a_contract_that_callers_can_use() {
    let a = run_with("export function g(a: number, b: number): boolean { return f(a, b); }
        function f(a: number, b: number): boolean { return a < b; }", true);
    assert!(a.skipped.is_empty(), "{:?}", a.skipped);
    assert_eq!(a.done.iter().map(|d| d.1.len()).collect::<Vec<_>>(), [1, 1]);
}

#[test]
fn fractions_are_never_converted() {
    let src = "function vat(net: number): number { return net * 1.2; }
function part(a: number, b: number): number { return a / b; }
function called(a: number): number { return a - 1; }
function uses(a: number): number { return vat(a); }
function list(a: number[]): number { return 1; }
called(-(9.5));
";
    let a = run_with(src, true);
    assert!(a.done.is_empty(), "{:?}", a.done);
    assert_eq!(a.source, src, "and the file stays as it is");
    let why = |f: &str| a.skipped.iter().find(|s| s.0 == f).unwrap().1.clone();
    assert!(why("vat").contains("not 1.2"));
    assert!(why("part").contains("fraction"));
    assert!(why("called").contains("-9.5"));
    assert!(why("list").contains("a list with numbers"));
    // Also if the number is a field that somebody else reads.
    let src = "interface Line { price: number }\nfunction all(lines: Line[], a: number): boolean { return a > 1 && lines.every(l => l.price > a); }\n";
    let a = run_with(src, true);
    assert_eq!((a.source.as_str(), a.done.len()), (src, 0));
    let a = run_with("export function f(on: boolean[], a: number): number { return Math.min(a, on.filter(x => x).length); }", true);
    assert_eq!(a.done[0].1[0], "requires(isInt(a));", "{:?}", a.done);
}

#[test]
fn items_of_tuples_and_fields_of_unions_are_named_as_in_the_source() {
    assert_eq!(lines("function f(p: [int, int]): int { return p[0] + 1; }"), ["requires(isInt(p[0] + 1));", "draft(r => r > p[0]);"]);
    assert_eq!(lines("function f(p: [int, [int, int]], n: int): int { return idiv(p[1][0], n); }"), ["requires(n !== 0);"]);
    let union = "s: { kind: \"a\"; x: int } | { kind: \"b\" }";
    assert_eq!(lines(&format!("function f({union}): int {{ if (s.kind === \"b\") return 0; return s.x + 1; }}")), ["requires(s.kind === \"b\" || isInt(s.x + 1));"]);
}

#[test]
fn a_condition_is_only_for_the_calls_that_need_it() {
    let switch = "switch (k) { case \"box\": return w * h; case \"dot\": return 0; }";
    let one = lines(&format!("function f(k: \"box\" | \"dot\", w: int, h: int): int {{ {switch} }}"));
    assert_eq!(one[0], "requires(k !== \"box\" || isInt(w * h));");
}

/// These asked about texts that a smaller program did not have.
#[test]
fn functions_with_texts_and_numbers_get_drafts() {
    let got = lines("function f(s: string): int { if (\"k\" + s === \"ka\") return 1; return 2; }");
    assert_eq!(got, ["draft(r => r > 0);", "draft(r => r <= 2);"]);
    let got = lines("function f(k: \"a\" | \"bc\", n: int): int { if (k.length > 1) return 1; return `${n}`.length > 3 ? 1 : 1; }");
    assert_eq!(got, ["draft(r => r === 1);"]);
}

/// A guard would throw in a call that works today.
#[test]
fn values_that_are_not_whole_numbers_are_noticed() {
    let one = |call: &str| {
        let a = run_with(&format!("export function f(a: number): number {{ return a > 1 ? 1 : 0; }}\n{call}\n"), true);
        a.done.len()
    };
    for call in [
        "f(2 ** -1);", "const n = 3; f(2 ** n);", "let x = 4; x **= -1; f(x);", "f(NaN);", "f(-Infinity);", "f(Number.EPSILON);", "f(Number.MAX_VALUE);",
        "f(1e20);", "f(10 ** 20);", "f(5 % 0);", "let x = 5; x %= 0; f(x);", "f(Number(\"1.5\"));", "f(Number(1.5));", "f(Number(\"abc\"));", "f(+\"1.5\");", "f(-\"1.5\");", "f(1 / 0);",
        "f(Number.MAX_SAFE_INTEGER * 2);", "f(9007199254740991 + 1);", "f(Number(undefined));", "f(Number([1, 2]));", "f(+[1.5]);", "f(Math.max());", "f(Math.floor(NaN));",
        "f(parseInt(\"px\"));", "f(parseInt(\"\"));", "f(parseInt(\"9\", 2));", "const b = 2; f(parseInt(\"9\", b));", "f(parseInt(\"99999999999999999999\"));", "f(Number.parseInt(\"-\"));", "f(Date.parse(\"2026\"));", "f(\"a\".charCodeAt(1));", "function g(s: string) { f(s.charCodeAt(0)); }",
        "let x = 9007199254740991; x++; f(x);", "let x = 9007199254740991; x += 1; f(x);", "f(globalThis.NaN);",
    ] {
        assert_eq!(one(call), 0, "{call}");
    }
    for call in [
        "f(2 ** 3);", "const n = 3; f(n ** 2);", "let x = 4; x **= 2; f(x);", "f(10 % 3);", "let x = 5; x %= 2; f(x);", "f(Number.MAX_SAFE_INTEGER);", "f(Number(\"42\"));", "f(Number(\"\"));", "f(+\" 7 \");", "f(6 / 3);", "f(\"a\".charCodeAt(0));",
        "f(parseInt(\"12px\"));", "f(parseInt(\" -12.5 \"));", "f(parseInt(\"7\", 10));", "f(parseInt(\"ff\", 16));", "f(parseInt(\"0x1f\"));", "f(Number([]));", "f(+[42]);", "f(Math.floor(5 / 2));", "f(Math.max(1, 2));", "f(3 * 4 - 1);",
        "let x = 9007199254740990; x++; f(x);", "let x = 1; x++; x *= 3; f(x);",
    ] {
        assert_eq!(one(call), 1, "{call}");
    }
}

/// The same for items of tuples, and for other ways to call a function.
#[test]
fn calls_with_fractions_are_noticed_however_they_are_written() {
    let one = "function f(a: number): number { return a > 1 ? 1 : 0; }";
    let pair = "function f(p: [number, number]): number { return p[0] - p[1]; }";
    let within = "function f(x: number, [lo, hi]: [number, number]): boolean { return lo <= x && x <= hi; }";
    for (f, call, converts) in [
        (pair, "f([0.5, 2]);", false), (pair, "const q: [number, number] = [0.5, 2]; f(q);", false), (pair, "f([1, 2]);", true),
        (within, "f(1, [0.5, 2]);", false), (within, "f(1, [1, 2.5]);", false), (within, "f(1, [1, 2]);", true),
        (one, "(f)(0.5);", false), (one, "f!(0.5);", false), (one, "(f as any)(0.5);", false), (one, "(0, f)(0.5);", false),
        (one, "const g = f; g(0.5);", false), (one, "const g = f; g(5);", true), (one, "f.call(null, 0.5);", false), (one, "f.bind(null, 0.5)();", false),
        (one, "const [x] = [0.5]; f(x);", false), (one, "const l = [0.5]; f(l.length);", true),
        (one, "f(Math.floor(2 ** 60));", false), (one, "f(Math.pow(2, 0.5));", false), (one, "f(Number(`1.5`));", false), (one, "f(3e9 * 3e6 * 2);", false),
        (one, "f(Number(\"0x10\"));", true), (one, "f(+\"0b11\");", true), (one, "f((4 + 2) / 3);", true), (one, "f(Math.round(2.5));", true), (one, "f(0.5 * 2);", true),
    ] {
        let a = run_with(&format!("export {f}\n{call}\n"), true);
        assert_eq!(!a.done.is_empty(), converts, "{f} {call}");
    }
}

#[test]
fn guards_do_not_get_in_the_way_of_verified_callers() {
    let a = run_with("export function least(a: number, b: number): number { return Math.min(a, b); }
        export function pages(total: number, size: number): number {
          return least(Math.floor(total / size), total % size); }", true);
    let guards = a.done.iter().filter(|d| d.1[0].starts_with("requires(isInt(")).count();
    assert_eq!((guards, a.skipped.len()), (2, 0));
}

#[test]
fn asks_before_converting() {
    let src = "function whole(a: number): number { return a - 1; }\nfunction vat(a: number): number { return a * 1.2; }\n";
    let a = run(src);
    assert_eq!((a.source.as_str(), a.unclear), (src, vec!["whole".to_string()]));
}

#[test]
fn the_import_goes_where_it_is_allowed() {
    let f = "function f(a: number): number { return a % 7; }\n";
    let import = "import { type int, draft } from \"proofonce\";\n";
    for (before, after) in [
        ("", format!("{import}\n")),
        ("/** About f. */\n", format!("{import}\n/** About f. */\n")),
        ("\"use client\";\n", format!("\"use client\";\n{import}\n")),
        ("#!/usr/bin/env node\n", format!("#!/usr/bin/env node\n{import}\n")),
        ("// License\nimport fs from \"node:fs\";\n", format!("// License\n{import}import fs from \"node:fs\";\n")),
    ] {
        let got = run_with(&format!("{before}{f}"), true).source;
        assert!(got.starts_with(&format!("{after}function f(a: int): int {{\n  draft(")), "{got}");
    }
}

#[test]
fn converts_locals_as_well() {
    let a = run_with("function f(a: number): number { let x: number = a; const y: number = 2; x = y; return x; }", true);
    assert!(a.source.contains("let x: int = a; const y: int = 2;"), "{}", a.source);
}

#[test]
fn missing_values_are_guarded() {
    let ty = "interface P { price: number; off?: number; left: number | null }";
    let a = run_with(&format!("{ty} export function f(p: P): number {{ return p.price - (p.off ?? 0); }} export function g(p: P): number {{ return p.left!; }}"), true);
    assert!(a.source.contains("price: int; off?: int; left: int | null"), "{}", a.source);
    let of = |name: &str| a.done.iter().find(|d| d.0 == name).unwrap().1.clone();
    assert_eq!(of("f"), ["requires(isInt(p.price), p.off === undefined || isInt(p.off));", "requires(isInt(p.price - (p.off ?? 0)));"]);
    assert_eq!(of("g"), ["requires(p.left === null || isInt(p.left));", "requires(p.left !== null);", "draft(r => r === p.left!);"]);
    let a = run_with("interface A { zip: number } interface U { a?: A } export function f(u: U | null): number { return (u?.a?.zip ?? 0) + 1; }", true);
    assert_eq!(a.done[0].1, ["requires(u === null || u.a === undefined || isInt(u.a.zip));", "requires(isInt((u?.a?.zip ?? 0) + 1));"]);
    // There is no name for what is guarded.
    let a = run_with("export function f({ a, size = 20 }: { a: number; size?: number }): number { return a * size; }", true);
    assert!(a.done.is_empty() && a.skipped[0].1.contains("default values"), "{:?}", a.skipped);
}

#[test]
fn what_types_say_is_not_written_again() {
    let head = "import { type int } from \"proofonce\";\nenum Color { Red, Green }\n";
    let level = run(&format!("{head}function f(level: 1 | 2 | 3, n: int): int {{ return Math.floor(n / level); }}"));
    assert!(!level.source.contains("requires("), "{}", level.source);
    // TypeScript lets every number be a `Color`.
    let color = run(&format!("{head}function f(c: Color, n: int): int {{ return Math.floor(n / c); }}"));
    assert!(color.source.contains("requires(c !== 0);"), "{}", color.source);
}

/// `tsc` says that `c !== 0` has no overlap if no color is 0.
#[test]
fn typescript_accepts_what_is_written_about_an_enum() {
    let head = "import { type int } from \"proofonce\";\nenum Color { Red = 1, Green }\ninterface O { c: Color }\n";
    for (code, want) in [
        ("function f(c: Color, n: int): int { return Math.floor(n / c); }", "requires(c < 0 || c > 0);"),
        ("function f(o: O, n: int): int { return Math.floor(n / o.c); }", "requires(o.c < 0 || o.c > 0);"),
        ("function f(c?: Color): int { return Math.floor(7 / (c ?? 1)); }", "requires((c ?? 1) < 0 || (c ?? 1) > 0);"),
        ("const T = { 1: 5, 4: 2 }; function f(c: Color): int { return T[c]; }", "requires(c === 1 || c >= 4 && c <= 4);"),
    ] {
        let out = run(&format!("{head}{code}"));
        assert!(out.source.contains(want), "{}", out.source);
    }
}

#[test]
fn a_fixed_place_asks_for_the_length() {
    assert_eq!(lines("function f(xs: int[]): int { return xs[2]; }")[0], "requires(xs.length > 2);");
}

/// Texts are written as JavaScript reads them: `"\01"` is an error there.
#[test]
fn odd_letters_are_written_so_that_they_can_be_read() {
    for call in [r#"replaceAll("\x001", "b")"#, r#"replace("a", "\x002")"#, r#"padStart(9, "\x003")"#] {
        let all = lines(&format!("function f(s: string, xs: string[]): string {{ return xs[s.{call}.length]!; }}"));
        assert!(all.iter().any(|l| l.contains(r"\u0000")) && !all.iter().any(|l| l.contains(r"\0")), "{all:?}");
    }
}

#[test]
fn sizes_of_sets_are_written_as_such() {
    for (code, want) in [
        ("function f(s: Set<int>): int { return 100 % s.size; }", "s.size"),
        ("function f(o: { s: Set<int> }): int { return 100 % o.s.size; }", "o.s.size"),
        ("function f({ s }: { s: Map<string, int> }): int { return 100 % s.size; }", "s.size"),
    ] {
        let all = lines(code);
        assert!(all.iter().any(|l| l.contains(want)) && !all.iter().any(|l| l.contains("length")), "{all:?}");
    }
    run("import { type int } from \"proofonce\"; function f(s: Set<int>): int { return s.size; } function g(s: Set<int>): int { return s.size > 0 ? 1 : 0; } function h(m: Map<int, int>): int { let i = 0; while (i < m.size) { i++; } return i; }");
}
