//! Types that come from other files.

use proofonce::add;
use proofonce::front::{self, Diag};
use proofonce::repair::repair;
use proofonce::smt::Smt;
use proofonce::suggest::{apply, suggest};
use proofonce::types::Files;
use proofonce::verify::verify;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::Command;

const HEAD: &str = "import { type int, requires, ensures, invariant } from \"./proofonce.ts\";\n";
const INT: &str = "import type { int } from \"./proofonce.ts\";\n";

/// A new folder with the library and these files.
fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("imports").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files.iter().chain(&[("proofonce.ts", front::RUNTIME)]) {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

fn parse(dir: &Path, code: &str) -> Result<proofonce::ast::Program, Vec<Diag>> {
    front::parse_at(&format!("{HEAD}{code}"), &Files::around(&dir.join("main.ts")))
}


/// Reads the field `field` of the imported type `O`.
fn reads(dir: &Path, from: &str, field: &str) -> Result<(), String> {
    let code = format!("import type {{ O }} from \"{from}\";\nfunction f(o: O): int {{ ensures(r => r === o.{field}); return o.{field}; }}");
    parse(dir, &code).map(|_| ()).map_err(|d| d.iter().map(|d| d.msg.clone()).collect::<Vec<_>>().join("; "))
}

fn refused(dir: &Path, from: &str, field: &str, why: &str) {
    let got = reads(dir, from, field).expect_err("it is accepted");
    assert!(got.contains(why), "{got}");
}

/// What `tsc` 7.1.2 reads in each of these cases, with `bundler` as well as
/// `nodenext`. Every candidate declares the type with another field.
#[test]
fn finds_the_file_that_tsc_reads() {
    let all = ["types.ts", "types.tsx", "types.d.ts", "types/index.ts"];
    let field = |file: &str| file.replace(['.', '/'], "_");
    for skip in 0..all.len() {
        let texts: Vec<(&str, String)> = all[skip..]
            .iter()
            .map(|f| (*f, format!("import type {{ int }} from \"{}/proofonce.ts\";\nexport interface O {{ {}: int }}", if f.contains('/') { ".." } else { "." }, field(f))))
            .collect();
        let files: Vec<(&str, &str)> = texts.iter().map(|(f, t)| (*f, t.as_str())).collect();
        let dir = project(&format!("order{skip}"), &files);
        reads(&dir, "./types", &field(all[skip])).unwrap();
        if skip < 3 {
            reads(&dir, "./types.js", &field(all[skip])).unwrap();
        } else {
            refused(&dir, "./types.js", "x", "`./types.js` was not found");
        }
    }
    // A name with an ending: which of the files that exist is read.
    for (i, (from, exist, field)) in [
        ("types.jsx", &["ts", "tsx", "d.ts"][..], "tsx"),
        ("types.jsx", &["ts", "d.ts"], "ts"),
        ("types.d.ts", &["ts", "tsx", "d.ts"], "ts"),
        ("types.d.ts", &["tsx", "d.ts"], "tsx"),
        ("types.d.ts", &["d.ts"], "d_ts"),
        ("types.tsx", &["ts", "tsx"], "tsx"),
        ("types.ts", &["ts", "tsx", "d.ts"], "ts"),
        ("types.mjs", &["mts", "d.mts", "ts"], "mts"),
        ("types.mjs", &["d.mts", "ts"], "d_mts"),
        ("types.cjs", &["cts", "d.cts", "ts"], "cts"),
        ("types.cjs", &["d.cts", "ts"], "d_cts"),
        ("types.mts", &["mts", "ts"], "mts"),
        ("types.cts", &["cts", "ts"], "cts"),
    ].into_iter().enumerate() {
        let texts: Vec<_> = exist
            .iter()
            .map(|e| (format!("types.{e}"), format!("{INT}export interface O {{ {}: int }}", e.replace('.', "_"))))
            .collect();
        let files: Vec<_> = texts.iter().map(|(f, t)| (f.as_str(), t.as_str())).collect();
        let dir = project(&format!("ending{i}"), &files);
        reads(&dir, &format!("./{from}"), field).unwrap_or_else(|e| panic!("{from} {exist:?}: {e}"));
    }
    let dir = project("folder", &[("types/index.ts", ""), ("types/package.json", "{}")]);
    refused(&dir, "./types", "x", "is a folder with a `package.json`");
}

#[test]
fn follows_exports_like_tsc() {
    let o = |field: &str| format!("{INT}export interface O {{ {field}: int }}");
    let (one, two) = (o("one"), o("two"));
    for (name, types, field) in [
        ("named", "export { O } from \"./one\"; export * from \"./two\";", "one"),
        ("renamed", "export type { P as O } from \"./p\";", "p"),
        ("imported", "import type { P as Q } from \"./p\"; export type { Q as O };", "p"),
        // The name inside the file means something else.
        ("hidden", &format!("{INT}interface O {{ local: int }} interface P {{ p: int }} export {{ P as O }};"), "p"),
        ("own", &format!("{INT}export * from \"./one\"; export interface O {{ own: int }}"), "own"),
        ("diamond", "export * from \"./b\"; export * from \"./c\";", "one"),
        ("through", "import type { O as A } from \"./one\"; export type O = Readonly<A>;", "one"),
        ("inherited", "import type { O as A } from \"./one\"; export interface O extends A { more: string }", "one"),
        ("library", &format!("{INT}export * from \"./proofonce.ts\"; export * from \"./one\";"), "one"),
        ("inside", "import type { O as A } from \"./one\"; export interface O { in: A }", "in.one"),
    ] {
        let dir = project(name, &[
            ("types.ts", types),
            ("one.ts", &one),
            ("two.ts", &two),
            ("p.ts", &format!("{INT}export interface P {{ p: int }}")),
            ("b.ts", "export * from \"./one\"; export * from \"./types\";"),
            ("c.ts", "export * from \"./one\";"),
        ]);
        reads(&dir, "./types", field).unwrap_or_else(|e| panic!("{name}: {e}"));
        refused(&dir, "./types", "other", "no field `other`");
    }
}

/// Not finding a type is only a problem for those who use it.
#[test]
fn what_cannot_be_followed_is_refused() {
    let field = |ty: &str| format!("{INT}export interface O {{ ok: int; x: {ty} }}");
    let one = format!("{INT}export interface O {{ one: int }}");
    for (name, types, why) in [
        ("two", "export * from \"./one\"; export * from \"./two\";".to_string(), "exports `O` from more than one file"),
        ("star_package", "export * from \"./one\"; export * from \"zod\";".into(), "such as `zod`"),
        ("private", format!("{INT}interface O {{ x: int }}"), "does not export `O`"),
        ("syntax", "export interface O {".into(), "types.ts has a syntax error"),
        ("package", "export type { O } from \"zod\";".into(), "such as `zod`"),
        ("alias", "export type { O } from \"@/types\";".into(), "such as `@/types`"),
        ("gone", "export type { O } from \"./gone\";".into(), "`./gone` was not found"),
        ("circle", "export type { O } from \"./circle\";".into(), "does not export `O`"),
        ("default", "export { default as O } from \"./one\";".into(), "default exports"),
        ("class", "export class O { x = 1 }".into(), "`O` is not a plain object type"),
        ("generic", format!("{INT}export interface O<T> {{ x: int }}"), "generic types"),
        ("itself", field("O"), "`O` contains itself"),
        ("mutual", format!("{INT}import type {{ P }} from \"./back\"; export interface O {{ x: P }}"), "`O` contains itself"),
        ("own_int", "type int = string; export interface O { x: int }".into(), "expected `int`"),
        ("no_int", "export interface O { x: int }".into(), "`int` is not declared in "),
        ("other_int", "import type { int } from \"./one\"; export interface O { x: int }".into(), "does not export `int`"),
        ("number", field("number"), "use `int` for the field `x` in "),
        ("missing", field("Missing"), "`Missing` is not declared in "),
        ("namespace", "import type * as N from \"./one\"; export interface O { x: N.O }".into(), "names such as `a.b`"),
        ("fake", "import type { int } from \"./fake/proofonce.ts\"; export interface O { x: int }".into(), "differs from the runtime"),
        ("not_installed", "import type { int } from \"proofonce\"; export interface O { x: int }".into(), "proofonce"),
    ] {
        let dir = project(name, &[
            ("types.ts", &types),
            ("one.ts", &one),
            ("two.ts", &one),
            ("circle.ts", "export type { O } from \"./types\";"),
            ("back.ts", &format!("{INT}import type {{ O }} from \"./types\"; export interface P {{ x: O; y: int }}")),
            ("fake/proofonce.ts", "export type int = string;"),
        ]);
        // Nested types are only refused where they are read.
        let at = if name == "mutual" { "x.x.y" } else if name == "itself" { "x.ok" } else { "x" };
        refused(&dir, "./types", at, why);
        if types.contains("ok: int") {
            reads(&dir, "./types", "ok").unwrap();
        }
    }
    let dir = project("forms", &[("types.ts", &one)]);
    for import in ["import type O from \"./types\";", "import type * as O from \"./types\";"] {
        let d = parse(&dir, &format!("{import}\nfunction f(o: O): int {{ ensures(r => true); return 1; }}")).unwrap_err();
        assert!(d[0].msg.contains("not supported yet"), "{d:?}");
    }
}

/// Files with generated types can be large.
#[test]
fn large_files_of_types_are_no_problem() {
    let mut types = "export interface Line { price: number; count: number }\n".to_string();
    for i in 0..2000 {
        types += &format!("export interface T{i} {{ a: number; b: number }}\n");
    }
    let main = "import type { Line, T999 } from \"./types\";
export function f(l: Line, t: T999): number { return Math.max(l.count, t.b); }\n";
    let dir = project("large", &[("types.ts", &types), ("main.ts", main)]);
    let start = std::time::Instant::now();
    assert_eq!(run(&dir, &["add", "--int", "main.ts", "types.ts"]).0, 0);
    assert!(start.elapsed().as_secs() < 30, "{:?}", start.elapsed());
    let want = types
        .replace("price: number; count: number", "price: number; count: int")
        .replace("T999 { a: number; b: number }", "T999 { a: number; b: int }");
    assert_eq!(read(&dir, "types.ts"), format!("import type {{ int }} from \"./proofonce.ts\";\n\n{want}"));
}

/// `int` can come through a file of the project, as long as it is the real one.
#[test]
fn int_is_followed_to_the_library() {
    let dir = project("int", &[
        ("types.ts", "import type { int as Whole } from \"./common\"; export interface O { x: Whole }"),
        ("common.ts", "export type { int } from \"./proofonce.ts\";"),
    ]);
    reads(&dir, "./types", "x").unwrap();
}

/// Fixes and invariants are tried on a changed text, which has to find the same
/// types again.
#[test]
fn fixes_and_invariants_work_with_imported_types() {
    let dir = project("fix", &[("types.ts", &format!("{INT}export interface O {{ n: int; s: string }}"))]);
    let mut smt = Smt::new(None);
    let wrong = format!("{HEAD}import type {{ O }} from \"./types\";
function f(o: O): int {{
  requires(o.n >= 0 && o.n < 100);
  ensures(r => r === o.n + 1);
  return o.n - 1;
}}");
    let files = Files::around(&dir.join("main.ts"));
    let p = front::parse_at(&wrong, &files).unwrap();
    let report = verify(&p, 0, &mut smt);
    assert!(!repair(&wrong, &p, 0, &report, &mut smt).body.is_empty());
    let looping = format!("{HEAD}import type {{ O }} from \"./types\";
function f(o: O): int {{
  requires(o.n >= 0);
  ensures(r => r === o.n);
  let n = 0;
  for (let i = 0; i < o.n; i++) {{
    n += 1;
  }}
  return n;
}}");
    let p = front::parse_at(&looping, &files).unwrap();
    let edits = suggest(&looping, &p, 0, &mut smt);
    assert!(!edits.is_empty());
    assert!(verify(&p.parse_again(&apply(&looping, &edits)).unwrap(), 0, &mut smt).ok());
}

fn run(dir: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_proofonce"))
        .args(args)
        .current_dir(dir)
        .env("PROOFONCE_CACHE_DIR", dir.join("cache"))
        .output()
        .unwrap();
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(!err.contains("panicked"), "{err}");
    (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap())
}

/// Remembered proofs must not outlive the types they are about.
#[test]
fn a_changed_type_is_noticed() {
    let ty = |a: &str| format!("{INT}export interface O {{ a: {a}; b: boolean }}");
    let main = format!("{HEAD}import type {{ O }} from \"./types\";\nexport function f(o: O): int {{ requires(o.b); ensures(r => r === 1); return o.b ? 1 : 0; }}
export function g(o: O): int {{ ensures(r => r === o.a); return o.a; }}");
    let dir = project("changed", &[("types.ts", &ty("int")), ("main.ts", &main)]);
    assert_eq!(run(&dir, &["main.ts"]).0, 0);
    std::fs::write(dir.join("types.ts"), ty("number")).unwrap();
    let (code, text) = run(&dir, &["main.ts"]);
    assert_eq!(code, 2);
    assert!(text.contains("use `int` for the field `a` in types.ts"), "{text}");
    std::fs::write(dir.join("types.ts"), ty("int").replace("b: boolean", "b: { c: int }[]")).unwrap();
    assert_eq!(run(&dir, &["main.ts"]).0, 2);
}

const LINE: &str = "export interface Line { price: number; count: number; name: string; weight: number }
export interface Other { size: number }
";
const CART: &str = "import type { Line } from \"./model/types\";
export function total(line: Line): number { return line.price * line.count; }
export function heavy(line: Line): boolean { return line.weight > 10; }
export function name(line: Line): string { return line.name; }
";

fn read(dir: &Path, file: &str) -> String {
    std::fs::read_to_string(dir.join(file)).unwrap()
}

#[test]
fn only_named_files_are_changed() {
    let files = [("src/model/types.ts", LINE), ("src/cart.ts", CART), ("src/proofonce.ts", front::RUNTIME)];
    let dir = project("unnamed", &files);
    for args in [&["add", "src/cart.ts"][..], &["add", "--int", "src/cart.ts"]] {
        let (_, text) = run(&dir, args);
        assert!(text.contains(": proofonce add --int src/model/types.ts src/cart.ts\n"), "{text}");
        assert_eq!((read(&dir, "src/cart.ts"), read(&dir, "src/model/types.ts")), (CART.into(), LINE.into()));
    }
    let (_, text) = run(&dir, &["add", "--int", "--json", "src/cart.ts"]);
    let all: Value = serde_json::from_str(&text).unwrap();
    let added = &all["files"][0]["added"];
    assert_eq!(added["whole_numbers_unclear_in"], json!(["src/model/types.ts"]));
    assert_eq!(added["whole_numbers_unclear"], json!(["total", "heavy"]));
    // The copy of the library is one folder up from the types.
    assert_eq!(run(&dir, &["add", "--int", "src/model/types.ts", "src/cart.ts"]).0, 0);
    let types = read(&dir, "src/model/types.ts");
    assert!(types.starts_with("import type { int } from \"../proofonce.ts\";\n\n"), "{types}");
}

/// Without the library neither file may be written.
#[test]
fn writes_all_files_or_none() {
    let dir = project("no_library", &[("src/model/types.ts", LINE), ("src/cart.ts", CART)]);
    let (_, text) = run(&dir, &["add", "--int", "src/model/types.ts", "src/cart.ts"]);
    assert!(text.contains("total: left alone") && text.contains("package"), "{text}");
    assert_eq!((read(&dir, "src/cart.ts"), read(&dir, "src/model/types.ts")), (CART.into(), LINE.into()));
}

/// The command that is suggested, in any order and spelling.
#[test]
fn named_files_are_converted_together() {
    let library = ("src/proofonce.ts", front::RUNTIME);
    let other = ("src/model/proofonce.ts", front::RUNTIME);
    let mut results = vec![];
    for (i, args) in [
        &["src/model/types.ts", "src/cart.ts"][..],
        &["src/cart.ts", "src/model/types.ts"],
        &["./src/cart.ts", "src/../src/model/types.ts"],
    ].iter().enumerate() {
        let dir = project(&format!("named{i}"), &[("src/model/types.ts", LINE), ("src/cart.ts", CART), library, other]);
        let (code, text) = run(&dir, &[&["add", "--int"], *args].concat());
        assert_eq!(code, 0, "{text}");
        results.push((read(&dir, "src/cart.ts"), read(&dir, "src/model/types.ts")));
        // Both files are fine on their own afterwards.
        assert_eq!(run(&dir, &["src/cart.ts"]).0, 0);
        assert!(run(&dir, args).0 == 0);
    }
    assert_eq!(results[0], results[1]);
    assert_eq!(results[0], results[2]);
    let (cart, types) = &results[0];
    assert_eq!(*types, format!("import type {{ int }} from \"./proofonce.ts\";\n\n{}", LINE
        .replace("price: number; count: number", "price: int; count: int")
        .replace("weight: number", "weight: int")));
    assert!(cart.contains("requires(isInt(line.price * line.count));"), "{cart}");
}

/// A fraction in any named file counts, and in the file with the type.
#[test]
fn fractions_are_seen_in_every_named_file() {
    let sample = "export const sample = { weight: 1.5 };\n";
    let library = [("src/proofonce.ts", front::RUNTIME), ("src/model/proofonce.ts", front::RUNTIME)];
    for (name, types, using) in [
        ("by_use", LINE.to_string(), sample),
        ("by_type", format!("{LINE}{sample}"), ""),
    ] {
        let mut files = vec![("src/model/types.ts", types.as_str()), ("src/cart.ts", CART), ("src/use.ts", using)];
        files.extend(library);
        let dir = project(name, &files);
        run(&dir, &["add", "--int", "src/cart.ts", "src/model/types.ts", "src/use.ts"]);
        let (cart, types) = (read(&dir, "src/cart.ts"), read(&dir, "src/model/types.ts"));
        assert!(types.contains("price: int; count: int; name: string; weight: number"), "{types}");
        assert!(cart.contains("isInt(line.price") && !cart.contains("isInt(line.weight"), "{cart}");
        assert_eq!(read(&dir, "src/use.ts"), using);
    }
}

/// JSX is not verified, but a component can use the types.
#[test]
fn fractions_are_seen_in_jsx() {
    let library = [("src/proofonce.ts", front::RUNTIME), ("src/model/proofonce.ts", front::RUNTIME)];
    let named = ["add", "--int", "src/model/types.ts", "src/cart.ts", "src/App.tsx"];
    for (name, app) in [
        ("jsx_value", "export const App = () => <p title=\"x\">{show({ weight: 1.5 })}</p>;"),
        ("jsx_attribute", "export const App = () => <Line weight={1.5} />;"),
    ] {
        let mut files = vec![("src/model/types.ts", LINE), ("src/cart.ts", CART), ("src/App.tsx", app)];
        files.extend(library);
        let dir = project(name, &files);
        let (code, text) = run(&dir, &named);
        assert_eq!(code, 0, "{text}");
        assert!(read(&dir, "src/model/types.ts").contains("price: int; count: int; name: string; weight: number"));
    }
    // What cannot be searched must not pass for a file without fractions.
    for (name, app) in [("jsx_broken", Some("export const App = <p>;")), ("jsx_missing", None)] {
        let mut files = vec![("src/model/types.ts", LINE), ("src/cart.ts", CART)];
        files.extend(app.map(|a| ("src/App.tsx", a)));
        files.extend(library);
        let dir = project(name, &files);
        let (code, text) = run(&dir, &named);
        assert_eq!(code, 2);
        assert!(text.contains("src/App.tsx cannot be searched for fractions"), "{text}");
        assert_eq!((read(&dir, "src/cart.ts"), read(&dir, "src/model/types.ts")), (CART.into(), LINE.into()));
    }
}

/// The printed command is meant to be copied into a shell.
#[test]
fn no_command_is_made_of_odd_file_names() {
    let cart = CART.replace("./model/types", "./a $(b)/types");
    let dir = project("odd names", &[("a $(b)/types.ts", LINE), ("my cart.ts", &cart)]);
    let library = [("a $(b)/proofonce.ts", front::RUNTIME)];
    std::fs::write(dir.join(library[0].0), library[0].1).unwrap();
    let (_, text) = run(&dir, &["add", "my cart.ts"]);
    assert!(text.contains("use `proofonce add --int` with \"a $(b)/types.ts\", \"my cart.ts\"\n"), "{text}");
    assert!(text.contains("is not noticed, and will throw"), "{text}");
}

#[test]
fn fix_works_with_imported_types() {
    let main = format!("{HEAD}import type {{ O }} from \"./types\";
export function f(o: O): int {{
  requires(o.n >= 0 && o.n < 100);
  ensures(r => r === o.n + 1);
  return o.n - 1;
}}
export function g(o: O): int {{
  requires(o.n >= 0);
  ensures(r => r === o.n);
  let n = 0;
  for (let i = 0; i < o.n; i++) {{
    n += 1;
  }}
  return n;
}}
");
    let dir = project("fix_command", &[("types.ts", &format!("{INT}export interface O {{ n: int }}")), ("main.ts", &main)]);
    let (_, text) = run(&dir, &["--fix", "main.ts"]);
    let fixed = read(&dir, "main.ts");
    assert!(fixed.contains("return o.n + 1;") && fixed.contains("invariant("), "{text}");
    assert_eq!(run(&dir, &["main.ts"]).0, 0);
}

/// The files between a fraction and a function are looked at as well.
#[test]
fn fractions_are_followed_through_files() {
    let names = ["src/clamp.ts", "src/a.ts", "src/b.ts", "src/c.ts"];
    let function = "function clamp01(value: number): number { return Math.max(0, Math.min(1, value)); }\n";
    let direct = format!("export {function}");
    let through = "import { clamp01 } from \"./clamp\"; export function g(x: number) { return clamp01(x); }";
    let call = "import { clamp01 } from \"./clamp\"; export const f = (n: number) => clamp01(n / 100);";
    let mut wrong = vec![];
    for (i, (clamp, rest, whole)) in [
        // However it is exported.
        (format!("{function}export {{ clamp01 }};\n"), ["", "", call], false),
        (format!("{function}export {{ clamp01 as limit }};\n"), ["", "", "import { limit } from \"./clamp\"; limit(0.5);"], false),
        (format!("{function}export default clamp01;\n"), ["", "", "import clamp01 from \"./clamp\"; clamp01(0.5);"], false),
        // In more than one step, whatever the order of the files.
        (direct.clone(), [through, "", "import { g } from \"./a\"; g(1 / 3);"], false),
        (direct.clone(), ["import { g } from \"./c\"; g(1 / 3);", "", through], false),
        (direct.clone(), [through, "import { g } from \"./a\"; export const h = (y: number) => g(y);", "import { h } from \"./b\"; h(0.1);"], false),
        (direct.clone(), ["export { clamp01 as limit } from \"./clamp\";", "", "import { limit } from \"./a\"; limit(0.5);"], false),
        // What an imported function gives back is known if its file is.
        (direct.clone(), ["export const toOne = (v: number) => Math.round(v * 10) / 10;", "", "import { clamp01 } from \"./clamp\"; import { toOne } from \"./a\"; clamp01(toOne(3));"], false),
        (direct.clone(), ["export const half = (v: number) => v / 2;", "export { half as part } from \"./a\";", "import { clamp01 } from \"./clamp\"; import { part } from \"./b\"; clamp01(part(3));"], false),
        (direct.clone(), ["export const toOne = (v: number) => Math.round(v);", "", "import { clamp01 } from \"./clamp\"; import { toOne } from \"./a\"; clamp01(toOne(3 / 7));"], true),
        (direct.clone(), [through, "", "import { g } from \"./a\"; g(3);"], true),
        // An unrelated function with the same name says nothing about it.
        (direct.clone(), ["export const roundTo = (v: number) => Math.round(v);", "", "import { clamp01 } from \"./clamp\"; import { roundTo } from \"rounding\"; clamp01(roundTo(3 / 7));"], false),
        (direct.clone(), ["export const roundTo = (v: number) => Math.round(v);", "export { roundTo } from \"rounding\";", "import { clamp01 } from \"./clamp\"; import { roundTo } from \"./b\"; clamp01(roundTo(3 / 7));"], false),
        // Its body is not here, or is not looked at.
        (direct.clone(), ["export declare function toOne(v: number): number;", "", "import { clamp01 } from \"./clamp\"; import { toOne } from \"./a\"; clamp01(toOne(3 / 7));"], false),
        (direct.clone(), ["import { rounder } from \"rounding\"; export const toOne = rounder(1);", "", "import { clamp01 } from \"./clamp\"; import { toOne } from \"./a\"; clamp01(toOne(3 / 7));"], false),
        // Constants.
        (direct.clone(), ["export const RATE = 0.5;", "", "import { clamp01 } from \"./clamp\"; import { RATE as r } from \"./a\"; clamp01(r);"], false),
        (direct.clone(), ["const RATE = 1 / 3; export { RATE as SHARE };", "export { SHARE as PART } from \"./a\";", "import { clamp01 } from \"./clamp\"; import { PART } from \"./b\"; clamp01(PART * 2);"], false),
        (direct.clone(), ["export const RATE = 0.5;", "", "import { clamp01 } from \"./clamp\"; import * as a from \"./a\"; clamp01(a.RATE);"], false),
        (direct.clone(), ["export default 0.5;", "", "import { clamp01 } from \"./clamp\"; import rate from \"./a\"; clamp01(rate);"], false),
        (direct.clone(), ["export const RATE = 5;", "", "import { clamp01 } from \"./clamp\"; import { RATE } from \"./a\"; clamp01(RATE);"], true),
        (direct.clone(), ["export const RATE = 0.5;", "", "import { clamp01 } from \"./clamp\"; import { RATE } from \"./a\"; export const f = (RATE: number) => clamp01(RATE);"], true),
        (direct.clone(), ["export enum Share { Half = 0.5 }", "", "import { clamp01 } from \"./clamp\"; import { Share } from \"./a\"; clamp01(Share.Half);"], false),
        // Results of functions of a namespace.
        (direct.clone(), ["export const half = (v: number) => v / 2;", "", "import { clamp01 } from \"./clamp\"; import * as a from \"./a\"; clamp01(a.half(3));"], false),
        (direct.clone(), ["", "", "import { clamp01 } from \"./clamp\"; import * as a from \"rounding\"; clamp01(a.toOne(3 / 7));"], false),
        (direct.clone(), ["export const toOne = (v: number) => Math.round(v);", "", "import { clamp01 } from \"./clamp\"; import * as a from \"./a\"; clamp01(a.toOne(3 / 7));"], true),
        // A default export has any name where it is imported.
        (format!("export default {function}"), ["", "", "import limit from \"./clamp\"; limit(0.5);"], false),
        (format!("{function}export default clamp01;\n"), ["", "", "import limit from \"./clamp.js\"; limit(0.5);"], false),
        (format!("{function}export {{ clamp01 as default }};\n"), ["", "", "import { default as limit } from \"./clamp\"; limit(0.5);"], false),
        (format!("export default {function}"), ["export { default as limit } from \"./clamp\";", "", "import { limit } from \"./a\"; limit(0.5);"], false),
        (format!("export default {function}"), ["export { default } from \"./clamp\";", "", "import limit from \"./a\"; limit(0.5);"], false),
        (format!("export default {function}"), ["", "", "import * as c from \"./clamp\"; c.default(0.5);"], false),
        (format!("export default {function}"), ["", "", "import limit from \"@/clamp\"; limit(0.5);"], false),
        (direct.clone(), ["export default (v: number) => v / 2;", "", "import { clamp01 } from \"./clamp\"; import half from \"./a\"; clamp01(half(3));"], false),
        (direct.clone(), ["export default function (v: number) { return v / 2; }", "", "import { clamp01 } from \"./clamp\"; import half from \"./a\"; clamp01(half(3));"], false),
        (direct.clone(), ["import { clamp01 } from \"./clamp\"; export default (v: number) => clamp01(v);", "", "import limit from \"./a\"; limit(0.5);"], false),
        (format!("export default {function}"), ["export default (v: number) => v;", "", "import other from \"./a\"; other(0.5);"], true),
        // Handed on in two statements.
        (direct.clone(), ["export const half = (v: number) => v / 2;", "import { half } from \"./a\"; export { half as part };", "import { clamp01 } from \"./clamp\"; import { part } from \"./b\"; clamp01(part(3));"], false),
        (direct.clone(), ["export { limit }; import { clamp01 as limit } from \"./clamp\";", "", "import { limit } from \"./a\"; limit(0.5);"], false),
        (direct.clone(), ["import { clamp01 } from \"./clamp\"; export default clamp01;", "", "import limit from \"./a\"; limit(0.5);"], false),
        // Optional chains.
        (direct.clone(), ["", "", "import { clamp01 } from \"./clamp\"; const o: any = { ratio: 0.5 }; clamp01(o?.ratio ?? 0);"], false),
        (direct.clone(), ["", "", "import { clamp01 } from \"./clamp\"; const half = (v: number) => v / 2; clamp01(half?.(3));"], false),
    ].into_iter().enumerate() {
        let mut files = vec![("src/clamp.ts", clamp.as_str()), ("src/proofonce.ts", front::RUNTIME)];
        files.extend(names[1..].iter().copied().zip(rest));
        let dir = project(&format!("through{i}"), &files);
        let (_, text) = run(&dir, &[&["add", "--int"][..], &names].concat());
        if read(&dir, "src/clamp.ts").contains("clamp01(value: int): int") != whole {
            wrong.push(format!("{i} {rest:?}\n{text}"));
        }
    }
    assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n"));
}

/// An editor can hold a newer text than the disk.
#[test]
fn fractions_in_the_given_text_count_for_imported_types() {
    let types = "export interface Item { price: number }\n";
    let main = "import type { Item } from \"./types\";\nexport function price(item: Item): number { return Math.max(item.price, 0); }\n";
    let dir = project("unsaved", &[("types.ts", types), ("main.ts", main), ("proofonce.ts", front::RUNTIME)]);
    let named = [dir.join("main.ts"), dir.join("types.ts")];
    for (extra, converted) in [("", 1), ("export const sample: Item = { price: 0.5 };\n", 0)] {
        let options = add::Options { int: true, library: "./proofonce.ts", path: Some(&named[0]), named: &named };
        let out = add::add(&format!("{main}{extra}"), options, &mut Smt::new(None)).unwrap();
        assert_eq!(out.others.len(), converted, "{extra}{out:?}");
    }
}

/// The other file can take types from this one, whose new text counts.
#[test]
fn files_that_import_each_other_work() {
    let dir = project("each_other", &[
        ("a.ts", "import type { B } from \"./b\";\nexport interface A { n: number }\nexport function f(b: B): number { return Math.max(b.a.n, b.m); }\n"),
        ("b.ts", "import type { A } from \"./a\";\nexport interface B { a: A; m: number; spare: number }\n"),
    ]);
    let (code, text) = run(&dir, &["add", "--int", "a.ts", "b.ts"]);
    assert_eq!(code, 0, "{text}");
    assert!(read(&dir, "a.ts").contains("interface A { n: int }"), "{text}");
    assert!(read(&dir, "b.ts").contains("{ a: A; m: int; spare: number }"), "{text}");
}

/// Found in real projects: the callers show that the numbers are not whole.
#[test]
fn calls_with_computed_fractions_are_noticed() {
    let clamp = "export function clamp01(value: number): number { return Math.max(0, Math.min(1, value)); }
export function twice(n: number): number { return Math.max(n, n + n); }
";
    let named = ["add", "--int", "src/clamp.ts", "src/use.ts"];
    for (i, using) in [
        "import { clamp01 } from \"./clamp\"; export const f = (n: { value: number }) => clamp01(n.value / 100);",
        "import { clamp01 as c } from \"./clamp\"; export const f = (n: number) => c(Math.abs(n / 100));",
        "import * as u from \"./clamp\"; export const f = (n: number) => u.clamp01(n * 0.5);",
        "import { clamp01 } from \"./clamp\"; export function f(n: number) { const share = n / 3; const rest = 1 - share; return clamp01(rest); }",
        "import { clamp01 } from \"./clamp\"; export function f(n: number) { let x = 0; x = n / 3; return clamp01(x); }",
        "import { clamp01 } from \"./clamp\"; export const f = () => clamp01(Math.random());",
        "import { clamp01 } from \"./clamp\"; export const f = (n?: number) => clamp01(n ?? 0.5);",
        "import { clamp01 } from \"./clamp\"; const o = { ratio: 1 / 3 }; export const f = () => clamp01(o.ratio);",
        "import { clamp01 } from \"./clamp\"; function mix(amount: number) { return clamp01(amount); } mix(0.5);",
        "import { clamp01 } from \"./clamp\"; import { limit } from \"./limit\"; export const f = (n = 0.5) => clamp01(limit(n));",
        // The name proves nothing: this one can round to one decimal.
        "import { clamp01 } from \"./clamp\"; import { roundTo } from \"./limit\"; export const f = (n: number) => clamp01(roundTo(n / 100));",
        "import { clamp01 } from \"./clamp\"; class C { constructor(a: number) { clamp01(a); } } new C(1 / 3);",
        "import { clamp01 } from \"./clamp\"; const { a: { ratio = 0.5 } } = {} as any; export const f = () => clamp01(ratio);",
        "import { clamp01 } from \"./clamp\"; function half(n: number) { return n / 2; } export const f = (n: number) => clamp01(half(n));",
    ].into_iter().enumerate() {
        let dir = project(&format!("computed{i}"), &[("src/clamp.ts", clamp), ("src/use.ts", using), ("src/proofonce.ts", front::RUNTIME)]);
        let (_, text) = run(&dir, &named);
        assert!(text.contains("clamp01: left alone, ") && text.contains("which may not be whole"), "{using}\n{text}");
        let now = read(&dir, "src/clamp.ts");
        assert!(now.contains("clamp01(value: number): number {") && now.contains("twice(n: int): int {"), "{now}");
    }
    // Rounded values, and functions that only have the same name, say nothing.
    for (i, using) in [
        "import { clamp01 } from \"./clamp\"; export const f = (n: number) => clamp01(Math.round(n / 100)) + clamp01(Math.floor(n * 1.5));",
        "import { clamp01 } from \"./clamp\"; export function a(n: number) { const x = n / 2; return x; } export function b(x: number) { return clamp01(x); }",
        "import { clamp01 } from \"./clamp\"; export const f = (n: number) => clamp01(n > 0.5 ? 1 : 0) + clamp01((n / 2) | 0) + clamp01(10 / 2);",
        "function clamp01(n: number) { return n; } export const f = (n: number) => clamp01(n / 100);",
        "import { clamp01 } from \"./clamp\"; export const f = (n: number) => clamp01(n) / 100;",
    ].into_iter().enumerate() {
        let dir = project(&format!("rounded{i}"), &[("src/clamp.ts", clamp), ("src/use.ts", using), ("src/proofonce.ts", front::RUNTIME)]);
        run(&dir, &named);
        assert!(read(&dir, "src/clamp.ts").contains("clamp01(value: int): int {"), "{using}");
    }
}

const TAX: &str = "import { type int, requires, ensures, idiv } from \"./proofonce.ts\";
import { FULL } from \"./base.ts\";
export const LIMIT = FULL * 10_000;
export interface Split { net: int; tax: int }
export type Kind = \"food\" | \"book\";
export function split(gross: int, rate: int = 7, kind: Kind = \"book\"): Split {
  requires(gross >= 0 && gross <= LIMIT && rate >= 0 && rate <= FULL);
  ensures(r => r.net + r.tax === gross && r.tax >= 0);
  ensures(r => kind !== \"food\" || r.tax === 0);
  const tax = kind === \"food\" ? 0 : part(gross, rate);
  return { net: gross - tax, tax };
}
function part(gross: int, rate: int): int {
  requires(gross >= 0 && gross <= LIMIT && rate >= 0 && rate <= FULL);
  ensures(r => r >= 0 && r <= gross);
  return idiv(gross * rate, FULL);
}
export function free(a: int): int { return a; }
export const wrapped = [split][0];
";

fn shop(name: &str, more: &[(&str, &str)]) -> PathBuf {
    let base = "export const FULL = 100; export let CHANGES = 5; export const HALF = 0.5;";
    let index = "export { split as divide, LIMIT, Split } from \"./tax\"; export * from \"./base\";";
    let mut files = vec![("tax.ts", TAX), ("base.ts", base), ("index.ts", index)];
    files.retain(|f| !more.iter().any(|m| m.0 == f.0));
    files.extend(more);
    project(&format!("shop_{name}"), &files)
}

fn why(r: Result<proofonce::ast::Program, Vec<Diag>>) -> String {
    r.expect_err("it is accepted").iter().map(|d| d.msg.clone()).collect::<Vec<_>>().join("; ")
}

#[test]
fn functions_of_other_files_can_be_called() {
    let dir = shop("calls", &[]);
    for (code, own) in [
        ("import { split } from \"./tax.ts\"; function f(a: int): int { requires(a >= 0 && a <= 100); ensures(r => r === a); const s = split(a); return s.net + s.tax; }", 1),
        ("import { split as cut, LIMIT } from \"./tax\"; function f(a: int): int { requires(a >= 0 && a <= LIMIT); ensures(r => r <= 1_000_000); return cut(a, 5, \"food\").net; }", 1),
        ("import { divide, FULL } from \".\"; const TWICE = FULL * 2; function f(a: int): int { requires(a >= 0 && a <= TWICE); ensures(r => r >= 0); return divide(a, FULL).tax; }", 1),
        // Its own functions come first, whatever they have in common.
        ("import { split } from \"./tax.ts\"; function part(a: int): int { requires(a === 1); ensures(r => r === 1); return a; } function f(a: int): int { requires(a === 1); ensures(r => r === 1); const s = split(part(a)); return s.net + s.tax; }", 2),
    ] {
        let p = parse(&dir, code).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
        assert_eq!(p.own, own);
        assert_eq!(p.funcs.len(), own + 2);
        for i in 0..p.funcs.len() {
            let r = verify(&p, i, &mut Smt::new(None));
            assert!(r.ok(), "{} {r:?}\n{code}", p.funcs[i].name);
            assert_eq!(p.funcs[i].source.is_some(), i >= own);
        }
    }
    // The caller has to meet the condition over there.
    let p = parse(&dir, "import { split } from \"./tax.ts\"; function f(a: int): int { ensures(r => true); return split(a).net; }").unwrap();
    assert!(!verify(&p, 0, &mut Smt::new(None)).ok());

    for (import, call, reason) in [
        ("import { free } from \"./tax\";", "free(a)", "has no contract in"),
        ("import { wrapped } from \"./tax\";", "wrapped(a).net", "not a contracted function"),
        ("import { none } from \"./tax\";", "none(a)", "does not export `none`"),
        ("import { part } from \"./tax\";", "part(a, 1)", "does not export `part`"),
        ("import { Split } from \"./tax\";", "Split(a)", "not a function or a constant"),
        ("import { split } from \"shop\";", "split(a).net", "imports from packages"),
        ("import { split } from \"./gone\";", "split(a).net", "was not found"),
        ("import split from \"./tax\";", "split(a).net", "not a contracted function"),
        ("import * as tax from \"./tax\";", "tax.split(a).net", "outside the verified subset"),
        ("import { CHANGES } from \"./base\";", "CHANGES", "if it is a `const`"),
        ("import { HALF } from \"./base\";", "HALF", "if it is a `const`"),
        ("import { split } from \"./tax\";", "split(a, 1, \"toy\").net", "a text that is not allowed"),
    ] {
        let code = format!("{import} function f(a: int): int {{ requires(a === 1); return {call}; }}");
        let got = why(parse(&dir, &code));
        assert!(got.contains(reason), "{code}\n{got}");
    }
    // A local name hides what is imported, which then does not matter.
    parse(&dir, "import { gone } from \"./gone\"; function f(gone: int): int { ensures(r => r === gone); return gone; }").unwrap();
}

#[test]
fn problems_in_other_files_are_not_overlooked() {
    let main = "import { split } from \"./tax.ts\"; export function f(a: int): int { requires(a === 1); ensures(r => r <= 1); return split(a).net; }";
    for (name, tax, reason) in [
        ("unsupported", TAX.replace("gross - tax, tax", "gross - tax / 1, tax"), "tax.ts:11: `/` may give"),
        ("syntax", TAX.replace("return a;", "return a"), ""),
        ("broken_syntax", TAX.replace("return a;", "return a +;"), "syntax error"),
        ("fake", TAX.replace("./proofonce.ts", "./fake/proofonce.ts"), "differs from the runtime"),
        ("back", TAX.replace("export const wrapped = [split][0];", "import { f } from \"./main\"; export function g(a: int): int { requires(a === 1); return f(a); }"), "which is not supported yet"),
        ("itself", TAX.replace("return idiv(gross * rate, FULL);", "return split(gross, rate).tax;"), "recursion"),
    ] {
        let dir = shop(name, &[("tax.ts", &tax), ("fake/proofonce.ts", "export type int = number; export const idiv = (a: int, b: int) => 0; export function requires() {} export function ensures() {}"), ("main.ts", &format!("{HEAD}{}", main))]);
        match parse(&dir, main) {
            Ok(_) => assert_eq!(reason, "", "{name} is accepted"),
            Err(d) => assert!(!reason.is_empty() && d[0].msg.contains(reason), "{name}: {d:?}"),
        }
    }
    // Constants that need each other have no value when they are read.
    let dir = shop("circle", &[("one.ts", "import { B } from \"./two\"; export const A = B + 1;"), ("two.ts", "import { A } from \"./one\"; export const B = A + 1;")]);
    assert!(why(parse(&dir, "import { A } from \"./one\"; function f(a: int): int { requires(a > 0); return A; }")).contains("if it is a `const`"));
}

/// The command must not call something proved that rests on a wrong function.
#[test]
fn called_functions_are_proved_too() {
    let main = format!("{HEAD}import {{ split }} from \"./tax.ts\";\nexport function f(a: int): int {{\n  requires(a >= 0 && a <= 100);\n  ensures(r => r === a);\n  const s = split(a);\n  return s.net + s.tax;\n}}\n");
    let run = |dir: &Path, args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_proofonce")).current_dir(dir).args(args).args(["--no-cache"]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap())
    };
    let dir = shop("proved_too", &[("main.ts", &main)]);
    let (code, text) = run(&dir, &["main.ts"]);
    assert!(code == Some(0) && text.contains("✓ split in tax.ts") && text.contains("✓ part in tax.ts"), "{text}");

    let wrong = TAX.replace("net: gross - tax, tax", "net: gross, tax");
    let dir = shop("proved_not", &[("main.ts", &main), ("tax.ts", &wrong)]);
    let (code, text) = run(&dir, &["--fix", "main.ts"]);
    assert!(code == Some(1) && text.contains("✗ split in tax.ts") && text.contains("f only holds once `split` does"), "{text}");
    assert_eq!(read(&dir, "tax.ts"), wrong);
    let (code, text) = run(&dir, &["--json", "main.ts"]);
    let all: Value = serde_json::from_str(&text).unwrap();
    assert_eq!((code, &all["files"][0]["status"]), (Some(1), &json!("not_proved")));
    let called = &all["files"][0]["called_in_other_files"];
    assert!(called.as_array().unwrap().contains(&json!({ "name": "split", "path": "tax.ts", "status": "not_proved" })), "{called}");
    assert_eq!(all["files"][0]["functions"][0]["only_holds_once_proved"], json!(["split"]));

    // The condition that is broken is shown as it is written over there.
    let dir = shop("condition", &[("main.ts", &main.replace("a >= 0 && ", ""))]);
    assert!(run(&dir, &["main.ts", "--no-repair"]).1.contains("`split` requires `gross >= 0 && gross <= LIMIT"), "wrong text");

    // `add` takes the condition from the other file.
    let bare = "import { type int } from \"./proofonce.ts\";\nimport { split } from \"./tax.ts\";\nexport function f(a: int): int {\n  return split(a, 5).net;\n}\n";
    let dir = shop("add_calls", &[("main.ts", bare)]);
    let (code, text) = run(&dir, &["add", "main.ts"]);
    assert_eq!(code, Some(0), "{text}");
    assert!(read(&dir, "main.ts").contains("requires(a >= 0"), "{}", read(&dir, "main.ts"));
}

/// What is read has to be what runs.
#[test]
fn values_come_from_the_file_that_runs() {
    let main = |from: &str| format!("import {{ N }} from \"{from}\"; function f(a: int): int {{ requires(a > 0); return N; }}");
    let dir = project("runs", &[
        ("ta%78.ts", "export const N = 1;"),
        ("tax.ts", "export const N = 2;"),
        ("only.d.ts", "export const N = 1;"),
        ("only.js", "export const N = 2;"),
        ("through.ts", "export { N } from \"./only.js\";"),
        ("odd.ts", "export * from \"./ta%78.ts\";"),
        ("named.d.ts", "export { N } from \"./tax\";"),
        ("star.d.ts", "export * from \"./tax\";"),
        ("again.d.ts", "import { N } from \"./tax\"; export { N };"),
        ("hop.ts", "export * from \"./star.js\";"),
    ]);
    parse(&dir, &main("./tax.ts")).unwrap();
    for (from, reason) in [
        ("./ta%78.ts", "plain path"),
        ("./odd.ts", "plain path"),
        ("./only.js", "only.d.ts only describes"),
        ("./only", "only.d.ts only describes"),
        ("./through", "only.d.ts only describes"),
        // What stands in between runs as well.
        ("./named.js", "named.d.ts only describes"),
        ("./star.js", "star.d.ts only describes"),
        ("./again.js", "again.d.ts only describes"),
        ("./hop", "star.d.ts only describes"),
    ] {
        let got = why(parse(&dir, &main(from)));
        assert!(got.contains(reason), "{from}: {got}");
    }
    // The same for functions; types can still come from there.
    let dir = project("described", &[("tax.d.ts", TAX), ("tax.js", "export const split = () => 0;"), ("base.ts", "export const FULL = 100;")]);
    let got = why(parse(&dir, "import { split } from \"./tax.js\"; function f(a: int): int { requires(a === 1); return split(a).net; }"));
    assert!(got.contains("tax.d.ts only describes"), "{got}");
    parse(&dir, "import type { Split } from \"./tax.js\"; function f(s: Split): int { ensures(r => r === s.net); return s.net; }").unwrap();
}

/// Node looks for imports next to the real file, not next to a link to it.
#[cfg(unix)]
#[test]
fn links_do_not_lead_to_another_file() {
    let dir = project("links", &[("real/main.ts", ""), ("real/n.ts", "export const N = 2;"), ("n.ts", "export const N = 1;")]);
    std::os::unix::fs::symlink(dir.join("real/main.ts"), dir.join("main.ts")).unwrap();
    let got = why(parse(&dir, "import { N } from \"./n.ts\"; function f(a: int): int { requires(a > 0); return N; }"));
    assert!(got.contains("a link"), "{got}");
}

#[test]
fn strict_looks_at_called_functions_as_well() {
    let main = format!("{HEAD}import {{ g }} from \"./g.ts\";\nexport function f(a: int): int {{\n  requires(a > 0 && a < 9);\n  ensures(r => r === a);\n  return a + g(a) * 0;\n}}\n");
    let g = |ensures: &str| format!("{HEAD}export function g(a: int): int {{\n  requires(a > 0 && a < 9);\n  {ensures}\n  return a + 1;\n}}\n");
    for (name, ensures, code) in [("strict_weak", "ensures(r => r >= 0);", 1), ("strict_fine", "ensures(r => r === a + 1);", 0)] {
        let dir = project(name, &[("main.ts", &main), ("g.ts", &g(ensures))]);
        let run = |args: &[&str]| {
            let out = Command::new(env!("CARGO_BIN_EXE_proofonce")).current_dir(&dir).args(args).output().unwrap();
            (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap())
        };
        assert_eq!(run(&["--no-cache", "main.ts"]).0, 0);
        let (got, text) = run(&["--no-cache", "--strict", "main.ts"]);
        assert_eq!(got, code, "{text}");
        assert_eq!(text.contains("too weak for --strict: g"), code == 1, "{text}");
        let json: Value = serde_json::from_str(&run(&["--no-cache", "--strict", "--json", "main.ts"]).1).unwrap();
        let status = if code == 1 { "too_weak" } else { "proved" };
        assert_eq!(json["files"][0]["called_in_other_files"][0]["status"], json!(status));
    }
}
