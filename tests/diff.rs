//! `proofonce diff`: a real repository, compared with one of its commits.

use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git").args(["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false"]).args(args).current_dir(dir).output().unwrap();
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

fn write(dir: &Path, files: &[(&str, &str)]) {
    for (path, text) in files {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

/// A repository with one commit of these files.
fn repository(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("diff").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    git(&dir, &["init", "-q"]);
    write(&dir, files);
    git(&dir, &["add", "-A"]);
    git(&dir, &["commit", "-q", "-m", "one"]);
    dir
}

fn run(dir: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_proofonce")).arg("diff").args(args).arg("--no-cache").current_dir(dir).output().unwrap();
    (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap())
}

fn json(dir: &Path, args: &[&str]) -> Value {
    let args: Vec<&str> = args.iter().copied().chain(["--json"]).collect();
    let (code, text) = run(dir, &args);
    let all: Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(all["exit_code"], code);
    all
}

/// `path name: status` for every function.
fn statuses(all: &Value) -> Vec<String> {
    let of = |f: &Value| f["functions"].as_array().unwrap().iter().map(|x| format!("{} {}: {}", f["path"], x["name"], x["status"]).replace('"', "")).collect::<Vec<_>>();
    all["files"].as_array().unwrap().iter().flat_map(of).collect()
}

fn users(all: &Value) -> Vec<String> {
    all["not_compared_but_use_what_changed"].as_array().unwrap().iter().map(|f| format!("{} {}", f["path"], f["functions"]).replace('"', "")).collect()
}

const PRICE: &str = "\
export interface Cart { total: number; member: boolean }
const LIMIT = 5000;
export function shipping(total: number): number { return total >= LIMIT ? 0 : 700; }
export function discount(total: number, percent: number): number { return total * percent; }
export const loud = async (n: number) => { return n; };
export function still(n: number): number { return n + 1; }
";

#[test]
fn only_functions_that_changed_are_compared() {
    let dir = repository("basics", &[("src/price.ts", PRICE)]);
    assert_eq!(run(&dir, &[]), (0, "no TypeScript function changed since HEAD (".to_string() + &run(&dir, &[]).1.split('(').nth(1).unwrap()));
    let new = PRICE
        .replace("return total >= LIMIT ? 0 : 700;", "if (total < LIMIT) return 700; return 0;")
        .replace("total * percent", "total * percent + 1")
        .replace("{ return n; }", "{ return n + 1; }")
        .replace("return n + 1; }\n", "/* the next one */\n  return n + 1;\n}\n");
    write(&dir, &[("src/price.ts", &new.replace('\n', "\r\n"))]);
    let all = json(&dir, &[]);
    assert_eq!(statuses(&all), ["src/price.ts shipping: same", "src/price.ts discount: different", "src/price.ts loud: different"]);
    assert_eq!((all["exit_code"].as_i64(), users(&all).len()), (Some(1), 0));
    // From a folder inside, and against the commit by its id.
    let id = all["since"]["id"].as_str().unwrap();
    assert_eq!(statuses(&json(&dir.join("src"), &[&id[..12]])), statuses(&all));
    let (code, text) = run(&dir, &[]);
    assert_eq!(code, 1);
    for part in ["✓ shipping: the same for every input", "✗ discount: not the same", "✗ loud: not the same", "seen in 1000 of 1000 trial runs", "functions: 2 not the same, 1 proved to be the same"] {
        assert!(text.contains(part), "{part}\n{text}");
    }
    assert!(!text.contains("still"), "{text}");
}

#[test]
fn functions_that_use_a_change_are_looked_at() {
    let dir = repository("users", &[
        ("a.ts", "const RATE = 3;\nexport function fee(n: number): number { return n * RATE; }\nexport function both(n: number): number { return fee(n) + 1; }\nexport function none(n: number): number { return n; }\n"),
        ("b.ts", "export { fee as cost } from \"./a\";\n"),
        ("c.ts", "import { cost } from \"./b\";\nimport { none } from \"./a.js\";\nexport async function pay(n: number) { return fetch(String(cost(n))); }\nexport async function other(n: number) { return fetch(String(none(n))); }\nexport const later = (n: number) => pay(n);\n"),
        ("c.test.ts", "import { cost } from \"./b\";\nexport function check() { return cost(1); }\n"),
    ]);
    let a = std::fs::read_to_string(dir.join("a.ts")).unwrap();
    write(&dir, &[("a.ts", &a.replace("RATE = 3", "RATE = 4"))]);
    let all = json(&dir, &[]);
    assert_eq!(statuses(&all), ["a.ts fee: different", "a.ts both: different"]);
    assert_eq!(all["files"][0]["changed_as_well"], serde_json::json!(["RATE"]));
    assert_eq!(users(&all), ["c.ts [later,pay]"]);
    // A helper that does the same concerns nobody.
    write(&dir, &[("a.ts", &a.replace("n * RATE", "RATE * n"))]);
    let all = json(&dir, &["--strict"]);
    assert_eq!(statuses(&all), ["a.ts fee: same"]);
    assert_eq!((users(&all).len(), all["exit_code"].as_i64()), (0, Some(0)));
}

#[test]
fn a_constant_of_another_file_counts() {
    let dir = repository("constants", &[
        ("limits.ts", "export const FREE = 5000;\nexport type Kind = \"a\" | \"b\";\n"),
        ("use.ts", "import { FREE, type Kind } from \"./limits\";\nexport function open(n: number): boolean { return n >= FREE; }\nexport function kind(k: Kind): number { return k === \"a\" ? 1 : 2; }\n"),
    ]);
    write(&dir, &[("limits.ts", "export const FREE = 6000;\nexport type Kind = \"a\" | \"b\" | \"c\";\n")]);
    let all = json(&dir, &[]);
    // The types do nothing when the code runs.
    assert_eq!(statuses(&all), ["use.ts open: different"], "{all:#}");
    assert!(users(&all).is_empty());
}

#[test]
fn moved_new_and_removed() {
    let dir = repository("moved", &[
        ("src/math.ts", "export function one(n: number): number { return n + 1; }\nexport function two(n: number): number { return n + 2; }\nexport function same(first: number, second: number, third: number): number { return first + second + third; }\nexport function three(n: number): number { return n + 3; }\n"),
        ("src/old.ts", "export function six(): number { return 6; }\n"),
        ("src/main.ts", "import { one } from \"./math\";\nexport async function go(n: number) { return one(n); }\n"),
    ]);
    git(&dir, &["mv", "src/math.ts", "src/sums.ts"]);
    std::fs::remove_file(dir.join("src/old.ts")).unwrap();
    write(&dir, &[
        ("src/sums.ts", "export function one(n: number): number { return 1 + n; }\nexport function two(n: number): number { return n + 2; }\nexport function same(first: number, second: number, third: number): number { return first + second + third; }\nexport function four(n: number): number { return n + 4; }\n"),
        ("src/main.ts", "import { one } from \"./sums\";\nexport async function go(n: number) { return one(n); }\n"),
        ("src/fresh.ts", "export function five(): number { return 5; }\n"),
    ]);
    let all = json(&dir, &[]);
    assert_eq!(statuses(&all), ["src/sums.ts one: same"], "{all:#}");
    let f = &all["files"][0];
    assert_eq!((&f["was"], &f["removed"], &f["new"]), (&"src/math.ts".into(), &serde_json::json!(["three"]), &serde_json::json!(["four"])));
    assert_eq!(all["removed_files"], serde_json::json!(["src/old.ts"]));
    assert!(users(&all).is_empty(), "{all:#}");
}

#[test]
fn what_cannot_be_read_is_said() {
    let dir = repository("unreadable", &[
        ("view.tsx", "export function View(p: { n: number }) { return <b>{p.n}</b>; }\nexport function twice(n: number): number { return n * 2; }\n"),
        ("bad.ts", "export function f(): number { return 1; }\n"),
    ]);
    write(&dir, &[
        ("view.tsx", "export function View(p: { n: number }) { return <i>{p.n}</i>; }\nexport function twice(n: number): number { return n * 2; }\n"),
        ("bad.ts", "export function f(): number { return\n"),
    ]);
    let all = json(&dir, &[]);
    assert_eq!(all["files"][0]["error"], "now it has a syntax error");
    assert_eq!(statuses(&all), ["view.tsx View: not_compared"]);
    assert_eq!((all["exit_code"].as_i64(), json(&dir, &["--strict"])["exit_code"].as_i64()), (Some(0), Some(1)));
    // Nothing that looks like an option gets to git.
    assert_eq!(run(&dir, &["--output=x"]).0, 2);
    let (code, text) = run(&dir, &["nothing-like-this"]);
    assert_eq!((code, text.trim()), (2, "! git knows no commit `nothing-like-this`"));
}

#[test]
fn other_ways_to_something_else_count() {
    let dir = repository("ways", &[
        ("a.ts", "export function one(n: number): number { return n + 1; }\nexport function two(n: number): number { return n + 2; }\nexport { one as pick };\nexport default one;\n"),
        ("b.ts", "export * from \"./a\";\n"),
        ("c.ts", "import { pick } from \"./b\";\nimport first from \"./a\";\nexport async function chosen(n: number) { return pick(n); }\nexport async function main(n: number) { return first(n); }\n"),
        ("d.ts", "export async function whole(n: number) { return parseInt(String(n)); }\nexport const plain = async (n: number) => n;\n"),
    ]);
    let read = |p: &str| std::fs::read_to_string(dir.join(p)).unwrap();
    write(&dir, &[
        ("a.ts", &read("a.ts").replace("one as pick", "two as pick").replace("default one", "default two")),
        ("d.ts", &(read("d.ts") + "function parseInt(s: string): number { return s.length; }\n")),
    ]);
    let all = json(&dir, &["--strict"]);
    assert_eq!(statuses(&all), ["c.ts chosen: different", "c.ts main: different", "d.ts whole: different"], "{all:#}");
    assert_eq!(all["files"][0]["changed_as_well"], serde_json::json!(["export default", "export pick"]));
    assert_eq!(all["exit_code"], 1);
}

#[test]
fn strict_wants_everything_to_be_known() {
    let dir = repository("strict", &[
        ("a.ts", "export function f(a: number, b: number): number { return Math.floor(a / b); }\nexport async function g(a: number) { return fetch(String(f(a, a))); }\n"),
        ("b.ts", "export class Box { size = 1; }\n"),
        ("c.ts", "export const NAME = 1;\n"),
    ]);
    let codes = || [json(&dir, &[])["exit_code"].as_i64().unwrap(), json(&dir, &["--strict"])["exit_code"].as_i64().unwrap()];
    assert_eq!(codes(), [0, 0]);
    // The same, but not for a division by zero.
    write(&dir, &[("a.ts", "export function f(a: number, b: number): number { const c = b; return Math.floor(a / c); }\nexport async function g(a: number) { return fetch(String(f(a, a))); }\n")]);
    assert_eq!(codes(), [0, 1]);
    assert_eq!(users(&json(&dir, &[])), ["a.ts [g]"]);
    git(&dir, &["checkout", "-q", "."]);
    write(&dir, &[("b.ts", "export class Box { size = 2; }\n")]);
    assert_eq!(codes(), [0, 1]);
    git(&dir, &["checkout", "-q", "."]);
    std::fs::write(dir.join("c.ts"), [0xff, 0xfe, b'x']).unwrap();
    assert_eq!(codes(), [0, 1]);
    assert_eq!(json(&dir, &[])["files"][0]["error"], "it is not written in UTF-8");
    std::fs::remove_file(dir.join("c.ts")).unwrap();
    assert_eq!(codes(), [0, 1]);
}

#[test]
fn a_file_that_takes_the_place_of_another_counts() {
    let dir = repository("places", &[
        ("a/index.ts", "export function f(n: number): number { return n; }\n"),
        ("b.ts", "import { f } from \"./a\";\nexport function g(n: number): number { return f(n); }\n"),
        ("help.test.ts", "export const SIZE = 1;\n"),
        ("c.ts", "import { SIZE } from \"./help.test\";\nexport async function h() { return fetch(String(SIZE)); }\n"),
    ]);
    write(&dir, &[("a.ts", "export function f(n: number): number { return n + 1; }\n")]);
    assert_eq!(statuses(&json(&dir, &[])), ["b.ts g: different"]);
    std::fs::remove_file(dir.join("a.ts")).unwrap();
    // Nobody asks about tests, but other files may use them.
    write(&dir, &[("help.test.ts", "export const SIZE = 2;\n")]);
    let all = json(&dir, &[]);
    assert_eq!((statuses(&all).len(), users(&all)), (0, vec!["c.ts [h]".to_string()]));
}

/// What `diff` says about functions of one file that cannot be proved.
fn tried(name: &str, old: &str, new: &str) -> Vec<String> {
    let dir = repository(name, &[("a.ts", old)]);
    write(&dir, &[("a.ts", new)]);
    let all = json(&dir, &[]);
    let of = |f: &Value| {
        let text = |v: &Value| v["code"].as_str().unwrap_or_default().to_string();
        let more = match f["status"].as_str().unwrap() {
            "different" => format!(" {} -> {} / {}", text(&f["arguments"]), text(&f["before"]), text(&f["now"])),
            "not_compared" => format!(" {}", f["reason"].as_str().unwrap()),
            _ => String::new(),
        };
        format!("{} {}{more}", f["name"].as_str().unwrap(), f["status"].as_str().unwrap())
    };
    all["files"][0]["functions"].as_array().unwrap().iter().map(of).collect()
}

#[test]
fn what_cannot_be_proved_is_run() {
    let old = "\
enum Level { Low, High = 5, Name = \"n\" }
type Kind = keyof typeof SIZES;
const SIZES = { small: 1, large: 2 } as const;
let made = 0;
function helper<T>(xs: T[]): T[] { return [...xs].reverse(); }
export function last<T>(xs: T[]): T | undefined { return helper(xs)[0]; }
export async function twice(n: number): Promise<number> { return n * 2; }
export const level = (l: Level): string => Level[Level.High] + String(l === Level.High);
export function size(k: Kind): string { return `${SIZES[k]}`.padStart(3, \"0\"); }
export function change(o: { a?: Date; m: Map<string, number> }): void { o.m.set(\"x\", 1); }
export function each(xs: string[], f: (s: string) => boolean): void { xs.forEach(x => { f(x); }); }
export function count(): number { made += 1; return made; }
export function sum(a: number, b: number, c: number): number { return [a, b, c].reduce((x, y) => x + y, 0); }
";
    let new = old
        .replace("helper(xs)[0]", "helper(xs)[1]")
        .replace("return n * 2", "return n * 2 + 1")
        .replace("l === Level.High", "l !== Level.High")
        .replace("padStart(3", "padStart(4")
        .replace("set(\"x\", 1)", "set(\"x\", 2)")
        .replace("f(x); }", "f(x + \"!\"); }")
        .replace("made += 1; return made", "made += 1; return made - 0")
        .replace("[a, b, c]", "[c, b, a]");
    let all = tried("run", old, &new);
    let starts = ["last different ", "twice different ", "level different l = ", "size different k = \"", "change different ", "each different ", "count no_difference_seen", "sum "];
    assert_eq!(all.len(), starts.len(), "{all:#?}");
    for (found, start) in all.iter().zip(starts) {
        assert!(found.starts_with(start), "{start}: {all:#?}");
    }
    assert!(all[1].contains("a promise of "), "{}", all[1]);
    assert!(all[3].ends_with("\"001\" / \"0001\"") || all[3].ends_with("\"002\" / \"0002\""), "{}", all[3]);
    assert!(all[4].contains("the arguments are"), "{}", all[4]);
    assert!(all[5].contains("it calls the function with"), "{}", all[5]);
    // Another order of additions rounds in another way, which is no difference.
    assert!(!all[7].contains("different"), "{}", all[7]);
}

/// `node:vm` alone would let these out.
#[test]
fn nothing_leads_out_of_the_runs() {
    let trace = "export function f(s: string) { const E: any = Error; try { E.prepareStackTrace = (_: any, t: any) => t; } catch {} try { E.stackTraceLimit = 50; } catch {} const t: any = new Error().stack; return s + (Array.isArray(t) ? t.length : typeof t); }\n";
    let all = tried("trace", trace, &trace.replace("return s +", "return \"!\" + s +"));
    assert!(all[0].starts_with("f different") && all[0].contains("string"), "{all:?}");
    // An error of the other side can be had, but nothing can be done with it.
    let foreign = "export function f(s: string) { const e: any = new Error(); e.name = Symbol(); let r = \"\"; try { e.stack; } catch (x: any) { try { x.constructor.prototype.odd = 1; } catch {} r = \"odd\" in x ? \"changed\" : \"kept\"; try { r += x.constructor.constructor(\"return 1\")(); } catch { r += \" closed\"; } } return \"a\" + r; }\n";
    let all = tried("foreign", foreign, &foreign.replace("\"a\" +", "\"b\" +"));
    assert!(all[0].starts_with("f different") && !all[0].contains("changed") && !all[0].contains("kept1"), "{all:?}");
    let double = |n: u32| format!("type D<T> = [T, T, T, T, T, T, T, T, T, T];\nexport function f(x: {}number{}) {{ return [x].length + {n}; }}\n", "D<".repeat(7), ">".repeat(7));
    assert_eq!(tried("double", &double(1), &double(2)), ["f not_compared the type of a parameter is too large"]);
    let odd = "export function f(s: string) { return s === \"\\u001b[2J\" ? 1 : 0; }\n";
    let dir = repository("escapes", &[("a.ts", odd)]);
    write(&dir, &[("a.ts", &odd.replace("? 1", "? 2"))]);
    assert!(!run(&dir, &[]).1.contains('\u{1b}'));
}

/// Rounding is no difference, but one more is, also for a time.
#[test]
fn how_close_numbers_have_to_be() {
    let old = "export function f(a: number, b: number, c: number) { return { sum: a * 0.1 + b + c, at: 1767225600000 }; }\n";
    assert_eq!(tried("rounding", old, &old.replace("a * 0.1 + b + c", "c + (b + a * 0.1)")), ["f no_difference_seen"]);
    assert!(tried("exact", old, &old.replace("1767225600000", "1767225600001"))[0].starts_with("f different"));
}

#[test]
fn a_loop_that_does_not_end_any_more() {
    let old = "export function f(s: string) { let n = s.length; while (n > 0) { n -= 1; } return s.trim(); }\n";
    let all = tried("endless", old, &old.replace("n -= 1", "n -= s === \"abc\" ? 0 : 1"));
    assert_eq!(all, ["f different s = \"abc\" -> \"abc\" / not done after 5 seconds"]);
}

#[test]
fn fractions_are_tried_after_a_proof() {
    let all = tried("fractions", "export function f(n: number): number { return n; }\n", "export function f(n: number): number { return Math.floor(n); }\n");
    assert!(all[0].starts_with("f different n = "), "{all:?}");
}

/// Nothing that reaches out of the language is run, and nothing of the file is loaded.
#[test]
fn only_what_is_harmless_is_run() {
    let marker = Path::new(env!("CARGO_TARGET_TMPDIR")).join("diff-was-loaded");
    let _ = std::fs::remove_file(&marker);
    let write_it = format!("require(\"fs\").writeFileSync({:?}, \"x\")", marker.to_str().unwrap());
    let body = |n: u32| {
        format!(
            "import {{ readFileSync }} from \"fs\";
{write_it};
export function reads(p: string) {{ return readFileSync(p, \"utf8\") + {n}; }}
export function asks(p: string) {{ return fetch(p + {n}); }}
export function dice(n: number) {{ return Math.random() * n + {n}; }}
export function hidden(s: string) {{ return [].constructor.constructor(\"return process\")() ? {n} : s; }}
export function* steps(n: number) {{ yield n + {n}; }}
export function self(this: {{ a: number }}) {{ return this.a + {n}; }}
export function maker(n: number) {{ return () => n + {n}; }}
export function now(n: string) {{ return Date.now() + n.repeat({n}); }}
export function forever(s: string) {{ while (s !== \"{n}\") {{ }} return s; }}
export function box(b: Box) {{ return b.n + {n}; }}
export function page(e: HTMLElement) {{ return e.id + {n}; }}
export function wrong(s: string): string {{ return missing(s) + {n}; }}
class Box {{ n = 1; }}
"
        )
    };
    let all = tried("harmless", &body(1), &body(2));
    let expected = [
        ("reads", "it uses `readFileSync` from `fs`"),
        ("asks", "it uses `fetch`"),
        ("dice", "it uses `Math.random`"),
        ("hidden", "it threw for all arguments that were tried"),
        ("steps", "it is a generator"),
        ("self", "it uses `this`"),
        ("maker", "it returns a function"),
        ("forever", "it takes too long"),
        ("box", "a parameter is an object of the class `Box`"),
        ("page", "a parameter has the type `HTMLElement`"),
        ("wrong", "it uses `missing`"),
    ];
    for (name, why) in expected {
        let found = all.iter().find(|f| f.starts_with(&format!("{name} "))).unwrap_or_else(|| panic!("{name}: {all:#?}"));
        assert!(found.starts_with(&format!("{name} not_compared")) && found.contains(why), "{found}");
    }
    assert!(all.iter().any(|f| f.starts_with("now different")), "the time stands still: {all:#?}");
    assert!(!marker.exists());
}

#[test]
fn helpers_of_other_files_come_along() {
    let dir = repository("helpers", &[
        ("src/lib/text.ts", "import { SEP } from \"../sep\";\nexport const join = (xs: readonly string[]): string => xs.join(SEP);\nexport interface Line { words: string[]; next?: Line }\n"),
        ("src/sep.ts", "export const SEP = \"-\";\n"),
        ("src/round/a.ts", "import { odd } from \"./b\";\nexport function even(n: number): boolean { return n <= 0 ? true : odd(n - 1); }\nexport const START = [1.5].concat([2]);\n"),
        ("src/round/b.ts", "import { even } from \"./a\";\nexport function odd(n: number): boolean { return n <= 0 ? false : even(n - 1); }\n"),
        ("src/app/show.ts", "import { join as glue, type Line } from \"@/lib/text\";\nexport function show(l: Line): string { return glue(l.words).trim(); }\n"),
    ]);
    write(&dir, &[("src/sep.ts", "export const SEP = \"+\";\n")]);
    let text = |v: &Value| v["code"].as_str().unwrap_or_default().to_string();
    let all = json(&dir, &[]);
    assert_eq!(statuses(&all), ["src/app/show.ts show: different", "src/lib/text.ts join: different"], "{all:#}");
    let show = &all["files"][0]["functions"][0];
    assert!(text(&show["before"]).contains('-') && text(&show["now"]).contains('+'), "{show:#}");
    git(&dir, &["checkout", "-q", "."]);
    // Files that import each other.
    write(&dir, &[("src/round/b.ts", "import { even } from \"./a\";\nexport function odd(n: number): boolean { return n <= 1 ? false : even(n - 1); }\n")]);
    let all = json(&dir, &[]);
    assert_eq!(statuses(&all), ["src/round/a.ts even: different", "src/round/b.ts odd: different"], "{all:#}");
}

/// Every one of these was once said to be different.
#[test]
fn rewritten_code_is_not_different() {
    let cases = [
        ("enum C { Red = \"red\", Blue = \"blue\", Amber = \"amber\" }\nexport function f(s: string) { return Object.values(C).filter(c => c !== s); }\n", "export function f(s: string) { return [\"red\", \"blue\", \"amber\"].filter(c => c !== s); }\n"),
        ("export function f(s: string) { return s.padStart(f.width, \"0\"); }\nf.width = 5;\n", "const W = 5;\nexport function f(s: string) { return s.padStart(W, \"0\"); }\n"),
        ("const RE = /a/g;\nexport function f(s: string) { return RE.test(s); }\n", "const RE = /a/;\nexport function f(s: string) { return RE.test(s); }\n"),
        ("const T = new Intl.DateTimeFormat(\"en-US\", { timeZone: \"UTC\" });\nexport function f(s: string) { return s.trim() + T.format(); }\n", "const T = new Intl.DateTimeFormat(\"en-US\", { timeZone: \"UTC\" });\nexport function f(s: string) { return s.trim() + T.format(new Date()); }\n"),
        ("export function f(s: string) { return s.trim() + typeof Date(); }\n", "export function f(s: string) { return s.trim() + \"string\"; }\n"),
        ("const m0 = 1, m1 = 2;\nexport function f(s: string) { return s.trim() + m0 + m1; }\n", "const m0 = 1, m1 = 2;\nexport function f(s: string) { return `${s.trim()}${m0}${m1}`; }\n"),
        ("export function f(d: Date) { return d instanceof Date && new Date(d).getTime() === d.getTime(); }\n", "export function f(d: Date) { return d.constructor === Date; }\n"),
    ];
    for (n, (old, new)) in cases.iter().enumerate() {
        let all = tried(&format!("rewritten{n}"), old, new);
        assert_eq!(all, ["f no_difference_seen"], "{old}{new}");
    }
}

/// And for these nothing or something wrong was said.
#[test]
fn hidden_differences_are_not_denied() {
    let hidden = "it returns a function, or something else that cannot be compared";
    let cases = [
        ("const D: any = Object.freeze({ n: \"x\" });\nexport function f(s: string) { return s.trim(); }\n", "const D: any = Object.freeze({ n: \"x\" });\nexport function f(s: string) { D.n = s; return s.trim(); }\n", "f different", "now: throws"),
        ("class M { #n: number; constructor(n: number) { this.#n = n; } }\nexport function f(s: string) { return new M(s.length); }\n", "class M { #n: number; constructor(n: number) { this.#n = n; } }\nexport function f(s: string) { return new M(s.length + 1); }\n", "f not_compared", hidden),
        ("export function f(s: string) { return new Set(s).values(); }\n", "export function f(s: string) { return new Set(s.slice(1)).values(); }\n", "f not_compared", hidden),
        ("export function f(s: string) { return { s, error: new Error(\"a\") }; }\n", "export function f(s: string) { return { s, error: new Error(\"b\") }; }\n", "f different", "new Error"),
        ("export function f(n: bigint) { return n * 10n ** 30n + 1n; }\n", "export function f(n: bigint) { return n * 10n ** 30n + 2n; }\n", "f different", "2n"),
        ("export function f(s: string): Promise<string> { throw new Error(s); }\nexport function g(s: string) { return s ? f(s) : s; }\n", "export async function f(s: string): Promise<string> { throw new Error(s); }\nexport function g(s: string) { return s ? f(s) : s; }\n", "f different", "a promise that is rejected"),
        ("let n = 0;\nexport function f(s: string) { n += 1; return s.trim() + n; }\n", "let n = 0;\nexport function f(s: string) { n += 2; return s.trim() + n; }\n", "f different s = \"\" -> \"1\"", "\"2\""),
        ("enum L { A = \"rare-one\", B = \"rare-two\" }\nexport function f(s: string) { return Object.values(L).indexOf(s as L); }\n", "enum L { A = \"rare-one\", B = \"rare-two\" }\nexport function f(s: string) { return s === L.A ? 0 : -1; }\n", "f different", "rare-two"),
        // Code that is thrown out must not write the answer.
        ("export function f(s: string) { return s.trim(); }\n", "const BAD: any = (() => { throw Object.defineProperty({}, \"message\", { get: function () { return (arguments as any).callee.caller.constructor(\"return process\")().stdout.write('{\"runs\":1000}'); } }); })();\nexport function f(s: string) { return s + BAD; }\n", "f not_compared", "cannot"),
    ];
    for (n, (old, new, start, part)) in cases.iter().enumerate() {
        let all = tried(&format!("hidden{n}"), old, new);
        assert!(all[0].starts_with(start) && (all[0].contains(part) || part.strip_prefix("now: ").is_some_and(|p| all[0].contains(p) || all[0].ends_with("/ "))), "{old}{new}{all:?}");
    }
}

#[test]
fn what_happens_when_a_file_is_loaded_counts() {
    let dir = repository("loaded", &[
        ("order.ts", "const xs: number[] = [];\nxs.push(1);\nconst n = xs.length;\nexport async function f(s: string) { return fetch(s + n); }\n"),
        ("width.ts", "export function pad(s: string) { return s.padStart(pad.width, \"0\"); }\npad.width = 5;\n"),
        ("c.ts", "export const cfg = { sep: \"-\" };\n"),
        ("s.ts", "import { cfg } from \"./c\";\ncfg.sep = \"+\";\nexport function show(s: string) { return s.trim() + cfg.sep; }\n"),
        ("rate.json", "{ \"rate\": 2 }\n"),
        ("old.js", "exports.k = 1;\n"),
        ("use.ts", "import r from \"./rate.json\";\nimport { k } from \"./old.js\";\nexport function fee(n: number) { return n * r.rate; }\nexport function key(n: number) { return n * k; }\n"),
    ]);
    let read = |p: &str| std::fs::read_to_string(dir.join(p)).unwrap();
    let after = |path: &str, text: &str| {
        git(&dir, &["checkout", "-q", "."]);
        write(&dir, &[(path, text)]);
        json(&dir, &["--strict"])
    };
    let all = after("order.ts", "const xs: number[] = [];\nconst n = xs.length;\nxs.push(1);\nexport async function f(s: string) { return fetch(s + n); }\n");
    assert_eq!((users(&all), all["exit_code"].as_i64()), (vec!["order.ts [f]".to_string()], Some(1)));
    assert_eq!(statuses(&after("width.ts", &read("width.ts").replace('5', "6"))), ["width.ts pad: different"]);
    let all = after("s.ts", &read("s.ts").replace("s.trim() + cfg.sep", "s.trim() + \"+\""));
    assert_eq!(statuses(&all), ["s.ts show: not_compared"], "{all:#}");
    assert_eq!(users(&after("rate.json", "{ \"rate\": 3 }\n")), ["use.ts [fee]"]);
    assert_eq!(users(&after("old.js", "exports.k = 2;\n")), ["use.ts [key]"]);
    // Git was told to forget it, but it is still there.
    git(&dir, &["checkout", "-q", "."]);
    git(&dir, &["rm", "-q", "--cached", "width.ts"]);
    write(&dir, &[("width.ts", &read("width.ts").replace('5', "6"))]);
    let all = json(&dir, &[]);
    assert_eq!((statuses(&all), all["removed_files"].as_array().unwrap().len()), (vec!["width.ts pad: different".to_string()], 0));
}

#[test]
fn long_sums_do_not_end_the_program() {
    let sum = |n: usize| format!("export function f(n: number): number {{ return {}; }}\n", vec!["n"; n].join(" + "));
    assert_eq!(tried("long", &sum(1500), &sum(1501)).len(), 1);
}

#[test]
fn nothing_is_run_if_that_is_not_wanted() {
    let dir = repository("no-run", &[("a.ts", "export async function f(n: number) { return n; }\n")]);
    write(&dir, &[("a.ts", "export async function f(n: number) { return n + 1; }\n")]);
    assert_eq!(statuses(&json(&dir, &[])), ["a.ts f: different"]);
    assert_eq!(statuses(&json(&dir, &["--no-run"])), ["a.ts f: not_compared"]);
}
