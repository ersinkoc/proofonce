//! `proofonce diff`: a real repository, compared with one of its commits.

use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Condvar, Mutex};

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

/// How many programs run now. Trial runs have a limited time, so each of them needs a processor
/// for itself: many tests start several at once.
static BUSY: Mutex<usize> = Mutex::new(0);
static FREE: Condvar = Condvar::new();

/// The right to run one program, given back when it goes away, also if a test fails.
struct Turn;

impl Turn {
    fn wait() -> Turn {
        let most = std::thread::available_parallelism().map_or(1, |n| n.get());
        *FREE.wait_while(BUSY.lock().unwrap(), |busy| *busy >= most).unwrap() += 1;
        Turn
    }
}

impl Drop for Turn {
    fn drop(&mut self) {
        *BUSY.lock().unwrap() -= 1;
        FREE.notify_one();
    }
}

fn run(dir: &Path, args: &[&str]) -> (i32, String) {
    let _turn = Turn::wait();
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
        ("c.ts", "import { cost } from \"./b\";\nimport { none } from \"./a.js\";\nexport async function pay(n: number) { return (await fetch(String(cost(n)))).ok; }\nexport async function other(n: number) { return (await fetch(String(none(n)))).ok; }\nexport const later = (n: number) => pay(n);\n"),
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
        ("view.tsx", "export function View(p: { n: number }) { document.title = `${p.n}`; return <b>{p.n}</b>; }\nexport function twice(n: number): number { return n * 2; }\n"),
        ("bad.ts", "export function f(): number { return 1; }\n"),
    ]);
    write(&dir, &[
        ("view.tsx", "export function View(p: { n: number }) { document.title = `${p.n}`; return <i>{p.n}</i>; }\nexport function twice(n: number): number { return n * 2; }\n"),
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
        ("a.ts", "export function f(a: number, b: number): number { return Math.floor(a / b); }\nexport async function g(a: number) { return (await fetch(String(f(a, a)))).ok; }\n"),
        ("b.ts", "export class Box { size = 1; }\n"),
        ("c.ts", "export const NAME = 1;\n"),
    ]);
    let codes = || [json(&dir, &[])["exit_code"].as_i64().unwrap(), json(&dir, &["--strict"])["exit_code"].as_i64().unwrap()];
    assert_eq!(codes(), [0, 0]);
    // The same, but not for a division by zero.
    write(&dir, &[("a.ts", "export function f(a: number, b: number): number { const c = b; return Math.floor(a / c); }\nexport async function g(a: number) { return (await fetch(String(f(a, a)))).ok; }\n")]);
    assert_eq!(codes(), [0, 1]);
    assert_eq!(users(&json(&dir, &[])), ["a.ts [g]"]);
    git(&dir, &["checkout", "-q", "."]);
    write(&dir, &[("b.ts", "export class Box { size = 1; more = 1; }\n")]);
    assert_eq!(codes(), [0, 1]);
    write(&dir, &[("b.ts", "export class Box { size = 2; }\n")]);
    assert_eq!(codes(), [1, 1]);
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
        ("c.ts", "import { SIZE } from \"./help.test\";\nexport async function h() { return (await fetch(String(SIZE))).ok; }\n"),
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
    let file = if old.contains("/>") || old.contains("</") { "a.tsx" } else { "a.ts" };
    let dir = repository(name, &[(file, old)]);
    write(&dir, &[(file, new)]);
    told(&json(&dir, &[]))
}

/// What is said about each function of the first file.
fn told(all: &Value) -> Vec<String> {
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
    assert!(all[5].contains("it calls f("), "{}", all[5]);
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
    // Ten million parts are too many, so the inner ones are left out.
    assert!(tried("double", &double(1), &double(2))[0].starts_with("f different "));
    let odd = "export function f(s: string) { return s === \"\\u001b[2J\" ? 1 : 0; }\n";
    let dir = repository("escapes", &[("a.ts", odd)]);
    write(&dir, &[("a.ts", &odd.replace("? 1", "? 2"))]);
    assert!(!run(&dir, &[]).1.contains('\u{1b}'));
    // Nor by the name of a file.
    let odd = "import { x } from \"./a\u{1b}[2Jb\";\nexport function f(s: string) { return x(s) + 1; }\n";
    let dir = repository("escapes2", &[("a.ts", odd)]);
    write(&dir, &[("a.ts", &odd.replace("+ 1", "+ 2"))]);
    let text = run(&dir, &[]).1;
    assert!(text.contains("it uses `x`") && !text.contains('\u{1b}'), "{text:?}");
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
export function asks(p: string) {{ return fetch(p + {n}).ok; }}
export function dice(n: number) {{ return Math.random() * n + {n}; }}
export function hidden(s: string) {{ return [].constructor.constructor(\"return process\")() ? {n} : s; }}
export function* steps(n: number) {{ yield n + {n}; }}
export function self(this: {{ a: number }}) {{ return this.a + {n}; }}
export function maker(n: number) {{ return () => () => () => n + {n}; }}
export function now(n: string) {{ return Date.now() + n.repeat({n}); }}
export function forever(s: string) {{ while (s !== \"{n}\") {{ }} return s; }}
export function always(s: string) {{ while (s.length > -{n}) {{ }} return s; }}
export function slow(n: number) {{ let s = 0; for (let i = 0; i < n * 1e6; i++) s += i; return `${{s}} {n}`; }}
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
        ("hidden", "it threw for all arguments that were tried"),
        ("steps", "it is a generator"),
        ("self", "it uses `this`"),
        ("maker", "it returns a function"),
        ("always", "it takes too long"),
        ("box", "a parameter is an object of the class `Box`"),
        ("page", "a parameter has the type `HTMLElement`"),
        ("wrong", "it uses `missing`"),
    ];
    for (name, why) in expected {
        let found = all.iter().find(|f| f.starts_with(&format!("{name} "))).unwrap_or_else(|| panic!("{name}: {all:#?}"));
        assert!(found.starts_with(&format!("{name} not_compared")) && found.contains(why), "{found}");
    }
    // Only `"1"` ended it before, and now that does not either.
    assert!(all.iter().any(|f| f.starts_with("forever different s = \"1\"")), "{all:#?}");
    // Some of the numbers are too large for this, but not all.
    assert!(all.iter().any(|f| f.starts_with("slow different")), "{all:#?}");
    assert!(all.iter().any(|f| f.starts_with("dice different")), "{all:#?}");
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
        ("const RE = /a/g;\nexport function f(s: string) { return s.replace(RE, \"\").trim(); }\n", "const RE = new RegExp(\"a\", \"g\");\nexport function f(s: string) { return s.replace(RE, \"\").trim(); }\n"),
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
        // Others may read `f.width`.
        ("export function f(s: string) { return s.padStart(f.width, \"0\"); }\nf.width = 5;\n", "const W = 5;\nexport function f(s: string) { return s.padStart(W, \"0\"); }\n", "f not_compared", "what is put on `f` has changed"),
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
        ("order.ts", "const xs: number[] = [];\nxs.push(1);\nconst n = xs.length;\nexport async function f(s: string) { return (await fetch(s + n)).ok; }\n"),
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
    let all = after("order.ts", "const xs: number[] = [];\nconst n = xs.length;\nxs.push(1);\nexport async function f(s: string) { return (await fetch(s + n)).ok; }\n");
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

/// What `diff` finds in one file that is written with JSX.
fn drawn(name: &str, old: &str, new: &str) -> Vec<String> {
    let dir = repository(name, &[("a.tsx", old)]);
    write(&dir, &[("a.tsx", new)]);
    let all = json(&dir, &[]);
    all["files"][0]["functions"].as_array().unwrap_or_else(|| panic!("{all:#}")).iter().map(|f| {
        let text = |k: &str| f[k]["code"].as_str().unwrap_or_default().to_string();
        format!("{} {} {}{} -> {} / {}", f["name"], f["status"], f["reason"].as_str().unwrap_or_default(), text("arguments"), text("before"), text("now")).replace("\"", "")
    }).collect()
}

const HEAD: &str = "import React, { type ReactNode, Fragment } from \"react\";\nimport { Star } from \"icons\";\nimport { Suspense } from \"react\";\nimport * as Icons from \"icons\";\nimport { Link as RouterLink } from \"router\";\nimport { Link } from \"ui\";\n";

#[test]
fn components_are_compared_by_what_they_draw() {
    let cases = [
        // What it says, what it is given, and which one it is.
        ("export function A({ n }: { n: number }) { return <b>{n > 3 ? \"many\" : \"few\"}</b>; }", "n > 3", "n >= 3", "n: 3", "<b>few</b> / <b>many</b>"),
        ("export function A(p: { on: boolean }) { return <Star filled={p.on} />; }", "={p.on}", "={!p.on}", "on: ", "<Star "),
        ("export function A(p: { on: boolean }) { return p.on ? <Star /> : null; }", "p.on ?", "!p.on ?", "on: ", "nothing"),
        ("export function A(p: { xs: string[] }) { return <ul>{p.xs.map(x => <li key={x}>{x}</li>)}</ul>; }", "p.xs.map", "p.xs.slice(1).map", "xs: [", "<ul />"),
        ("export const A: React.FC<{ n: number }> = ({ n, children }) => <p title={`${n + 1}`}>{children}</p>;", "n + 1", "n + 2", "n: ", "<p title="),
        ("export function A({ a, b }: { a: () => void; b: () => void }) { return <i onClick={a} onBlur={b} />; }", "onClick={a} onBlur={b}", "onClick={b} onBlur={a}", "a function", "<i onBlur={b} onClick={a} /> / <i onBlur={a} onClick={b} />"),
        ("export function A(p: { data: any }) { return <b>{p.data?.city && \"in \"}</b>; }", "&& \"in \"", "|| \"in \"", "p = ", "<b"),
        ("interface P extends React.HTMLAttributes<HTMLElement> { icon: ReactNode }\nexport function A({ icon, ...rest }: P) { return <div {...rest}>{icon}</div>; }", "{icon}<", "{icon}!<", "icon: ", "!</div>"),
        ("export function A({ type, ...rest }: React.ComponentProps<\"input\">) { return <input type={type} {...rest} />; }", " type={type}", "", "type: ", "<input"),
        ("export function A(p: { style: React.CSSProperties }) { return <b style={{ height: 1, ...p.style }} />; }", "height: 1, ...p.style", "...p.style, height: 1", "height: ", "<b style="),
        ("export function A(p: { on: boolean }) { return <Star>{p.on}</Star>; }", "{p.on}", "{!p.on}", "on: ", "<Star>{true}</Star>"),
        ("export function A(p: { on: boolean }) { return <svg focusable={false}>{p.on}</svg>; }", " focusable={false}", "", "on: ", "<svg focusable={false} />"),
        ("export function A(p: { on: boolean }) { return<b>{p.on ? 1 : 2}</b>; }", "1 : 2", "1 : 3", "on: ", "<b>2</b> / <b>3</b>"),
        ("export function A(p: { on: boolean }) { return <p>Version v1.10</p>; }", "v1.10", "v1.1", "on: ", "<p>Version v1.10</p> / <p>Version v1.1</p>"),
        ("import * as Tip from \"tip\";\nimport * as Box from \"box\";\nexport function A(p: { on: boolean }) { return p.on ? <Tip.Root /> : <Box.Root />; }", "p.on ?", "!p.on ?", "on: ", "<Root />"),
        ("export function A({ size }: { size?: \"sm\" | \"lg\" } & Omit<React.InputHTMLAttributes<HTMLInputElement>, \"size\">) { return <i id={size === \"lg\" ? \"big\" : \"\"} />; }", "\"big\"", "\"huge\"", "size: lg", "<i id=big /> / <i id=huge />"),
        ("export function A(p: { on: boolean }) { return <b style={{ width: 10 }} />; }", "10", "\"10\"", "on: ", "width: 10 }} /> / <b style={{ width: 10"),
        ("export function A({ style }: React.HTMLAttributes<HTMLElement>) { return <b style={{ color: \"red\", ...style }} />; }", "color: \"red\", ...style", "...style, color: \"red\"", "color: ", "<b style="),
        ("export function A({ pick }: { pick: (s: string) => () => void }) { return <b onClick={pick(\"up\")} onBlur={pick(\"down\")} />; }", "\"up\")} onBlur={pick(\"down\")}", "\"down\")} onBlur={pick(\"up\")}", "pick: ", "onClick={pick(up)}"),
        ("export function A(p: { n: number }) { return p.n > 5; }", "> 5", ">= 5", "n: 5", "false / true"),
        ("export function A({ of: Of }: { of: React.ComponentType }) { return <Of a=\"1\" />; }", "a=\"1\"", "a=\"2\"", "of: ", "<Given1 a=1 /> / <Given1 a=2 />"),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, (code, from, to, input, out))| {
                let old = format!("{HEAD}{code}\n");
                assert!(old.contains(from), "{old}");
                let all = drawn(&format!("drawn{n}"), &old, &old.replace(from, to));
                assert!(all[0].starts_with("A different ") && all[0].contains(input) && all[0].contains(out), "{all:#?}");
            }));
        }
    });
}

#[test]
fn jsx_that_draws_the_same_is_not_different() {
    let cases = [
        ("<p>one two {p.n}</p>", "<p>\n      one\n      two {p.n}\n    </p>"),
        ("<p></p>", "<p />"),
        ("<p>a{\"b\"}{p.n}</p>", "<p>{`ab${p.n}`}</p>"),
        ("<p>{p.on && <i />}</p>", "<p>{p.on ? <i /> : null}</p>"),
        ("<p>a &amp; b&nbsp;&#99;</p>", "<p>{\"a & b\\u00a0c\"}</p>"),
        ("<p><>a<b /></></p>", "<p><React.Fragment>a</React.Fragment><Fragment><b /></Fragment></p>"),
        ("<p hidden className=\"a b\" title={undefined}>{/* note */}</p>", "<p className={\" a  b \"} hidden={true}></p>"),
        ("<Star size={1}>x</Star>", "<Star {...{ size: 1 }} children=\"x\" />"),
        ("p.on && <b>{p.n}</b>", "p.on ? <b>{p.n}</b> : null"),
        ("<p>{[1, 2].map(n => <i key={n}>{n}</i>)}</p>", "<p>{[<i key={1}>1</i>, <i key={2}>2</i>]}</p>"),
        ("<p tabIndex=\"0\" aria-hidden=\"true\" key=\"1\">é</p>", "<p tabIndex={0} aria-hidden key={1}>&eacute;</p>"),
        ("<p style={p.on ? { color: \"red\" } : undefined} />", "<p style={{ color: p.on ? \"red\" : undefined }} />"),
        ("<React.Suspense fallback=\"x\"><Icons.Star /></React.Suspense>", "<Suspense fallback=\"x\"><Star /></Suspense>"),
        ("<b style={{ width: 10, opacity: 1 }} />", "<b style={{ width: \"10px\", opacity: \"1\" }} />"),
        ("<p>{(p.n + 0.1) + 0.2}</p>", "<p>{p.n + (0.1 + 0.2)}</p>"),
        ("<ul>{[<li key=\"a\" />].concat(<li key=\"b\" />)}</ul>", "<ul>{[<li key=\"a\" />, <li key=\"b\" />]}</ul>"),
        ("<Star>{p.on && <i />}</Star>", "<Star>{p.on ? <i /> : null}</Star>"),
        ("<Link><RouterLink /></Link>", "<Link><RouterLink></RouterLink></Link>"),
        ("<A n={p.n} on={p.on} />", "<A on={p.on} n={p.n} />"),
        ("<p title='a\"b'>{\"<b>\"}</p>", "<p title={'a\"b'}>&lt;b&gt;</p>"),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, (old, new))| {
                let code = |x: &str| format!("{HEAD}export function A(p: {{ n: number; on: boolean }}) {{ return {x}; }}\n");
                let all = drawn(&format!("redrawn{n}"), &code(old), &code(new));
                assert_eq!(all, ["A no_difference_seen  ->  / "], "{old} {new}");
            }));
        }
    });
}

/// A new option that nobody gives yet makes no difference by itself.
#[test]
fn a_new_option_is_left_out() {
    let old = format!("{HEAD}interface P {{ n: number; old?: string }}\nexport const A: React.FC<P> = ({{ n }}) => <b>{{n}}</b>;\nexport function f(o: P) {{ return o.n + 1; }}\n");
    let new = old.replace("old?: string", "big?: boolean; deep?: { a: 1 }").replace("A: React.FC<P> = ({ n })", "A = ({ n, big }: P)").replace("<b>{n}", "<b className={big ? \"big\" : undefined}>{n}").replace("o.n + 1", "o.n + (o.big ? 2 : 1)");
    let all = drawn("option", &old, &new);
    assert!(all.len() == 2 && all.iter().all(|f| f.contains(" no_difference_seen ")), "{all:#?}");
    // Types that allow more, and a first option.
    let narrow = format!("{HEAD}export function A(p: {{ kind: \"a\" | \"b\"; title: string; xs: {{ id: number }}[]; user: {{ id: number }} | null }}) {{ return <b id={{p.kind}} title={{p.title}}>{{p.xs.length}}{{p.user?.id}}</b>; }}\nexport function H() {{ return <h1>Home</h1>; }}\nexport function B({{ children, ...rest }}: React.ComponentProps<\"button\">) {{ return <button {{...rest}}>{{children}}</button>; }}\n");
    let wide = narrow.replace("| \"b\"", "| \"b\" | \"c\"").replace("title: string", "title: ReactNode").replace("{ id: number }", "{ id: number; tag?: string }").replace("title={p.title}", "title={p.title as string}")
        .replace("H() { return <h1>Home<", "H({ title = \"Home\" }: { title?: string }) { return <h1>{title}<").replace("{ children, ...rest }: React.ComponentProps<\"button\">) { return", "{ children, loading, ...rest }: React.ComponentProps<\"button\"> & { loading?: boolean }) { return loading ? null :");
    let all = drawn("wide", &narrow, &wide);
    assert!(all.len() == 3 && all.iter().all(|f| f.contains(" no_difference_seen ")), "{all:#?}");
    let all = drawn("option2", &old, &new.replace(": undefined", ": \"small\""));
    assert!(all[0].starts_with("A different ") && all[0].contains("<b className=small>"), "{all:#?}");
    // One that is gone did something.
    for (n, mark) in ["?", ""].iter().enumerate() {
        let old = format!("{HEAD}interface P {{ n: number; tip{mark}: string }}\nexport function A({{ n, tip }}: P) {{ return <b title={{tip}}>{{n}}</b>; }}\nexport function f(o: P) {{ return o.n + (o.tip ?? \"\"); }}\n");
        let new = old.replace(&format!("; tip{mark}: string"), "").replace("{ n, tip }", "{ n }").replace(" title={tip}", "").replace("o.n + (o.tip ?? \"\")", "o.n + \"\"");
        let all = drawn(&format!("gone{n}"), &old, &new);
        assert!(all.len() == 2 && all.iter().all(|f| f.contains(" different ") && f.contains("tip: ")), "{all:#?}");
    }
}

#[test]
fn what_jsx_hides_is_not_denied() {
    let hidden = "it returns a function, or something else that cannot be compared";
    let cases = [
        ("export function A(p: { f: (n: number) => void }) { return <Star onClick={(n: number) => p.f(n)} />; }", "f(n)", "f(n + 1)", hidden),
        ("export function A(p: { of: React.ReactElement }) { return (p.of as any).props.x ? <i>1</i> : <b />; }", "<i>1", "<i>2", "it looks inside of an element"),
        ("export function A(p: { of: React.ReactElement }) { try { return JSON.stringify(p.of) + <i />; } catch { return \"1\"; } }", "\"1\"", "\"2\"", "it looks inside of an element"),
        ("export function A() { return <i>&unknown; 1</i>; }", "; 1", "; 2", "it uses the character `&unknown;`"),
        ("export function A() { return <Lost n={1} />; }", "{1}", "{2}", "it uses `Lost`"),
        ("export function A(p: { n: number }) { return <Star>{p.n}</Star>; }", "{p.n}", "{String(p.n)}", "it draws the same, but in another way"),
        ("export function A(p: { t: (s: string) => string }) { return <b id={p.t(\"a\")} title={p.t(\"b\")} />; }", "id={p.t(\"a\")} title={p.t(\"b\")}", "title={p.t(\"b\")} id={p.t(\"a\")}", "it draws the same, but in another way"),
        ("export function A(p: { on: boolean; children: ReactNode }) { return p.on && p.children; }", "p.on && p.children", "p.on ? p.children : null", ""),
        ("export function A(p: { on: boolean }) { return <Star icon={p.on && <i />} />; }", "p.on && <i />", "p.on ? <i /> : null", "it draws the same, but in another way"),
        ("export function A(p: { on: boolean }) { return <b style={{ margin: 0, marginTop: 8 }} />; }", "margin: 0, marginTop: 8", "marginTop: 8, margin: 0", "it draws the same, but in another way"),
        ("export function A(p: { n: number }) { return p.n > 9 ? <b /> : p.n > 5; }", "> 5", "> 6", "it draws the same, but in another way"),
        ("export function A(p: { save: () => void }) { return <b onClick={p.save} />; }", "{p.save}", "{() => p.save()}", "it draws the same, but in another way"),
        ("export function A(p: { on: boolean }) { return <b>{p.on ? 1 : 2}</b>; }", "on: boolean", "n: number; on: boolean", "the parameters have other types now"),
        ("import { Row } from \"./row\";\nexport function A(p: { on: boolean }) { return p.on && <Row />; }", "p.on && <Row />", "p.on ? <Row /> : null", "it uses `Row` from `./row`"),
        ("export function A() { return <Star n={1 as number} />; }", "return <Star n={1 as number}", "const n = 1; return <Star n={n}", ""),
    ];
    for (n, (code, from, to, why)) in cases.iter().enumerate() {
        let old = format!("{HEAD}{code}\n");
        assert!(old.contains(from), "{old}");
        let all = drawn(&format!("jsx-hidden{n}"), &old, &old.replace(from, to));
        let start = if why.is_empty() { "A no_difference_seen" } else { "A not_compared" };
        assert!(all[0].starts_with(start) && all[0].contains(why), "{all:#?}");
    }
    // A file that is made around a package of its name.
    let dir = repository("around", &[("ui/sonner.tsx", "import { Toaster as Sonner } from \"sonner\";\nexport function Toaster(p: { n: number }) { return <Sonner n={p.n} />; }\n"), ("src/components/index.ts", "export function Button() { return null; }\n"), ("page.tsx", "import { Button } from \"@components\";\nexport function Page(p: { n: number }) { return <Button n={p.n} />; }\n")]);
    write(&dir, &[("ui/sonner.tsx", "import { Toaster as Sonner } from \"sonner\";\nexport function Toaster(p: { n: number }) { return <Sonner {...{ n: p.n }} />; }\n"), ("page.tsx", "import { Button } from \"@components\";\nexport function Page(p: { n: number }) { return <Button {...{ n: p.n }} />; }\n")]);
    assert_eq!(statuses(&json(&dir, &[])), ["page.tsx Page: not_compared", "ui/sonner.tsx Toaster: no_difference_seen"]);
    // The same name for something else.
    let old = format!("{HEAD}export function A() {{ return <Star />; }}\n");
    let all = drawn("jsx-from", &old, &old.replace("\"icons\"", "\"other-icons\"").replace("return <", "return  void 0, <"));
    assert!(all[0].contains("not_compared `Star` comes from somewhere else now"), "{all:#?}");
}

/// Components in the result are not run, so nothing is said if one of them changed.
#[test]
fn a_changed_part_counts_for_the_whole() {
    let list = "import { Row } from \"./row\";\nexport function List(p: { xs: string[] }) { return <ul>{p.xs.map(x => <Row key={x} text={x} />)}</ul>; }\n";
    let page = "import { List } from \"./list\";\nexport function Page() { return <main><List xs={[\"a\"]} /></main>; }\n";
    let row = "export function Row(p: { text: string }) { return <li>{p.text}</li>; }\n";
    let dir = repository("parts", &[("src/row.tsx", row), ("src/list.tsx", list), ("src/page.tsx", page)]);
    write(&dir, &[("src/row.tsx", &row.replace("{p.text}", "{p.text}!"))]);
    let all = json(&dir, &[]);
    assert_eq!(statuses(&all), ["src/row.tsx Row: different"], "{all:#}");
    assert_eq!(users(&all), ["src/list.tsx [List]", "src/page.tsx [Page]"], "{all:#}");
    // The list itself changed as well, but draws the same.
    write(&dir, &[("src/list.tsx", &list.replace("p.xs.map", "[...p.xs].map"))]);
    let all = json(&dir, &[]);
    assert_eq!(statuses(&all), ["src/list.tsx List: not_compared", "src/row.tsx Row: different"], "{all:#}");
    assert!(all["files"][0]["functions"][0]["reason"].as_str().unwrap().contains("it uses `Row`"), "{all:#}");
    // If the row draws the same too, all is well.
    write(&dir, &[("src/row.tsx", &row.replace("{p.text}", "{`${p.text}`}"))]);
    let all = json(&dir, &[]);
    assert!(users(&all).is_empty() && !statuses(&all).iter().any(|s| !s.ends_with("no_difference_seen")), "{all:#}");
}

#[test]
fn parts_with_a_dot_count_for_the_whole() {
    let row = "export function Row(p: { s: string }) { return <li>{p.s}</li>; }\nexport function Menu() { return <ul />; }\nMenu.Row = Row;\n";
    let a = |from: &str, tag: &str| format!("import {from} from \"./row\";\nexport function A(p: {{ s: string }}) {{ return p.s && <{tag} s={{p.s}} />; }}\n");
    for (n, (from, tag)) in [("{ Menu }", "Menu.Row"), ("* as Parts", "Parts.Row"), ("* as Parts", "Parts.Menu.Row")].into_iter().enumerate() {
        let old = a(from, tag);
        let dir = repository(&format!("dots{n}"), &[("row.tsx", row), ("a.tsx", &old)]);
        write(&dir, &[("row.tsx", &row.replace("{p.s}", "{p.s}!")), ("a.tsx", &old.replace("p.s &&", "!p.s ? \"\" :"))]);
        let all = json(&dir, &[]);
        let found = statuses(&all);
        assert!(found.contains(&"a.tsx A: not_compared".to_string()) && found.contains(&"row.tsx Row: different".to_string()), "{all:#}");
        assert!(all["files"][0]["functions"][0]["reason"].as_str().unwrap().contains("which may do something else"), "{all:#}");
    }
}

/// Class names, put together by the usual small packages.
#[test]
fn classes_are_compared_as_react_and_tailwind_read_them() {
    let head = "import { clsx, type ClassValue } from \"clsx\";\nimport { twMerge } from \"tailwind-merge\";\nimport { cva, type VariantProps } from \"class-variance-authority\";\nimport { Star, Moon, X } from \"icons\";\nimport { Slot } from \"radix-ui\";\nfunction cn(...all: ClassValue[]) { return twMerge(clsx(all)); }\nconst look = cva(\"base\", { variants: { size: { sm: \"h-8\", lg: \"h-10\" }, wide: { true: \"w-full\" } }, compoundVariants: [{ size: \"lg\", wide: true, class: \"shadow\" }], defaultVariants: { size: \"sm\" } });\nconst NAV = [{ name: \"a\", icon: Star }, { name: \"b\", icon: Moon }];\n";
    let (same, unsure) = ("A no_difference_seen", "A not_compared it draws the same, but in another way");
    let cases = [
        // The same classes in another order, or twice.
        ("<b className=\"flex p-2\" />", "<b className=\"p-2 flex flex\" />", same),
        ("<b className={clsx(\"a\", { b: p.on }, [p.on && \"c\"])} />", "<b className={clsx([\"a\", p.on ? \"b c\" : null])} />", same),
        ("<b className={cn(\"flex p-2\", p.on && \"mt-1\")} />", "<b className={cn(\"p-2 flex\", { \"mt-1\": p.on })} />", same),
        ("<b className={look({ size: \"lg\", wide: true })} />", "<b className=\"base h-10 w-full shadow\" />", same),
        ("<b className={look({ wide: p.on })} />", "<b className={clsx(\"base h-8\", p.on && \"w-full\")} />", same),
        ("<b>{NAV.map(({ name, icon: I }) => <I key={name} />)}</b>", "<b><Star key=\"a\" /><Moon key=\"b\" /></b>", same),
        // Other classes.
        ("<b className=\"flex p-2\" />", "<b className=\"flex p-3\" />", "A different "),
        ("<b className={cn(\"flex\", p.on && \"p-2\")} />", "<b className={cn(\"flex\", p.on && \"p-3\")} />", "A different "),
        ("<b className={look({ wide: p.on })} />", "<b className={look({ wide: p.on, size: \"lg\" })} />", "A different "),
        ("<b className={cn(\"p-2 p-4\")} />", "<b className={cn(\"p-4 p-2\")} />", unsure),
        ("<b>{NAV.map(({ name, icon: I }) => <I key={name} />)}</b>", "<b>{NAV.map(({ name }) => <Star key={name} />)}</b>", "A different "),
        ("<b className={`${cn(\"p-4\", p.on && \"p-2\")} flex`} />", "<b className={`${cn(p.on ? \"p-2\" : \"p-4\")} flex`} />", unsure),
        ("<b className={cn(\"flex items-center justify-between px-2 py-1\")} />", "<b className={cn(\"items-center flex py-1 justify-between px-2\")} />", same),
        ("<b className={cn(\"items-center justify-between\")} />", "<b className={cn(\"items-end justify-between\")} />", "A different "),
        ("<b className={cn(\"absolute\", \"sr-only\")} />", "<b className={cn(\"sr-only\")} />", unsure),
        ("<b className=\"hover:focus:p-2\" />", "<b className=\"focus:hover:p-2\" />", same),
        ("<b className={cn(\"p-2\", p.className)} />", "<b className={clsx(\"p-2\", p.className)} />", unsure),
        ("<Star classNames={{ root: \"flex p-2\" }} />", "<Star classNames={{ root: \"p-2 flex\" }} />", unsure),
        ("<Star classNames={{ root: \"flex p-2\" }} />", "<Star classNames={{ root: \"flex p-3\" }} />", "A different "),
        ("<b>{[Slot.Root, X].map(I => <I />)}</b>", "<b><Slot.Root /><X /></b>", same),
        ("<b>{Star === p.icon ? 1 : 2}</b>", "<b>{2}</b>", "A not_compared it uses `Star` from `icons`"),
        ("<b>{p.on && Star}</b>", "<b>{p.on ? Star : null}</b>", "A not_compared it uses `Star` from `icons`"),
        // `p-4` wins over `p-2`, but that is for the package to say.
        ("<b className={cn(\"p-2 flex p-4\")} />", "<b className={cn(\"flex p-4\")} />", unsure),
        ("<b className={cn(\"text-sm text-red-500\")} />", "<b className={cn(\"text-red-500 text-sm\")} />", same),
        ("<b className={cn(\"text-sm text-(--x)\")} />", "<b className={cn(\"text-(--x) text-sm\")} />", unsure),
        ("<b className={cn(\"md:p-2 p-4\")} />", "<b className={cn(\"p-4\")} />", "A different "),
        // A component may merge what it is given.
        ("<Star className=\"flex p-2\" />", "<Star className=\"p-2 flex\" />", unsure),
        ("<b title={String(p.on ? Star : Moon)} />", "<b title={`${p.on ? Star : Moon}`} />", "A not_compared it looks inside of an element, or of a component"),
        ("<b title={Star.name} />", "<b title={Star.name + 1} />", "A not_compared it uses `Star` from `icons`"),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, (old, new, want))| {
                let code = |x: &str| format!("{head}export function A(p: {{ on: boolean; className?: string; icon?: unknown }}) {{ return {x}; }}\n");
                let all = drawn(&format!("classes{n}"), &code(old), &code(new));
                let all: Vec<_> = all.iter().filter(|f| f.starts_with("A ")).collect();
                assert!(all[0].starts_with(want), "{old} {new} {all:#?}");
            }));
        }
    });
    // Results that differ in nothing but the classes are not always the same.
    let old = format!("{head}export function A(p: {{ on: boolean }}) {{ return <b className={{clsx(\"a b\", p.on && \"c\")}} />; }}\n");
    let dir = repository("classes-vary", &[("a.tsx", &old)]);
    write(&dir, &[("a.tsx", &old.replace("a b", "b a"))]);
    assert_eq!(json(&dir, &[])["files"][0]["functions"][0]["always_the_same"], false);
    // `null` asks for no class at all, and `1` is a number.
    let old = format!("{head}const v = cva(\"a\", {{ variants: {{ t: {{ x: \"tx\" }}, l: {{ 1: \"l1\", 2: \"l2\" }} }}, defaultVariants: {{ t: \"x\" }} }});\nexport function A({{ t }}: VariantProps<typeof v>) {{ return <b className={{v({{ t }})}} />; }}\nexport function B({{ l }}: VariantProps<typeof v>) {{ return <b title={{l === 1 ? \"one\" : \"z\"}} />; }}\n");
    let all = drawn("asked", &old, &old.replace("v({ t })", "v({ t: t ?? \"x\" })").replace("\"one\"", "\"ONE\""));
    assert!(all.len() == 2 && all.iter().all(|f| f.contains(" different ")), "{all:#?}");
    let old = format!("{head}export function A({{ size, wide }}: VariantProps<typeof look>) {{ return <b className={{look({{ size, wide }})}} />; }}\nexport function f(on: boolean) {{ return cn(\"p-2\", on && \"p-4\"); }}\n");
    let all = drawn("variants", &old, &old.replace("size, wide })}", "wide, size: size ?? \"lg\" })}").replace("on && \"p-4\"", "on ? \"p-4\" : \"mt-1\""));
    assert!(all.len() == 2 && all[0].starts_with("A different ") && all[0].contains("<b className=base h-8") && all[1].starts_with("f different on = false -> p-2 / p-2 mt-1"), "{all:#?}");
}

#[test]
fn changed_types_and_rounding_are_told_from_other_changes() {
    let (same, other, round) = ("f no_difference_seen", "f different ", "f not_compared it differs by no more than rounding may do");
    let f = |p: &str, body: &str| format!("export function f({p}) {{ return {body}; }}\n");
    let cases = [
        // Nobody could leave it out before.
        ((f("x: number, digits: number", "x.toFixed(digits)"), f("x: number, digits: number = 2", "x.toFixed(digits)")), same),
        ((f("o: { a?: string }", "o.a ?? 'x'"), f("o: { a?: string } = {}", "o.a ?? 'x'")), same),
        // But here one could, and still can.
        ((f("xs: string[], sep = ','", "xs.join('' + sep)"), f("xs: string[], sep: string | undefined", "xs.join('' + sep)")), other),
        ((f("o: { a?: string }", "`${o.a ?? 'x'}`"), f("o: { a: string | undefined }", "`${o.a}`")), other),
        ((f("x: any", "String(x.name)"), f("x: { name: string }", "`${x.name}`")), same),
        ((f("x: Record<string, number>", "Object.keys(x).join()"), f("x: Record<string, number | undefined>", "Object.keys(x).join(',')")), same),
        ((f("x: Map<string, [number, string]>", "[...x.keys()].join()"), f("x: Map<string, [number | null, string]>", "[...x.keys()].join(',')")), same),
        ((f("xs: string[]", "xs.slice(1)"), f("xs: string[]", "xs.slice(2)").replace("f(", "f<T>(").replace("string[]", "T[]")), other),
        ((f("x: string, y: string", "x + '!'"), f("x: string", "`${x}!`")), same),
        ((f("x: string, y: string", "x + y"), f("x: string", "x")), other),
        ((f("x: string", "x === 'a' ? 1 : 2"), f("x: 'a' | 'b'", "x === 'b' ? 2 : 1")), same),
        // A new field that everybody has to give.
        ((f("o: { a: string }", "o.a"), f("o: { a: string; b: string }", "o.a + ''")), "f not_compared the parameters have other types now"),
        // One second in a year is no rounding.
        ((f("d: Date", "d.getTime() / 86400000 + 25569"), f("d: Date", "(d.getTime() + 1000) / 86400000 + 25569")), other),
        ((f("a: number, b: number", "a * b * 1.2"), f("a: number, b: number", "1.2 * a * b")), same),
        ((f("a: number, b: number", "a - b - 0.3"), f("a: number, b: number", "a - (b + 0.3)")), round),
        ((f("a: number, b: number", "`${a / b * 100}%`"), f("a: number, b: number", "`${a * 100 / b}%`")), round),
        ((f("a: number, b: number", "a * 1000 * b * 1.1"), f("a: number, b: number", "a * 1.1 * b * 1000")), same),
        ((f("a: number", "a * 1e-12"), f("a: number", "a * 1.001e-12")), other),
        ((f("a: number, b: number, g: (n: number) => string", "g(a * b * 1.2)"), f("a: number, b: number, g: (n: number) => string", "g(1.2 * a * b)")), same),
        // What is handed on may be the same function.
        ((f("g: (n: number) => void", "({ save: g })"), f("g: (n: number) => void", "({ save: (n: number) => g(n) })")), "f not_compared it returns a function"),
        ((f("g: () => void, h: () => void", "({ save: g })"), f("g: () => void, h: () => void", "({ save: h })")), other),
        ((f("g: (n: () => void) => void, h: () => void", "g(h)"), f("g: (n: () => void) => void, h: () => void", "g(() => h())")), "f not_compared it returns a function"),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, ((old, new), want))| {
                let all = tried(&format!("types{n}"), old, new);
                assert!(all.len() == 1 && all[0].starts_with(want), "{old}{new}{all:#?}");
            }));
        }
    });
    // A name is no type, and only a component draws.
    let old = "export function Name(node: { v: string }): string | null { return node.v || null; }\n";
    let all = tried("called-node", old, &old.replace("|| null; ", "|| ''; "));
    assert!(all[0].starts_with("Name different "), "{all:#?}");
}

#[test]
fn what_components_are_given_is_read_closely() {
    let (same, unsure) = ("A no_difference_seen", "A not_compared it draws the same, but in another way");
    let cases = [
        ("p: P", "<b>{p.n * p.m * 1.2}%</b>", "<b>{1.2 * p.n * p.m}%</b>", same),
        ("p: P", "<b>8.5{p.n}</b>", "<b>{8.5}{p.n}</b>", same),
        ("p: P", "<b>192.168.100.100100100100</b>", "<b>192.168.100.100100100901</b>", "A different "),
        ("p: P", "<b style={{ borderColor: 'red', borderTop: '1px solid blue' }} />", "<b style={{ borderTop: '1px solid blue', borderColor: 'red' }} />", unsure),
        ("p: P", "<b style={{ top: 1, inset: 2 }} />", "<b style={{ inset: 2, top: 1 }} />", unsure),
        ("p: P", "<b style={{ marginTop: 1, marginBottom: 2, borderTopColor: 'red', borderWidth: 1 }} />", "<b style={{ borderWidth: 1, borderTopColor: 'red', marginBottom: 2, marginTop: 1 }} />", same),
        ("p: P", "<b style={{ WebkitLineClamp: 3 }} />", "<b style={{ WebkitLineClamp: '3' }} />", same),
        ("p: P", "<Star actions={{ save: p.go }} />", "<Star actions={{ save: () => p.go() }} />", "A not_compared "),
        ("p: P", "<Star actions={[p.go]}>{p.go}</Star>", "<Star actions={[() => p.go()]}>{() => p.go()}</Star>", "A not_compared "),
        ("p: P", "<Star actions={{ save: p.go }} />", "<Star actions={{ save: p.no }} />", "A different "),
        // One of the two says that there is a title.
        ("{ title }: { title: string } & React.HTMLAttributes<HTMLElement>", "<b>{title.length > 0 ? title : '-'}</b>", "<b>{title ? title : '-'}</b>", same),
        ("{ children }: { children: string } & React.HTMLAttributes<HTMLElement>", "<b>{children.trim()}</b>", "<b>{children.trimStart()}</b>", "A different "),
    ];
    let head = "import React from \"react\";\nimport { Star } from \"icons\";\ntype P = { n: number; m: number; go: () => void; no: () => void };\n";
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, (p, old, new, want))| {
                let code = |x: &str| format!("{head}export function A({p}) {{ return {x}; }}\n");
                let all = drawn(&format!("closely{n}"), &code(old), &code(new));
                assert!(all.len() == 1 && all[0].starts_with(want), "{old} {new} {all:#?}");
            }));
        }
    });
    // All it took is gone, or may be left out now.
    let old = format!("{head}export function A({{ size }}: {{ size?: string }}) {{ return <b>{{size}}</b>; }}\n");
    let all = drawn("props-gone", &old, &old.replace("{ size }: { size?: string }", "").replace("{size}", "x"));
    assert!(all[0].starts_with("A different "), "{all:#?}");
    let all = drawn("props-left-out", &old, &old.replace("size?: string }", "size?: string } = {}"));
    assert!(all[0].starts_with(same), "{all:#?}");
}

#[test]
fn files_that_import_each_other_are_run_together() {
    // `clamp` is another one in each file, `light` has another name in one, `{ clamp }` is
    // short for a field, and `isNaN` is not that of the language.
    let color = "import { parse } from './parse';\nimport { light as isLight } from './light';\nconst clamp = (n: number) => Math.min(n, 255);\nexport class Color { v: number; constructor(v: number) { this.v = v; } light() { return isLight(new Color(clamp(this.v))); } text() { return parse(String(this.v)).v; } }\n";
    let parse = "import { Color } from './color';\nconst clamp = (n: number) => Math.max(n, 0);\nfunction isNaN(n: number) { return n !== n; }\nexport function parse(s: string) { const n = Number(s); const tools = { clamp }; return new Color(isNaN(n) ? 0 : tools.clamp(n)); }\n";
    let light = "import { Color } from './color';\nexport function light(c: Color): boolean { return isNaN(c.v) || c.v > 128; }\n";
    let use_ = "import { parse } from './parse';\nimport { Color } from './color';\nexport function f(s: string) { return [parse(s).light(), parse(s).text(), new Color(3).light()]; }\n";
    let files = [("color.ts", color), ("parse.ts", parse), ("light.ts", light), ("use.ts", use_)];
    let dir = repository("circle", &files);
    write(&dir, &[("use.ts", &use_.replace("[parse(s).light(), parse(s).text(),", "[parse(s).light() === true, parse(s).text(),"))]);
    assert_eq!(statuses(&json(&dir, &[])), ["use.ts f: no_difference_seen"]);
    write(&dir, &[("use.ts", &use_.replace("Color(3)", "Color(300)"))]);
    assert_eq!(statuses(&json(&dir, &[])), ["use.ts f: different"]);
    // Which `clamp` it is counts.
    write(&dir, &[("use.ts", use_), ("parse.ts", &parse.replace("Math.max(n, 0)", "Math.min(n, 255)"))]);
    let all = json(&dir, &[]);
    assert!(users(&all).iter().chain(&statuses(&all)).any(|f| f.contains("different")), "{all:#}");
    // Something inside has the name that something outside gets.
    let inner = parse.replace("const n = Number(s);", "const n = [s].map(clamp => Number(clamp))[0];");
    write(&dir, &[("parse.ts", &inner), ("use.ts", &use_.replace("Color(3)", "Color(300)"))]);
    assert!(statuses(&json(&dir, &[])).contains(&"use.ts f: different".to_string()));
}

#[test]
fn tests_change_nothing_in_the_program() {
    let table = "export const names: Record<string, string> = { a: 'A' };\n";
    let old = "import { names } from './table';\nexport function f(k: string) { return names[k] ?? k; }\n";
    let test = "import { names } from './table';\ndescribe('x', () => { names.a = 'B'; });\n";
    for (n, (file, want)) in [("table.test.ts", "a.ts f: different"), ("setup.ts", "a.ts f: not_compared")].into_iter().enumerate() {
        let dir = repository(&format!("loaded{n}"), &[("table.ts", table), ("a.ts", old), (file, test)]);
        write(&dir, &[("a.ts", &old.replace("?? k", "?? ''"))]);
        assert_eq!(statuses(&json(&dir, &[])), [want]);
    }
}

#[test]
fn objects_of_classes_are_compared_by_their_fields() {
    let point = "export class Point {\n  x: number;\n  constructor(x: number) { this.x = x; }\n  far() { return far(this.x); }\n}\nexport function far(x: number) { return x > 100; }\n";
    let old = "import { Point } from './point';\nexport function f(x: number) { return new Point(x * 2); }\nexport function g(x: number) { return [new Point(x)]; }\n";
    let dir = repository("classes-fields", &[("point.ts", point), ("a.ts", old)]);
    write(&dir, &[("a.ts", &old.replace("x * 2", "x + x").replace("Point(x)", "Point(x + 1)"))]);
    assert_eq!(statuses(&json(&dir, &[])), ["a.ts f: no_difference_seen", "a.ts g: different"]);
    // The class does something else now, or uses something that does.
    let new = old.replace("x * 2", "x + x");
    for (changed, seen) in [(point.replace("return far(this.x)", "return !far(this.x)"), true), (point.replace("x > 100", "x > 1e9"), false)] {
        write(&dir, &[("a.ts", &new), ("point.ts", &changed)]);
        let all = json(&dir, &[]);
        // The methods of what `f` gives are called. What is in a list is only looked at.
        assert!(statuses(&all).contains(&"a.ts f: different".to_string()) || !seen && all.to_string().contains("it uses `Point`, which may do something else now"), "{all:#}");
    }
    // What it uses is written in another way, but does the same.
    write(&dir, &[("point.ts", &point.replace("x > 100", "100 < x"))]);
    assert!(statuses(&json(&dir, &[])).contains(&"a.ts f: no_difference_seen".to_string()));
    // Nobody can see `#x`.
    let hidden = "class P { #x: number; constructor(x: number) { this.#x = x; } get() { return this.#x; } }\nexport function f(x: number) { return new P(x); }\n";
    let all = tried("classes-hidden", hidden, &hidden.replace("new P(x)", "new P(x + 1)"));
    assert!(all[0].starts_with("f different ") && all[0].contains("result.get()"), "{all:#?}");
    let all = tried("classes-hidden-same", hidden, &hidden.replace("new P(x)", "new P(0 + x)"));
    assert!(all[0].starts_with("f not_compared it returns a function"), "{all:#?}");
    // A type that contains itself many times.
    let methods: String = (0..30).map(|n| format!("m{n}(): Color; ")).collect();
    let old = format!("interface Color {{ r: number; {methods}}}\nexport function f(c: Color | string) {{ return typeof c === 'string' ? c.length : c.r; }}\n");
    let all = tried("type-large", &old, &old.replace("c.length : c.r", "c.length : c.r + 1"));
    assert!(all[0].starts_with("f different "), "{all:#?}");
}

#[test]
fn methods_of_what_a_function_gives_are_called() {
    let basket = "export class Basket {\n  _items: string[] = [];\n  protected closed = false;\n  constructor(public owner: string) {}\n  put(item: string): boolean { if (this.closed) return false; this._items.push(item); return true; }\n  close(): void { this.closed = true; }\n  get size() { return this._items.length; }\n}\nexport function f(owner: string, items: string[]): Basket | null {\n  if (owner === '-') return null;\n  const b = new Basket(owner);\n  for (const i of items) b.put(i);\n  return b;\n}\n";
    let session = "class Session {\n  private expires: number;\n  constructor(readonly user: string, start: number, minutes: number) { this.expires = start + minutes * 60; }\n  isOpen(now: number): boolean { return now < this.expires; }\n}\nexport function f(user: string, start: number, remember: boolean) {\n  return new Session(user, start, remember ? 1440 : 30);\n}\n";
    let range = "class Range {\n  private cached?: number;\n  constructor(readonly from: number, readonly to: number) {}\n  length(): number { return (this.cached ??= this.to - this.from); }\n}\nexport function f(a: number, b: number) {\n  const range = new Range(a, b);\n  return range;\n}\n";
    let stack = "class Stack<T> {\n  private all: T[] = [];\n  push(x: T): this { this.all.push(x); return this; }\n  pop(): T | undefined { return this.all.pop(); }\n  merge(o: Stack<T>): void { this.all.push(...o.all); }\n}\nexport function f(list: number[]): Stack<number> {\n  const s = new Stack<number>();\n  for (const n of list) s.push(n);\n  return s;\n}\n";
    let job = "class Job {\n  constructor(readonly id: string, private left: number) {}\n  next(): number { return --this.left; }\n  load() { return fetch(this.id); }\n}\nexport function f(id: string, n: number): Job { return new Job(id, n); }\n";
    let limits = "class Limits {\n  constructor(private low: string[], private high: string[]) {}\n  odd(x: number): boolean { return x === 7919 * 7907 && this.low.length > this.high.length; }\n}\nexport function f(a: string[], b: string[]): Limits { return new Limits(a, b); }\n";
    let volume = "class Volume {\n  #changes = 0;\n  private now: number;\n  constructor(private min: number, private max: number) { this.now = max; }\n  get level() { return this.now; }\n  set level(n: number) { this.#changes++; this.now = Math.min(this.max, Math.max(this.min, n)); }\n}\nexport function f(max: number) { return new Volume(5, Math.abs(max) + 20); }\n";
    let long = session.replace("1440 : 30", "90000 : 86400");
    let private = "f not_compared it gives an object that is not the same in what is private";
    let cases = [
        (basket, "  return b;", "  b.close();\n  return b;", "f different ", "result.put("),
        (basket, "b.put(i);", "if (!b.put(i)) break;", "f no_difference_seen", ""),
        (basket, "for (const i of items)", "for (const i of items.slice(1))", "f different ", "result.size"),
        (session, ": 30)", ": 15)", "f different ", "result.isOpen("),
        (session, "remember ? 1440 : 30", "!remember ? 30 : 1440", "f no_difference_seen", ""),
        // What is private is no difference by itself, and nobody says that all is the same.
        (range, "  return range;", "  range.length();\n  return range;", private, ""),
        (range, "new Range(a, b)", "new Range(b, a)", "f different ", ""),
        (stack, "for (const n of list)", "for (const n of list.reverse())", "f different ", ""),
        (stack, "for (const n of list) s.push(n);", "list.forEach(n => s.push(n));", "f no_difference_seen", ""),
        // Hardly any call shows that two of them have changed their places.
        (limits, "new Limits(a, b)", "new Limits(b, a)", private, ""),
        // One of them asks for something outside, so what such an object does is not known by its fields.
        (job, "new Job(id, n)", "new Job(id, 0 + n)", "f not_compared it returns a function", ""),
        (job, "new Job(id, n)", "new Job(id, n + 1)", "f different ", "result.next()"),
        // No number in the code comes near to where they differ. What is private says which ones would.
        (&long, ": 86400)", ": 70000)", "f different ", "result.isOpen("),
        (volume, "new Volume(5", "new Volume(0", "f different ", "result.level = "),
    ];
    std::thread::scope(|s| {
        for part in 0..3 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 3 == part);
            s.spawn(move || mine.for_each(|(n, (old, from, to, want, call))| {
                assert!(old.contains(from), "{old}{from}");
                let all = tried(&format!("result-methods{n}"), old, &old.replace(from, to));
                let f = all.iter().find(|f| f.starts_with("f ")).unwrap_or_else(|| panic!("{old}{all:#?}"));
                assert!(f.starts_with(want) && f.contains(call), "{old}{to}{all:#?}");
            }));
        }
    });
    // Another name for what is private.
    let all = tried("result-methods-name", basket, &basket.replace("_items", "_entries"));
    assert!(!all.iter().any(|f| f.contains(" different ")), "{all:#?}");
}

#[test]
fn what_stays_from_one_call_to_the_next_is_seen() {
    let count = "let last = 0;\nexport function f(prefix: string) {\n  last += 1;\n  return prefix + last;\n}\n";
    let area = "const cache = new Map<string, number>();\nexport function f(w: number, h: number): number {\n  const key = `${w}x${h}`;\n  const known = cache.get(key);\n  if (known !== undefined) return known;\n  cache.set(key, w * h);\n  return w * h;\n}\n";
    let tag = "const TAG = /#(\\w+)/;\nexport function f(text: string) { return TAG.test(text); }\n";
    let load = "const seen = new Map<string, { value: string; at: number }>();\nexport function f(key: string, read: (key: string) => string): string {\n  const old = seen.get(key);\n  if (old && Date.now() - old.at < 5000) return old.value;\n  const value = read(key);\n  seen.set(key, { value, at: Date.now() });\n  return value;\n}\n";
    let namer = "let n = 0;\nlet made = 0;\nexport function f(prefix: string): () => string {\n  made++;\n  let n = 0;\n  return () => `${prefix}${++n}`;\n}\n";
    let locale = "let current = 'en';\nexport function f(next: string): void { if (next === 'de' || next === 'tr') current = next; }\nexport function greet() { return current === 'de' ? 'Hallo' : current === 'tr' ? 'Merhaba' : 'Hello'; }\n";
    let store = "let total = 0;\nlet store: { add(n: number): void; total(): number } | undefined;\nfunction make() { return { add(n: number): void { total += n; }, total(): number { return total; } }; }\nexport function f(): { add(n: number): void; total(): number } {\n  store ??= make();\n  return store;\n}\n";
    let only = "let made = false;\nclass Meter {\n  constructor(private start: number) {}\n  read(): number { return this.start; }\n}\nexport function f(name: string): Meter {\n  if (made) throw new Error(name);\n  made = true;\n  return new Meter(5);\n}\n";
    let once = "let config: { name: string } | undefined;\nexport function f(name: string) { config ??= { name }; return config; }\n";
    let cases = [
        (count, "  last += 1;\n  return prefix + last;", "  last += 2;\n  return prefix + (last - 1);", "f different ", "; f("),
        (count, "  last += 1;\n  return prefix + last;", "  return `${prefix}${++last}`;", "f no_difference_seen", ""),
        (area, "`${w}x${h}`", "`${w}`", "f different ", "; f("),
        (area, "  cache.set(key, w * h);\n", "", "f no_difference_seen", ""),
        (tag, "/;", "/g;", "f different ", "; f("),
        ("const RE = /a/g;\nexport function f(s: string) { return RE.test(s); }\n", "/g", "/", "f different ", "; f("),
        (load, "< 5000", "< 50", "f different ", "wait("),
        (once, "return config;", "return { ...config };", "f no_difference_seen", ""),
        // What two calls gave has to do with each other.
        (namer, "  let n = 0;\n  return", "  n = 0;\n  return", "f different ", "; f("),
        // Another object is no difference, but what it does is one.
        (store, "store ??= make();", "store = make();", "f no_difference_seen", ""),
        (store, "store ??= make();", "total = 0;\n  store = make();", "f different ", ".total()"),
        // It can only be called once. What it gives is used all the same.
        (only, "new Meter(5)", "new Meter(7)", "f different ", "result.read()"),
        // Nobody can see here what it did.
        (locale, "|| next === 'tr'", "", "f not_compared it only leaves something behind for other functions", ""),
        (once, "config ??=", "config =", "f different ", "; f("),
    ];
    std::thread::scope(|s| {
        for part in 0..3 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 3 == part);
            s.spawn(move || mine.for_each(|(n, (old, from, to, want, call))| {
                assert!(old.contains(from), "{old}{from}");
                let all = tried(&format!("stays{n}"), old, &old.replace(from, to));
                assert!(all[0].starts_with(want) && all[0].contains(call), "{old}{to}{all:#?}");
            }));
        }
    });
}

#[test]
fn components_that_pass_on_a_ref() {
    let head = "import * as React from \"react\";\nimport { forwardRef as pass, memo } from \"react\";\nimport { clsx } from \"clsx\";\nimport { twMerge } from \"tailwind-merge\";\nconst cn = (...all: any[]) => twMerge(clsx(all));\n";
    let card = "React.forwardRef<HTMLDivElement, React.HTMLAttributes<HTMLDivElement> & { wide?: boolean }>(({ className, wide, ...props }, ref) => <div ref={ref} className={cn(\"flex p-2\", wide && \"w-full\", className)} {...props} />)";
    let cases = [
        (card.to_string(), card.replace("flex p-2", "p-2 flex"), "A no_difference_seen"),
        (card.to_string(), card.replace("flex p-2", "flex p-3"), "A different "),
        // The `ref` is lost.
        (card.to_string(), card.replace("ref={ref} ", ""), "A different "),
        (card.to_string(), card.replace("<div ref={ref} ", "<div ref={e => { if (typeof ref === 'function') ref(e); }} "), "A not_compared "),
        // It is an ordinary prop with React 19.
        (card.to_string(), "({ className, wide, ref, ...props }: React.ComponentProps<\"div\"> & { wide?: boolean }) => <div ref={ref} className={cn(\"flex p-2\", wide && \"w-full\", className)} {...props} />".into(), "A not_compared it is given its `ref` in another way now"),
        ("memo(function A({ n }: { n: number }) { return <b>{n + 1}</b>; })".into(), "memo(({ n }: { n: number }) => <b>{1 + n}</b>)".into(), "A no_difference_seen"),
        ("memo(({ n }: { n: number }) => <b>{n}</b>)".into(), "({ n }: { n: number }) => <b>{n + 1}</b>".into(), "A different "),
        ("memo(pass<HTMLElement, { n: number }>(({ n }, ref) => <b ref={ref}>{n}</b>))".into(), "React.memo(pass<HTMLElement, { n: number }>(({ n }, ref) => <b ref={ref}>{n * 2}</b>))".into(), "A different "),
        ("pass<HTMLElement, { n: number }>(({ n }, ref) => { const id = React.useId(); return <b ref={ref} id={id}>{n}</b>; })".into(), "pass<HTMLElement, { n: number }>(({ n }, ref) => { const id = React.useId(); return <b ref={ref} id={id}>{n * 2}</b>; })".into(), "A different "),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let (mine, head) = (cases.iter().enumerate().filter(move |c| c.0 % 4 == part), &head);
            s.spawn(move || mine.for_each(|(n, (old, new, want))| {
                let code = |x: &str| format!("{head}export const A = {x};\nA.displayName = \"A\";\n");
                let all = drawn(&format!("passed{n}"), &code(old), &code(new));
                assert!(all.len() == 1 && all[0].starts_with(want), "{old}\n{new}\n{all:#?}");
            }));
        }
    });
    // A second argument says when it is drawn again, and that is not looked at.
    let old = format!("{head}export const A = memo(({{ n }}: {{ n: number }}) => <b>{{n}}</b>, (a, b) => a.n === b.n);\n");
    let dir = repository("passed-memo", &[("a.tsx", &old)]);
    write(&dir, &[("a.tsx", &old.replace("a.n === b.n", "true"))]);
    assert!(!json(&dir, &[]).to_string().contains("no_difference_seen"));
}

#[test]
fn types_are_filled_as_deep_as_they_are() {
    let money = "type Money = { cents: number };\ntype Line = { price: Money };\ntype Cart = { lines: Line[] };\ntype User = { cart: Cart };\ntype Status = 'open' | 'done';\ntype Task = { status: Status };\ntype List = { tasks: Task[] };\ntype Board = { lists: List[] };\ntype Boards = { all: Board[] };\n";
    let node = |n: u32| format!("interface N {{ v: number; {} }}\n", (0..n).map(|i| format!("c{i}?: N; ")).collect::<String>());
    let point = "class Point { x: number; constructor(x: number) { this.x = x; } }\n";
    let cases = [
        (format!("{money}export function f(u: User) {{ let s = 0; for (const l of u.cart.lines) s += l.price.cents; return s; }}\n"), "s +=", "s -=", "f different "),
        (format!("{money}export function f(b: Boards) {{ return b.all.map(b => b.lists.map(l => l.tasks.filter(t => t.status === 'open').length)); }}\n"), "=== 'open'", "!== 'done'", "f no_difference_seen"),
        (format!("{}export function f(x: string | N) {{ return typeof x === 'string' ? x.length : x.v; }}\n", node(12)), ": x.v", ": x.v + 1", "f different "),
        (format!("{}export function f(x: N): number {{ return x.c0?.c0?.c0?.c0 ? x.v : 0; }}\n", node(1)), "? x.v :", "? x.v + 1 :", "f different "),
        (format!("{point}export function f(x: number | Point) {{ return typeof x === 'number' ? x : x.x; }}\n"), ": x.x", ": x.x + 1", "f not_compared a parameter is an object of the class `Point`"),
        (format!("{point}export function f(x: number | Point) {{ return typeof x === 'number' ? x : x.x; }}\n"), "? x :", "? x + 1 :", "f different "),
        // Which one it is counts, and whether it is there.
        ("export function f(a: HTMLElement, b: HTMLElement, on: boolean) { return on ? a : b; }\n".into(), "? a : b", "? b : a", "f different "),
        ("export function f(a: Event, b: Event, cb: (e: Event) => void) { cb(a); }\n".into(), "cb(a)", "cb(b)", "f different "),
        ("export function f(x: { el?: HTMLElement }) { return x.el ? 1 : 2; }\n".into(), "? 1", "? 3", "f different "),
        // These may be texts or functions, and nobody would notice.
        ("import type { Id } from 'pkg';\nexport function f(x: { id: Id }) { return x.id === 'root' ? 1 : 2; }\n".into(), "? 1", "? 3", "f not_compared the type `Id` of a parameter comes from a package"),
        ("import type { Id } from 'pkg';\nexport function f(x: { id: Id; n: number }) { return x.n + 1; }\n".into(), "x.n + 1", "1 + x.n", "f no_difference_seen"),
        ("import type { Id } from 'pkg';\nexport function f(x: { id: Id; n: number }) { return typeof x.id === 'string' ? 1 : x.n; }\n".into(), "? 1", "? 3", "f not_compared the type `Id` of a parameter comes from a package"),
        ("import type { Id } from 'pkg';\nexport function f(x: { id: Id; n: number }) { return { ...x, n: 1 }; }\n".into(), "n: 1", "n: 2", "f not_compared the type `Id` of a parameter comes from a package"),
        ("import type { Handler } from 'pkg';\nexport function f(h: Handler | string) { return typeof h === 'function' ? 1 : 2; }\n".into(), "? 1", "? 3", "f not_compared the type `Handler` of a parameter comes from a package"),
        ("export function mk(n: number) { return n > 1 ? 'a' : 'b'; }\nexport function f(k: ReturnType<typeof mk>) { return k === 'a' ? 1 : 2; }\n".into(), "'a' ? 1 : 2", "'a' ? 3 : 2", "f not_compared a parameter has the type `ReturnType`"),
        // What cannot be made does not matter if nothing looks at it.
        ("export function f(x: { el: HTMLElement | null; n: number }) { return x.n + 1; }\n".into(), "x.n + 1", "1 + x.n", "f no_difference_seen"),
        ("export function f(x: { el: HTMLElement | null; n: number }) { return x.el ? x.el.id : x.n; }\n".into(), "x.el.id : x.n", "x.el.id : 0 + x.n", "f not_compared a parameter has the type `HTMLElement`"),
        ("export async function f(x: { el: HTMLElement; n: number }) { await null; return x.n > 5 ? x.el.id : 1; }\n".into(), "> 5", ">= 6", "f not_compared a parameter has the type `HTMLElement`"),
        ("export async function f(x: { el: HTMLElement; n: number }) { await null; return x.n; }\n".into(), "x.n;", "x.n + 1;", "f different "),
        ("type S = 'a' | 'b' | 'c';\nexport function f(k: Exclude<S, 'c'>) { return k === 'a' ? 1 : 2; }\n".into(), "k === 'a' ? 1 : 2", "k === 'b' ? 2 : 1", "f no_difference_seen"),
        ("type E = { kind: 'a'; n: number } | { kind: 'b'; s: string };\nexport function f(e: Extract<E, { kind: 'a' }>) { return e.n + 1; }\n".into(), "e.n + 1", "1 + e.n", "f no_difference_seen"),
    ];
    for (n, (old, from, to, want)) in cases.iter().enumerate() {
        let all = tried(&format!("deep{n}"), old, &old.replace(from, to));
        assert!(all.len() == 1 && all[0].starts_with(want), "{old}{all:#?}");
    }
}

#[test]
fn what_an_object_hides_is_not_denied() {
    let failed = "export class Failed extends Error { status: number; constructor(status: number, m: string) { super(m); this.status = status; } }\n";
    let unit = "let unit = 'px';\nexport class Size { n: number; constructor(n: number) { this.n = n; } text() { return this.n + unit; } }\n";
    let names = "const names = new Map<number, string>();\nlet next = 0;\nexport class User { id: number; constructor(n: string) { this.id = next++; names.set(this.id, n); } get name() { return names.get(this.id); } }\n";
    let another = "f not_compared it gives an object of another class now";
    let cases = [
        (format!("{failed}export function f(m: string) {{ return new Failed(400, m); }}\n"), "400", "404", "f different "),
        ("export function f(m: string) { return Object.assign(new Error(m), { code: 'A' }); }\n".into(), "'A'", "'B'", "f different "),
        ("export function f(m: string) { return new Error('bad', { cause: m }); }\n".into(), "cause: m", "cause: m + 1", "f different "),
        ("export function f(n: number) { return Object.assign([n], { total: n }); }\n".into(), "total: n", "total: n + 1", "f different "),
        ("export function f(s: string) { return s.match(/a/); }\n".into(), "s.match(/a/)", "/a/.exec(s)", "f no_difference_seen"),
        (format!("{unit}export function f(n: number) {{ unit = 'px'; return new Size(n); }}\n"), "unit = 'px'; return", "unit = 'em'; return", "f different "),
        (format!("{names}export function f(s: string) {{ return new User(s); }}\n"), "User(s)", "User(s + '!')", "f different "),
        // Here nothing changes what the method uses.
        (format!("{unit}export function other() {{ unit = 'em'; }}\nexport function f(n: number) {{ return new Size(n); }}\n"), "Size(n)", "Size(0 + n)", "f no_difference_seen"),
        ("class Pt { x: number; constructor(x: number) { this.x = x; } }\nexport function f(x: number) { return new Pt(x); }\n".into(), "Pt", "Point", another),
    ];
    for (n, (old, from, to, want)) in cases.iter().enumerate() {
        let all = tried(&format!("hides{n}"), old, &old.replace(from, to));
        assert!(all.iter().any(|f| f.starts_with(want)), "{old}{all:#?}");
    }
    // The same name in another file is another class.
    let point = "export class Point { x: number; constructor(x: number) { this.x = x; } size() { return this.x; } }\n";
    let old = "import { Point } from './p1';\nexport function f(x: number) { return new Point(x); }\n";
    let dir = repository("hides-file", &[("p1.ts", point), ("p2.ts", &point.replace("return this.x;", "return this.x * 9;")), ("a.ts", old)]);
    write(&dir, &[("a.ts", &old.replace("p1", "p2"))]);
    assert_eq!(users(&json(&dir, &[])), ["a.ts [f]"]);
    // A class gets something new in another file.
    let old = "import { Config } from './config';\nexport function f(n: number) { return Config.strict && n < 0 ? 0 : n; }\n";
    let dir = repository("hides-static", &[("config.ts", "export class Config { static strict = false; }\n"), ("main.ts", "import { Config } from './config';\nConfig.strict = true;\n"), ("a.ts", old)]);
    write(&dir, &[("a.ts", &old.replace("? 0", "? -1"))]);
    assert!(json(&dir, &[]).to_string().contains("another file may change `Config`"));
}

#[test]
fn circles_are_loaded_in_an_order_that_works() {
    let a = "import { TABLE } from './b';\nconst START = 10;\nexport const make = (n: number) => n * START;\nexport function f(k: string) { return TABLE.x + k.length; }\n";
    let dir = repository("circle-order", &[("a.ts", a), ("b.ts", "import { make } from './a';\nexport const TABLE = { x: make(1) };\n")]);
    write(&dir, &[("a.ts", &a.replace("TABLE.x + k.length", "k.length + TABLE.x"))]);
    assert!(["a.ts f: no_difference_seen", "a.ts f: same"].contains(&statuses(&json(&dir, &[]))[0].as_str()), "{:#}", json(&dir, &[]));
    let shape = "import { Circle } from './circle';\nexport class Shape { n: number; constructor(n: number) { this.n = n; } }\nexport function make(n: number): Shape { return new Circle(n); }\n";
    let dir = repository("circle-extends", &[("shape.ts", shape), ("circle.ts", "import { Shape } from './shape';\nexport class Circle extends Shape { round = true; }\n")]);
    write(&dir, &[("shape.ts", &shape.replace("new Circle(n)", "new Circle(n + 1)"))]);
    assert_eq!(statuses(&json(&dir, &[])), ["shape.ts make: different"]);
    // `scale` is an import in one place and a parameter in another.
    let a = "import { scale } from './b';\nimport { other } from './c';\nexport const K = 2;\nexport function f(xs: number[]) { const y = scale(3); return xs.map(scale => scale + y).concat(other(1)); }\n";
    let b = "export function scale(n: number) { return n * 2; }\n";
    let c = "import { K } from './a';\nfunction scale(n: number) { return n * 100; }\nexport function other(n: number) { return scale(n) + K; }\n";
    let dir = repository("circle-shadow", &[("a.ts", a), ("b.ts", b), ("c.ts", c)]);
    write(&dir, &[("a.ts", &a.replace("other(1)", "[other(1)]")), ("b.ts", &b.replace("n * 2", "n * 3"))]);
    assert!(statuses(&json(&dir, &[])).contains(&"a.ts f: different".to_string()));
}

#[test]
fn names_are_looked_up_where_they_are_used() {
    // `rate` is a parameter in one place, a variable of a block in another, and the import in a third.
    let old = "import { rate } from './rate';\nexport function f(n: number) { const g = (rate: number) => rate + 1; if (n > 5) { const rate = 7; return g(rate); } return rate * n; }\nexport function h(rate: number) { return `${rate}!`; }\n";
    let rate = "export const rate = 3;\n";
    let dir = repository("scopes", &[("a.ts", old), ("rate.ts", rate)]);
    write(&dir, &[("rate.ts", &rate.replace('3', "4"))]);
    // `h` has nothing to do with it.
    let all = json(&dir, &[]);
    assert!(all.to_string().contains("\"f\"") && !all.to_string().contains("\"h\""), "{all:#}");
    write(&dir, &[("a.ts", &old.replace("rate + 1", "1 + rate")), ("rate.ts", rate)]);
    assert!(["a.ts f: same", "a.ts f: no_difference_seen"].contains(&statuses(&json(&dir, &[]))[0].as_str()));
    // A `var` of a block belongs to the function, also before it.
    let old = "const x = 1;\nexport function f(on: boolean) { if (on) { var x = 5; } return `${x}`; }\n";
    assert!(tried("scopes-var", old, &old.replace("`${x}`", "`${x ?? 0}`"))[0].starts_with("f different on = false"));
    // The name of a function or class is known around it, that of an expression only inside.
    let old = "const size = 2;\nexport function f(s: string) { const g = function size(n: number): string { return n > 0 ? s + size(n - 1) : ''; }; return g(size) + inner(); function inner() { return 'x'; } }\n";
    assert_eq!(tried("scopes-named", old, &old.replace("g(size) + inner()", "`${g(size)}${inner()}`")), ["f no_difference_seen"]);
}

#[test]
fn what_a_second_look_found() {
    let kinds = "class Money { cents: number; constructor(c: number) { this.cents = c; } }\n";
    let people = "interface User { name: string; manager?: User; friends: User[]; posts: Post[]; comments: Comment[]; team: Team }\ninterface Post { title: string; author: User; comments: Comment[]; team: Team }\ninterface Comment { text: string; author: User; post: Post; replies: Comment[] }\ninterface Team { name: string; members: User[]; posts: Post[]; parent: Team | null }\n";
    let cases = [
        // Calls after an `await` belong to the run that they were made in.
        ("export async function f(id: string, load: (s: string) => Promise<string>, log: (s: string) => void) { const a = await load(id); log(a); await load(a); log('done'); return a; }\n".into(), "'done'", "'saved'", "f different "),
        ("export async function f(xs: number[], save: (x: number) => Promise<void>) { for (const x of xs) { if (x > 0) await save(x); } }\n".into(), "if (x > 0) await save(x);", "await (x > 0 ? save(x) : undefined);", "f no_difference_seen"),
        (format!("{kinds}type Cell = string | number | Money | null;\nexport function f(c: Exclude<Cell, null>) {{ return typeof c === 'string' ? 't' : typeof c === 'number' ? 'n' : 'money'; }}\n"), "'money'", "'cash'", "f different "),
        ("export function f(c: Exclude<{ a?: string } | { b: number }, { a: string }>) { return 'b' in c ? 1 : 2; }\n".into(), ": 2", ": 3", "f different "),
        // The default of a parameter does not know the variables of the body.
        ("const width = 10;\nexport function f(s: string, to = width) { if (s) { var width = s.length; return `${to - width}${s}`; } return `${to}`; }\n".into(), "width = 10", "width = 12", "f different "),
        // A type with many others in it, each with all of the others.
        (format!("{people}export function f(u: User) {{ return u.manager ? u.manager.name.trim() : 'nobody'; }}\n"), "trim()", "trim() + '!'", "f different "),
        (format!("{people}export function f(u: User) {{ return u.friends.flatMap(f => f.posts.map(p => p.title)).join(); }}\n"), "p.title", "p.title + '!'", "f different "),
        ("type E = { k: 'num'; n: number } | { k: 'add' | 'mul'; l: E; r: E };\nexport function f(e: E): number { return e.k === 'num' ? e.n : e.k === 'add' ? f(e.l) + f(e.r) : f(e.l) * f(e.r); }\n".into(), "* f(e.r)", "- f(e.r)", "f different "),
        // This one grows with every step.
        ("interface N<T> { v: T; next?: N<N<T>>; other?: N<[T, T, N<T>]> }\nexport function f(x: N<number>) { return `${x.v}`; }\n".into(), "`${x.v}`", "`${x.v}!`", "f different "),
        ("type P = number | [P, P];\nexport function f(x: P) { return `${Array.isArray(x) ? 'l' : 'n'}`; }\n".into(), "Array.isArray(x) ? 'l' : 'n'", "typeof x === 'number' ? 'n' : 'l'", "f no_difference_seen"),
        // What a class gets while the file is loaded.
        ("class Config { static flags = new Set<string>(); }\nConfig.flags.add('x');\nexport function f(n: number) { return Config.flags.has('x') && n < 0 ? `${n}` : ''; }\n".into(), "`${n}`", "`${n}!`", "f different "),
        ("class Ticket { label: string; static made = 0; constructor(l: string) { this.label = l; ++Ticket.made; } total() { return Ticket.made; } }\nexport function f(l: string) { return new Ticket(l); }\n".into(), "{ return new Ticket(l)", "{ new Ticket('x'); return new Ticket(l)", "f different "),
        ("const all = new Map<string, string[]>([['a', []]]);\nclass Item { l: string; constructor(l: string) { this.l = l; all.get('a')!.push(l); } count() { return all.get('a')!.length; } }\nexport function f(l: string) { return new Item(l); }\n".into(), "{ return new Item(l)", "{ new Item('x'); return new Item(l)", "f different "),
        // It may be the same one, but which class has it is not known.
        ("export function f(els: HTMLElement[], active: HTMLElement) { return els.map(e => e === active ? 'on' : 'off'); }\n".into(), "'on'", "'ON'", "f different "),
        ("class Level { n: number; constructor(n: number) { this.n = n; } static HIGH = new Level(2); }\nexport function f(l: Level) { return l === Level.HIGH ? 'high' : 'low'; }\n".into(), "'high'", "'HIGH'", "f not_compared a parameter is an object of the class `Level`"),
        ("export function f(n: number) { return n + 1; }\nf.unit = 'px';\nexport const g = () => fetch;\n".into(), "'px'", "'em'", ""),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, (old, from, to, want))| {
                assert!(old.contains(from), "{old}{from}");
                let dir = repository(&format!("second{n}"), &[("a.ts", old)]);
                write(&dir, &[("a.ts", &old.replace(from, to))]);
                let all = json(&dir, &[]);
                let found = all["files"][0]["functions"].as_array().unwrap().iter().any(|f| format!("{} {} {}", f["name"], f["status"], f["reason"].as_str().unwrap_or_default()).replace('"', "").starts_with(want));
                assert!(found || want.is_empty(), "{old}{to}{all:#}");
            }));
        }
    });
    let head = "import * as React from \"react\";\nimport { clsx } from \"clsx\";\nimport { twMerge } from \"tailwind-merge\";\nimport * as P from \"@radix-ui/react-dialog\";\ntype D = React.HTMLAttributes<HTMLDivElement>;\n";
    let (same, other, unsure) = ("A no_difference_seen", "A different ", "A not_compared it draws the same, but in another way");
    let cases = [
        // `ref` and `key` are never among the other props.
        ("const A = React.forwardRef<HTMLDivElement, D>(({ className, ...props }, ref) => <div ref={ref} className={className} {...props} />);", "const A = React.forwardRef<HTMLDivElement, D>(({ className, ...props }, ref) => <div {...props} ref={ref} className={className} />);", same),
        ("function A({ id, ...props }: D) { return <li key={id} {...props} />; }", "function A({ id, ...props }: D) { return <li {...props} key={id} />; }", same),
        ("const A = React.forwardRef<HTMLDivElement, D>((p, ref) => ref ? <b ref={ref} /> : <i />);", "const A = React.forwardRef<HTMLDivElement, D>((p, ref) => ref ? <b ref={ref} /> : <u />);", other),
        ("const A = React.forwardRef<HTMLDivElement, D>((p, ref) => typeof ref === \"function\" ? <b ref={ref} /> : <i />);", "const A = React.forwardRef<HTMLDivElement, D>((p, ref) => typeof ref === \"function\" ? <b ref={ref} /> : <u />);", "A not_compared it asks what kind of `ref` it is given"),
        // The name of a part of a package is only for tools.
        ("const A = React.forwardRef<HTMLDivElement, D>((p, ref) => <P.Overlay ref={ref} className=\"a\" {...p} />);\nA.displayName = P.Overlay.displayName;", "const A = React.forwardRef<HTMLDivElement, D>((p, ref) => <P.Overlay ref={ref} className=\"b\" {...p} />);\nA.displayName = P.Overlay.displayName;", other),
        ("function A({ size }: { size?: string }) { return <b>{size}</b>; }\nA.defaultProps = { size: \"m\" };", "function A({ size }: { size?: string }) { return <b>{size}</b>; }\nA.defaultProps = { size: \"l\" };", "A not_compared what is put on `A` has changed"),
        ("function A() { return <b className={twMerge(\"p-2\", \"p-4\", \"p-2\")} />; }", "function A() { return <b className={twMerge(\"p-4\", \"p-2\", \"p-4\")} />; }", unsure),
        ("function A({ className }: D) { return <div className={twMerge(\"p-2\", className)}><b className={clsx(\"p-2\", className)} /></div>; }", "function A({ className }: D) { return <div className={twMerge(\"p-2\", className)}><b className={twMerge(\"p-2\", className)} /></div>; }", unsure),
        ("function A({ style }: D) { return style?.backdropFilter ? <b /> : <i />; }", "function A({ style }: D) { return style?.backdropFilter ? <u /> : <i />; }", other),
    ];
    std::thread::scope(|s| {
        for part in 0..3 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 3 == part);
            s.spawn(move || mine.for_each(|(n, (old, new, want))| {
                let code = |x: &str| format!("{head}{x}\nexport {{ A }};\n");
                let all = drawn(&format!("second-drawn{n}"), &code(old), &code(new));
                assert!(all.len() == 1 && all[0].starts_with(want), "{old}\n{new}\n{all:#?}");
            }));
        }
    });
    // `{ max }` gets another name if both files have one.
    let a = "import { g } from './b';\nconst { max } = { max: 3 };\nexport function f(n: number) { return n > max ? 'big' : g(n); }\n";
    let dir = repository("second-circle", &[("a.ts", a), ("b.ts", "import { f } from './a';\nconst { max } = { max: 7 };\nexport const g = (n: number): string => n > max ? f(1) : 'small';\n")]);
    write(&dir, &[("a.ts", &a.replace("'big'", "'BIG'"))]);
    assert!(statuses(&json(&dir, &[])).contains(&"a.ts f: different".to_string()));
    // Nested blocks change things as well.
    let old = "import { Config } from './config';\nexport function f(n: number) { return Config.strict && n < 0 ? 0 : n; }\n";
    let dir = repository("second-static", &[("config.ts", "export class Config { static strict = false; }\n"), ("main.ts", "import { Config } from './config';\nif (Date.now() > 0) { Config.strict = true; }\n"), ("a.ts", old)]);
    write(&dir, &[("a.ts", &old.replace("? 0", "? -1"))]);
    assert!(json(&dir, &[]).to_string().contains("another file may change `Config`"));
}

#[test]
fn what_a_third_look_found() {
    let item = "interface Item { id: number }\n";
    let money = "const formatter = new Intl.NumberFormat('en-US');\nconst UNITS: Record<string, number> = { em: 16 };\nfunction convert(all: Record<string, number>, k: string, n: number) { return all[k] * n; }\nclass Money { v: number; constructor(v: number) { this.v = v; } toString() { return formatter.format(convert(UNITS, 'em', this.v)); } }\n";
    let action = "interface Add { type: 'add'; n: number }\ninterface Remove { type: 'remove'; id: string }\ninterface Clear { type: 'clear' }\ntype Action = Add | Remove | Clear;\n";
    // So much of it that its parts are only looked up when they are needed.
    let rest: String = (0..70).map(|n| format!("interface R{n} {{ a: string; b: number; c: boolean; d: string[]; e: number[] }}\n")).collect::<String>() + "interface Rest { " + &(0..70).map(|n| format!("r{n}: R{n}; ")).collect::<String>() + "}\n";
    let (same, other) = ("f no_difference_seen", "f different ");
    let cases = [
        // What is called while the file is loaded gives them their values.
        ("let ready = false;\nfunction init() { ready = true; }\ninit();\nexport function f(s: string) { return ready ? s.trim() : s; }\n".to_string(), "s.trim()", "s.trimEnd()", other),
        ("const table = new Map<string, number>();\nfunction register(k: string, v: number) { table.set(k, v); }\nregister('a', 1);\nexport function f(s: string) { return `${s}${table.get('a') ?? 'none'}`; }\n".into(), "?? 'none'", "?? 'nothing'", same),
        ("class Theme { static dark = false; static use(d: boolean) { this.dark = d; } }\nTheme.use(true);\nexport function f(s: string) { return Theme.dark ? `${s}d` : s; }\n".into(), "`${s}d`", "`${s}D`", other),
        // The same object twice.
        (format!("{item}export function f(list: Item[], item: Item) {{ return list.includes(item) ? list.filter(i => i !== item) : [...list, item]; }}\n"), "list.filter(i => i !== item)", "[]", other),
        ("export function f(active: Element | null, el: HTMLElement) { return active === el ? 'on' : 'off'; }\n".into(), "'on'", "'ON'", other),
        // Under another name.
        ("class Pool { static items: string[] = []; l: string; constructor(l: string) { this.l = l; } get size() { return Pool.items.length; } }\nexport function f(l: string) { const { items } = Pool; items.push(l); return new Pool(l); }\n".into(), "items.push(l);", "items.push(l, l);", other),
        (format!("{money}export function f(v: number) {{ return new Money(v + 1); }}\n"), "v + 1", "1 + v", same),
        (format!("{action}{rest}interface State {{ rest: Rest; box: {{ b: {{ act: Exclude<Action, {{ type: 'clear' }}> }} }} }}\nexport function f(s: State) {{ return s.box.b.act.type === 'add' ? 1 : 2; }}\n"), "=== 'add' ? 1 : 2", "=== 'remove' ? 2 : 1", same),
        (format!("{action}export function f(t: Action['type']) {{ return t === 'add' ? 'A' : t === 'remove' ? 'R' : 'C'; }}\n"), "t === 'add' ? 'A' : t === 'remove' ? 'R' : 'C'", "t === 'clear' ? 'C' : t === 'remove' ? 'R' : 'A'", same),
        // Another name for a type that contains itself.
        ("interface N { v: number; children: N[] }\nexport function f(n: N): number { return n.v + n.children.length; }\n".into(), "N", "TreeNode", same),
        ("interface N { v: number; children: N[] }\nexport function f(n: N): number { return n.v + n.children.length; }\n".into(), "children: N[] }\nexport function f(n: N): number { return n.v + n.children.length", "children: N[]; more?: string }\nexport function f(n: N): number { return n.children.length + n.v", same),
        ("interface N { v: number; children: N[] }\nexport function f(n: N): number { return n.v + n.children.length; }\n".into(), "v: number; children: N[] }\nexport function f(n: N): number { return n.v + n.children.length", "v: string; children: N[] }\nexport function f(n: N): number { return n.children.length + n.v", "f not_compared the parameters have other types now"),
        ("export async function f(id: string, load: (id: string) => Promise<File>) { await load(id); return id; }\n".into(), "return id;", "return id + '!';", other),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, (old, from, to, want))| {
                assert!(old.contains(from), "{old}{from}");
                let dir = repository(&format!("third{n}"), &[("a.ts", old)]);
                write(&dir, &[("a.ts", &old.replace(from, to))]);
                let all = json(&dir, &[]);
                let found: Vec<String> = all["files"][0]["functions"].as_array().unwrap().iter().map(|f| format!("{} {} {}", f["name"], f["status"], f["reason"].as_str().unwrap_or_default()).replace('"', "")).collect();
                assert!(found.iter().any(|f| f.starts_with(want)), "{}{to}{found:#?}{}", &old[..old.len().min(900)], all["files"][0]["functions"]);
            }));
        }
    });
    // A static method that another file calls while it is loaded.
    let a = "import { Theme } from './theme';\nexport function f(s: string) { return Theme.dark ? `${s}d` : s; }\n";
    let theme = "export class Theme { static dark = false; static use(d: boolean) { this.dark = d; } }\n";
    let dir = repository("third-static", &[("theme.ts", theme), ("main.ts", "import { Theme } from './theme';\nTheme.use(true);\n"), ("a.ts", a)]);
    write(&dir, &[("a.ts", &a.replace("`${s}d`", "`${s}D`"))]);
    assert!(json(&dir, &[]).to_string().contains("another file may change `Theme`"));
    // The same through a function that it exports.
    let a = "const table = new Map<string, number>();\nexport function register(k: string, v: number) { table.set(k, v); }\nexport function f(k: string) { return table.has(k) ? `${k}!` : k; }\n";
    let dir = repository("third-register", &[("a.ts", a), ("main.ts", "import { register } from './a';\nregister('a', 1);\n")]);
    write(&dir, &[("a.ts", &a.replace("`${k}!`", "`${k}?`"))]);
    assert!(json(&dir, &[]).to_string().contains("another file may change `table`"));
    // Something new that a function gives may be changed.
    let old = "function raw(n: number) { return { n }; }\nclass Box { n: number; constructor(n: number) { this.n = n; } twice() { const r = raw(this.n); r.n *= 2; return r.n; } }\nexport function f(n: number) { return new Box(n + 1); }\n";
    assert_eq!(tried("third-raw", old, &old.replace("n + 1", "1 + n")), ["f no_difference_seen"]);
    // But not if it is something that stays.
    let old = "const items: string[] = [];\nfunction all() { return items; }\nclass Pool { l: string; constructor(l: string) { this.l = l; } get size() { return items.length; } }\nexport function f(l: string) { all().push(l); return new Pool(l); }\n";
    assert!(tried("third-all", old, &old.replace("push(l)", "push(l, l)"))[0].starts_with("f different "));
}

#[test]
fn what_is_asked_outside_is_written_down() {
    let head = "import { format } from 'date-fns';\nimport prisma from 'prisma';\nimport * as bcrypt from 'bcrypt';\nimport { track } from './track-package';\n".replace("./track-package", "track");
    let (same, other, uses) = ("f no_difference_seen", "f different ", "f not_compared it uses `");
    let cases = [
        // What it is asked, and what it gives as it is.
        ("(d: Date) { return format(d, 'yyyy-MM-dd'); }", "(d: Date) { const s = format(d, 'yyyy-MM-dd'); return s; }", same),
        ("(d: Date) { return format(d, 'yyyy-MM-dd'); }", "(d: Date) { return format(d, 'yyyy-MM-DD'); }", other),
        ("(id: number) { return prisma.user.findMany({ where: { id } }); }", "(id: number) { return prisma.user.findMany({ where: { id: id + 1 } }); }", other),
        ("(id: number) { return prisma.user.findMany({ where: { id } }); }", "(id: number) { return prisma.user.findFirst({ where: { id } }); }", other),
        ("(s: string) { track('open', s); return s; }", "(s: string) { track('close', s); return s; }", other),
        ("(s: string) { track('open', s); return s; }", "(s: string) { return s; }", other),
        ("(s: string) { localStorage.setItem('k', s.trim()); }", "(s: string) { localStorage.setItem('k', s); }", other),
        ("(s: string) { localStorage.setItem('k', `${s}!`); }", "(s: string) { localStorage.setItem('k', s + '!'); }", same),
        ("(s: string, save: (x: unknown) => void) { save(format(new Date(s), 'P')); }", "(s: string, save: (x: unknown) => void) { save(format(new Date(s), 'p')); }", other),
        ("(url: string) { return fetch(`${url}/a`); }", "(url: string) { return fetch(url + '/b'); }", other),
        ("(n: number) { return Math.floor(Math.random() * n); }", "(n: number) { return Math.floor(n * Math.random()); }", same),
        ("(n: number) { return Math.floor(Math.random() * n); }", "(n: number) { return Math.ceil(Math.random() * n); }", other),
        ("(d: Date) { return [format(d, 'P'), format(d, 'P')]; }", "(d: Date) { const s = format(d, 'P'); return [s, s]; }", "f not_compared it asks for the same in another order, or not as often"),
        // Now and then a call fails.
        ("(s: string) { try { track(s); return 0; } catch { return 1; } }", "(s: string) { try { track(s); return 0; } catch { return 2; } }", other),
        ("(s: string) { try { h(s); return 0; } catch { return 1; } }\nfunction h(s: string) { track(s); }", "(s: string) { try { h(s); return 0; } catch { return 2; } }\nfunction h(s: string) { track(s); }", other),
        ("(s: string, g: () => void) { try { track(s); g(); } finally { } }", "(s: string, g: () => void) { try { track(s); } finally { g(); } }", other),
        ("(s: string) { track(s); try { return JSON.parse(s); } catch { return null; } }", "(s: string) { track(s); try { const r = JSON.parse(s); return r; } catch { return null; } }", same),
        ("(s: string) { for (let i = 0; i < 400; i++) track(i); }", "(s: string) { for (let i = 0; i < 401; i++) track(i); }", other),
        ("(n: number): any { if (n > 0) { const r = f(n - 1); return r ? 1 : 2; } return format(n); }", "(n: number): any { if (n > 0) { const r = f(n - 1); return r ? 1 : 3; } return format(n); }", "f not_compared before: it uses `format`, and calls itself"),
        ("(xs: number[]) { return format(xs); }", "(xs: number[]) { return xs.reduce((a, b) => a + b, 0); }", "f not_compared only one of them gives what something from outside gives"),
        // As soon as something looks at the answer, nothing is known.
        ("(d: Date) { return format(d, 'P') === '' ? 1 : 2; }", "(d: Date) { return format(d, 'P') === '' ? 3 : 2; }", uses),
        ("(d: Date) { return format(d, 'P') + '!'; }", "(d: Date) { return format(d, 'P') + '?'; }", uses),
        ("(d: Date) { const s = format(d, 'P'); return s ? s : 'none'; }", "(d: Date) { const s = format(d, 'P'); return s ? s : 'nothing'; }", uses),
        ("(p: string) { return bcrypt.compare(p, 'x') ? 1 : 2; }", "(p: string) { return bcrypt.compare(p, 'x') ? 3 : 2; }", uses),
        ("(d: Date) { return [d].map(d => format(d, 'P')).includes('') ? 1 : 2; }", "(d: Date) { return [d].map(d => format(d, 'P')).includes('') ? 3 : 2; }", uses),
        ("(d: Date) { const get = () => format(d, 'P'); return get() ? 1 : 2; }", "(d: Date) { const get = () => format(d, 'P'); return get() ? 3 : 2; }", uses),
        ("(d: Date) { return help(d) ? 1 : 2; }\nfunction help(d: Date) { return format(d, 'P'); }", "(d: Date) { return help(d) ? 3 : 2; }\nfunction help(d: Date) { return format(d, 'P'); }", uses),
        ("(s: string) { fetch(s).then(r => r.json()); return s; }", "(s: string) { fetch(s).then(r => r.text()); return s; }", uses),
        ("(s: string) { setTimeout(() => track(s), 100); }", "(s: string) { setTimeout(() => track(s), 200); }", other),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let (mine, head) = (cases.iter().enumerate().filter(move |c| c.0 % 4 == part), &head);
            s.spawn(move || mine.for_each(|(n, (old, new, want))| {
                let all = tried(&format!("outside{n}"), &format!("{head}export function f{old}\n"), &format!("{head}export function f{new}\n"));
                let f: Vec<_> = all.iter().filter(|f| f.starts_with("f ")).collect();
                assert!(f.len() == 1 && f[0].starts_with(want), "{old}\n{new}\n{all:#?}");
            }));
        }
    });
    // Another package with a function of the same name, and what is said about it.
    let old = "import { format } from 'date-fns';\nexport function f(d: Date) { return format(d, 'P'); }\n";
    let dir = repository("outside-package", &[("a.ts", old)]);
    write(&dir, &[("a.ts", &old.replace("format(d, 'P')", "format(d, 'p')"))]);
    let (all, text) = (json(&dir, &[]), run(&dir, &[]).1);
    assert_eq!(all["files"][0]["functions"][0]["not_called"], serde_json::json!(["format"]));
    assert!(text.contains("; `format` only written down, not called"), "{text}");
    write(&dir, &[("a.ts", &old.replace("date-fns", "dayjs").replace("return format", "return  format").replace("(d: Date) {", "(d: Date) { void 0;"))]);
    let all = json(&dir, &[]);
    assert!(!all.to_string().contains("no_difference_seen"), "{all:#}");
}

#[test]
fn calls_may_fail() {
    let given = [
        // Nobody waits any more.
        ("async function f(s: string, g: (s: string) => Promise<void>) { await g(s); return 1; }", "async function f(s: string, g: (s: string) => Promise<void>) { g(s); return 1; }", "f different"),
        ("async function f(s: string) { await prisma.a.del(s); return 1; }", "async function f(s: string) { prisma.a.del(s); return 1; }", "f different"),
        ("async function f(s: string, log: (s: string) => void) { const x = await prisma.a.find(s); log(s); return x; }", "async function f(s: string, log: (s: string) => void) { log(s); const x = await prisma.a.find(s); return x; }", "f different"),
        ("async function f(s: string) { return await prisma.a.find(s); }", "async function f(s: string) { return prisma.a.find(s); }", "f no_difference_seen"),
        ("async function f(s: string) { try { return await prisma.a.find(s); } catch { return 1; } }", "async function f(s: string) { try { return prisma.a.find(s); } catch { return 1; } }", "f different"),
        // What happens then.
        ("function f(s: string, g: (s: string) => number) { try { return g(s); } catch { return 1; } }", "function f(s: string, g: (s: string) => number) { try { return g(s); } catch { return 2; } }", "f different"),
        ("function f(s: string, g: (s: string) => Promise<number>) { return g(s).catch(() => 1); }", "function f(s: string, g: (s: string) => Promise<number>) { return g(s).catch(() => 2); }", "f different"),
        ("function f(s: string, g: (s: string) => Promise<void>) { g(s); }", "function f(s: string, g: (s: string) => Promise<void>) { void g(s); }", "f no_difference_seen"),
        // Many calls.
        ("function f(g: (n: number) => void) { for (let i = 0; i < 400; i++) g(i); }", "function f(g: (n: number) => void) { for (let i = 0; i < 401; i++) g(i); }", "f different"),
    ];
    let head = "import prisma from 'prisma';\n";
    std::thread::scope(|s| {
        for part in 0..3 {
            let mine = given.iter().enumerate().filter(move |c| c.0 % 3 == part);
            s.spawn(move || mine.for_each(|(n, (old, new, want))| {
                let all = tried(&format!("fails{n}"), &format!("{head}export {old}\n"), &format!("{head}export {new}\n"));
                assert!(all.len() == 1 && all[0].starts_with(want), "{old}\n{new}\n{all:#?}");
            }));
        }
    });
    let all = tried("fails-said", &format!("export {}\n", given[5].0), &format!("export {}\n", given[5].1));
    assert!(all[0].contains("1 after g(\"") && all[0].contains("2 after g(\"") && all[0].contains("\") failed"), "{all:#?}");
}

#[test]
fn long_texts_arrive_as_they_are() {
    let text = "ğ─😀".repeat(40_000);
    let code = |more: &str| format!("export function f(n: number) {{ {more}return \"{text}\" + n; }}\n");
    assert_eq!(tried("long-text", &code(""), &code("void 0; ")), ["f no_difference_seen"]);
}

#[test]
fn what_a_review_of_outside_calls_found() {
    let head = "import { format, nanoid } from 'date-fns';\nimport prisma from 'prisma';\nimport { track } from 'track';\n";
    let cases = [
        // What the project's own functions do with an answer is not known.
        ("function found(u: unknown) { if (!u) throw new Error('none'); return u; }\nexport async function f(id: number) { return found(await prisma.user.find(id)); }", "function found(u: unknown) { if (!u) throw new Error('none'); return u; }\nexport async function f(id: number) { return await prisma.user.find(id); }", "f not_compared"),
        ("export async function f(ids: number[]) { const out = []; for (const id of ids) out.push(await prisma.user.find(id)); return out.filter(Boolean); }", "export async function f(ids: number[]) { const out = []; for (const id of ids) out.push(await prisma.user.find(id)); return out; }", "f not_compared"),
        ("export function f(d: Date, open: Map<string, number>, closed: Map<string, number>) { return open.get(format(d, 'P')); }", "export function f(d: Date, open: Map<string, number>, closed: Map<string, number>) { return closed.get(format(d, 'P')); }", "f not_compared"),
        ("export function f(d: Date, show = (s: string) => s === '' ? 'none' : 'some') { return show(format(d, 'P')); }", "export function f(d: Date, show = (s: string) => s === '' ? 'nothing' : 'some') { return show(format(d, 'P')); }", "f not_compared"),
        ("export function f(d: Date, show: (s: string) => string) { { const show = (s: string) => s === '' ? 1 : 2; return show(format(d, 'P')); } }", "export function f(d: Date, show: (s: string) => string) { { const show = (s: string) => s === '' ? 1 : 3; return show(format(d, 'P')); } }", "f not_compared"),
        // Which error it is.
        ("export async function f(s: string) { try { await prisma.a.add(s); return 'ok'; } catch (e: any) { if (e.code === 'P2002') return 'exists'; throw e; } }", "export async function f(s: string) { try { await prisma.a.add(s); return 'ok'; } catch (e: any) { if (e.code === 'P2002') return 'taken'; throw e; } }", "f different"),
        ("export async function f(s: string, g: (s: string) => Promise<number>) { try { return await g(s); } catch (e: any) { return e.status === 404 ? null : -1; } }", "export async function f(s: string, g: (s: string) => Promise<number>) { try { return await g(s); } catch (e: any) { return e.status === 404 ? 0 : -1; } }", "f different"),
        ("export async function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { try { await g(s); } catch {} log('done'); }", "export async function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { try { g(s); } catch {} log('done'); }", "f different"),
        ("export async function f(s: string, g: (s: string) => Promise<number>) { try { return await g(s); } catch { return (await g(s)) + 1; } }", "export async function f(s: string, g: (s: string) => Promise<number>) { try { return await g(s); } catch { return await g(s); } }", "f different"),
        // Many calls do not keep it from getting to the end.
        ("export async function f(n: number) { await prisma.a.do(0); await prisma.a.do(1); await prisma.a.do(2); await prisma.a.do(3); await prisma.a.do(4); await prisma.a.do(5); await prisma.a.do(6); await prisma.a.do(7); return n > 100 ? 1 : 2; }", "export async function f(n: number) { await prisma.a.do(0); await prisma.a.do(1); await prisma.a.do(2); await prisma.a.do(3); await prisma.a.do(4); await prisma.a.do(5); await prisma.a.do(6); await prisma.a.do(7); return n >= 100 ? 1 : 2; }", "f different"),
        ("export function f(g: (n: number) => void) { for (let i = 0; i < 400; i++) g(i); }", "export function f(g: (n: number) => void) { for (let i = 0; i < 400; i++) g(i === 350 ? 0 : i); }", "f different"),
        // Two answers of the same call are not the same.
        ("export function f() { const id = nanoid(), parent = nanoid(); return { id, parent }; }", "export function f() { const id = nanoid(), parent = nanoid(); return { id, parent: id }; }", "f not_compared it gives another answer of the same call"),
        ("export async function f(id: number) { await prisma.log.create({ id, kind: 'read' }); return prisma.user.find(id); }", "export async function f(id: number) { await prisma.log.create({ id, kind: 'write' }); return prisma.user.find(id); }", "f different"),
        ("export function f(id: number) { prisma.log.create({ id, kind: 'read' }); return prisma.user.find(id); }", "export function f(id: number) { return prisma.user.find(id); }", "f different"),
        // Harmless changes.
        ("export async function f(id: number) { await prisma.log.create({ id }); return prisma.user.find(id); }", "export async function f(id: number) { await writeLog(id); return prisma.user.find(id); }\nasync function writeLog(id: number) { await prisma.log.create({ id }); }", "f no_difference_seen"),
        ("function clean(s: string) { return s.trim(); }\nexport async function f(s: string) { const id = await clean(s); return await prisma.a.find(id); }", "function clean(s: string) { return s.trim(); }\nexport async function f(s: string) { const id = clean(s); return await prisma.a.find(id); }", "f no_difference_seen"),
        ("export async function f(s: string) { const n = Math.random(); await prisma.a.add(s); return n; }", "export async function f(s: string) { await prisma.a.add(s); const n = Math.random(); return n; }", "f no_difference_seen"),
        ("export function f(u: string) { return fetch(u); }", "export async function f(u: string) { return fetch(u); }", "f not_compared one of them always gives a promise"),
        ("export function f(s: string) { window.localStorage.setItem('k', s); }", "export function f(s: string) { localStorage.setItem('k', s); }", "f no_difference_seen"),
        ("export function f(s: string) { return Promise.all([fetch(s), prisma.a.find(s)]); }", "export function f(s: string) { return Promise.all([fetch(s), prisma.a.find(s + 1)]); }", "f different"),
        // Nobody takes care of an error any more.
        ("export async function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { try { await save(s, g); } catch {} log('done'); }\nasync function save(s: string, g: (s: string) => Promise<void>) { await g(s); }", "export async function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { try { save(s, g); } catch {} log('done'); }\nasync function save(s: string, g: (s: string) => Promise<void>) { await g(s); }", "f different"),
        ("export function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { g(s).then(() => log(s)).catch(() => {}); }", "export function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { g(s).then(() => log(s)); }", "f different"),
        ("export async function f(s: string) { try { await Promise.all([prisma.a.del(s), prisma.b.del(s)]); } catch {} return 1; }", "export async function f(s: string) { try { Promise.all([prisma.a.del(s), prisma.b.del(s)]); } catch {} return 1; }", "f different"),
        ("export async function f(s: string, g: (s: string) => Promise<string>) { try { return await g(s); } catch (e: any) { return e.response?.data?.error ?? 'failed'; } }", "export async function f(s: string, g: (s: string) => Promise<string>) { try { return await g(s); } catch (e: any) { return e.response?.data?.missing ?? 'failed'; } }", "f different"),
        // Something else is asked for.
        ("export function f(d: Date, n: number) { return format(d, n); }", "export function f(d: Date, n: number) { return nanoid(d, n); }", "f different"),
        ("export function f(cb: () => void) { setTimeout(cb, 100); }", "export function f(cb: () => void) { setInterval(cb, 100); }", "f different"),
        ("export function f(id: number, d: Date) { return { id, at: format(d, 'P') }; }", "export function f(id: number, d: Date) { return { id }; }", "f different"),
        ("export function f(n: number, d: Date) { return { n: n + 1, at: format(d, 'P') }; }", "export function f(n: number, d: Date) { return { n: n + 2, at: 'x' }; }", "f different"),
        ("export function f(d: Date) { return { at: format(d, 'P') }; }", "export function f(d: Date) { return { at: 'x' }; }", "f not_compared only one of them gives"),
        ("export function f(s: string) { track(s); return s.length; }", "export async function f(s: string) { track(s); return s.length; }", "f different"),
        ("export async function f(id: number, d: Date) { const at = format(d, 'P'); const u = await prisma.a.find(id); return { at, u }; }", "export async function f(id: number, d: Date) { const u = await prisma.a.find(id); const at = format(d, 'P'); return { at, u }; }", "f not_compared it asks for the same in another order"),
        // A loop that does not always end.
        ("export async function f(n: number, g: (n: number) => Promise<void>) { while (n !== 0) { await g(n); n--; } return 'done'; }", "export async function f(n: number, g: (n: number) => Promise<void>) { while (n !== 0) { await g(n); n--; } return 'end'; }", "f different"),
        // Errors that the code made, and what is thrown at once.
        ("export async function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { try { await save(s, g); } catch {} log('done'); }\nasync function save(s: string, g: (s: string) => Promise<void>) { try { await g(s); } catch (e: any) { throw new Error('save: ' + e.message); } }", "export async function f(s: string, g: (s: string) => Promise<void>, log: (s: string) => void) { try { save(s, g); } catch {} log('done'); }\nasync function save(s: string, g: (s: string) => Promise<void>) { try { await g(s); } catch (e: any) { throw new Error('save: ' + e.message); } }", "f different"),
        ("export async function f(s: string, log: (s: string) => void) { await check(s).catch(() => {}); log(s); }\nasync function check(s: string) { if (s === '') throw new Error('empty'); }", "export async function f(s: string, log: (s: string) => void) { check(s); log(s); }\nasync function check(s: string) { if (s === '') throw new Error('empty'); }", "f different"),
        ("export function f(s: string) { return keep(s).catch(() => 0); }\nasync function keep(s: string) { localStorage.setItem('k', s); return 1; }", "export function f(s: string) { return keep(s).catch(() => -1); }\nasync function keep(s: string) { localStorage.setItem('k', s); return 1; }", "f different"),
        ("export function f(s: string) { keep(s).catch(() => {}); }\nasync function keep(s: string) { localStorage.setItem('k', s); return 1; }", "export function f(s: string) { keep(s); }\nasync function keep(s: string) { localStorage.setItem('k', s); return 1; }", "f different"),
        ("export async function f(g: () => Promise<number>, d: Date, s: string) { try { JSON.parse(s); } catch {} const at = format(d, 'P'); const n = await g(); return { at, n }; }", "export async function f(g: () => Promise<number>, d: Date, s: string) { try { JSON.parse(s); } catch {} const n = await g(); const at = format(d, 'P'); return { at, n }; }", "f not_compared it asks for the same in another order"),
        ("export function f(s: string) { check(s); }\nasync function check(s: string) { if (s === '') throw new Error('empty'); }", "export function f(s: string) { void check(s); }\nasync function check(s: string) { if (s === '') throw new Error('empty'); }", "f no_difference_seen"),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            let mine = cases.iter().enumerate().filter(move |c| c.0 % 4 == part);
            s.spawn(move || mine.for_each(|(n, (old, new, want))| {
                let all = tried(&format!("asked{n}"), &format!("{head}{old}\n"), &format!("{head}{new}\n"));
                let f: Vec<_> = all.iter().filter(|f| f.starts_with("f ")).collect();
                assert!(f.len() == 1 && f[0].starts_with(want), "{old}\n{new}\n{all:#?}");
            }));
        }
    });
    // Another name for the same package, and what is said about it.
    let all = tried("asked-import", "import axios from 'axios';\nexport function f(s: string) { return axios.get(s); }\n", "import http from 'axios';\nexport function f(s: string) { return http.get(s); }\n");
    assert_eq!(all, ["f no_difference_seen"]);
}

/// Random texts are never a patch, but those in the tests of a project are.
#[test]
fn texts_of_the_tests_are_tried() {
    let read = |last: &str| format!("export function lines(s: string): number {{\n  const m = s.split(\"\\n\").map(l => l.split(\" \")).find(l => l.length === 4 && l[0] === \"@@\" && l[3] === \"@@\");\n  return m ? m[{last} - 1].length : -1;\n}}\nexport function count(s: string): number {{ return lines(s); }}\nexport function rare(n: number): number {{ return n > 2000 && Number([...String(n)].join(String())) % 48213 === {last} ? 1 : 0; }}\n");
    let of = |name: &str, tests: &[(&str, &str)], later: &[(&str, &str)]| {
        let dir = repository(name, &[&[("a.ts", read("2").as_str())], tests].concat());
        write(&dir, &[&[("a.ts", read("3").as_str())], later].concat());
        statuses(&json(&dir, &[]))
    };
    let (seen, not) = ("different", "no_difference_seen");
    let check = |all: Vec<String>, want: [&str; 2]| {
        for (name, want) in ["lines", "rare"].iter().zip(want) {
            assert!(all.contains(&format!("a.ts {name}: {want}")), "{all:#?}");
        }
    };
    check(of("told0", &[], &[]), [not, not]);
    // As it is, in parts, and as numbers.
    let head = "import { count, lines, rare } from './a';\n";
    check(of("told1", &[("a.test.ts", &format!("{head}it('reads', () => {{ expect(lines('@@ -1,20 +7 @@')).toBe(20); expect(rare(96428)).toBe(1); }});\n"))], &[]), [seen, seen]);
    check(of("told2", &[("__tests__/a.ts", &format!("{head}const PATCH = ['--- a', '@@ -1,20 ' + `+7 @@`, ' x'].join('\\n');\ndescribe('a', () => {{ it('reads', () => {{ lines(PATCH); }}); }});\n"))], &[]), [seen, not]);
    // The tests only know something else of the file.
    check(of("told3", &[("a.spec.ts", &format!("{head}it('reads', () => {{ count('@@ -1,20 +7 @@'); }});\n"))], &[]), [seen, not]);
    // A test that comes with the change, and one that is changed with it.
    let (one, other) = (format!("{head}it('reads', () => {{ lines('@@ -1,20 +7 @@'); }});\n"), format!("{head}it('reads', () => {{ lines(''); }});\n"));
    check(of("told4", &[], &[("a.test.ts", &one)]), [seen, not]);
    check(of("told5", &[("a.test.ts", &one)], &[("a.test.ts", &other)]), [seen, not]);
    // What says nothing about it, and what cannot be read.
    check(of("told6", &[("a.test.ts", "it('@@ -1,20 +7 @@', () => { other('@@ -1,20 +7 @@'); });\n"), ("b.test.ts", "lines('@@ -1,20 +7 @@'")], &[]), [not, not]);
}

const CACHE: &str = "\
export class Cache<V> {
  private items = new Map<string, V>();
  private readonly half = this.max / 2;
  constructor(private max: number = 3, public name?: string) {}
  get size() { return this.items.size; }
  get(key: string): V | undefined { return this.items.get(key); }
  set(key: string, v: V): this { this.items.set(key, v); this.#trim(); return this; }
  #trim() { while (this.max >= 0 && this.items.size > this.max) this.items.delete(this.items.keys().next().value!); }
  has(key: string) { return this.items.has(key); }
  set limit(n: number) { this.max = n; }
  below(n: number) { return n < this.half; }
  static of(n: number) { return new Cache<number>(n); }
  async load(key: string, f: (k: string) => Promise<V>) { const v = await f(key); this.set(key, v); return v; }
  equals(o: Cache<V>) { return o.size === this.size; }
}
";

/// The object is made and asked for this and that before the method that has changed.
#[test]
fn methods_are_compared_on_objects() {
    let cases = [
        ("get", "return this.items.get(key); }", "const v = this.items.get(key); return v; }", &["Cache.get no_difference_seen"][..]),
        ("get2", "return this.items.get(key); }", "return this.items.get(key) || undefined; }", &["Cache.get different o = new Cache("]),
        ("private", "this.items.size > this.max)", "this.items.size > this.max + 1)", &["Cache.#trim different o = new Cache("]),
        ("getter", "return this.items.size; }", "return this.items.size + 1; }", &["Cache.size different "]),
        ("setter", "this.max = n;", "this.max = n + 1;", &["Cache.limit different o = new Cache("]),
        ("static", "new Cache<number>(n)", "new Cache<number>(n, 'x')", &["Cache.of different Cache.of("]),
        ("async", "this.set(key, v); return v;", "return v;", &["Cache.load different o = new Cache("]),
        ("other", "o.size === this.size", "o.size <= this.size", &["Cache.equals different o = new Cache("]),
        // A field that needs what the constructor is given.
        ("field", "this.max / 2", "this.max / 2 + 1", &["Cache.half different o = new Cache("]),
        ("new", "max: number = 3", "max: number = 2", &["Cache.constructor different o = new Cache("]),
        // Only the type of a field, which does nothing.
        ("type", "private items = new", "private items: Map<string, V> = new", &[]),
    ];
    // Each of them has a repository of its own, so they need not wait for each other.
    for some in cases.chunks(4) { std::thread::scope(|t| {
        for (name, from, to, want) in some {
            t.spawn(move || {
                let (dir, new) = (format!("methods-{name}"), CACHE.replace(from, to));
                assert!(new != CACHE, "{name}");
                if want.is_empty() {
                    let dir = repository(&dir, &[("a.ts", CACHE)]);
                    write(&dir, &[("a.ts", &new)]);
                    return assert_eq!(statuses(&json(&dir, &[])), [""; 0], "{name}");
                }
                let all = tried(&dir, CACHE, &new);
                assert!(all.len() == want.len() && all.iter().zip(*want).all(|(a, w)| a.starts_with(w)), "{name}: {all:#?}");
            });
        }
    }) }
}

/// A field that nobody can see, or another name for one, is no difference.
#[test]
fn only_what_a_caller_can_see_counts() {
    let old = "export class Money {\n  private cents: number;\n  constructor(n: number) { this.cents = Math.round(n); }\n  add(o: Money) { return new Money(this.cents + o.cents); }\n  twice() { return new Money(this.cents * 2); }\n  text() { return `${this.cents} ct`; }\n  all() { return [this, this.twice()]; }\n}\n";
    let new = old.replace("cents", "amount").replace("private amount: number;", "private amount: number;\n  private made = Math.random();");
    let all = tried("inner", old, &new);
    assert_eq!(all.len(), 4, "{all:#?}");
    assert!(all.iter().all(|a| a.ends_with(" no_difference_seen")), "{all:#?}");
    // What it gives is asked as well.
    let all = tried("chained", old, &old.replace("this.cents * 2", "this.cents * 3"));
    assert_eq!(all.len(), 1);
    assert!(all[0].starts_with("Money.twice different o = new Money(") && all[0].contains("o.twice().text() -> \""), "{all:#?}");
    // Of a public field it is seen.
    let all = tried("public", &old.replace("private", "public"), &old.replace("private", "public").replace("this.cents * 2", "this.cents * 3"));
    assert!(all[0].contains(".twice() -> Money { cents: "), "{all:#?}");
}

/// If two have changed, it is said which of them does something else.
#[test]
fn a_difference_belongs_to_the_method_that_makes_it() {
    let old = "export class Bag {\n  private all: string[] = [];\n  put(s: string) { this.all.push(s); return this; }\n  count() { return this.all.length; }\n  first() { return this.all[0]; }\n}\n";
    let new = old.replace("this.all.push(s);", "this.all.push(s, s);").replace("return this.all.length;", "const n = this.all.length; return n;").replace("this.all[0]", "this.all.at(-1)");
    let all = tried("whose", old, &new);
    assert!(all[0].starts_with("Bag.put different ") && all[1] == "Bag.count no_difference_seen", "{all:#?}");
    // Nothing is ever in it without `put`, which has changed as well.
    assert!(all[2].starts_with("Bag.first different ") && all[2].contains(".first() -> "), "{all:#?}");
    // Both work with a list that is called something else now, so they cannot be told apart.
    let renamed = old.replace("all", "list").replace("this.list.push(s);", "this.list.push(s, s);");
    let all = tried("whose-renamed", old, &renamed);
    assert!(all.iter().any(|a| a.starts_with("Bag.put different ") || a.starts_with("Bag.put not_compared it differs only after")), "{all:#?}");
    assert!(all.iter().all(|a| !a.starts_with("Bag.count different") && !a.starts_with("Bag.first different")), "{all:#?}");
    // The object is another one from the beginning, which is nothing that `twice` does.
    let sum = "export class Sum {\n  n: number;\n  constructor(s: string) { this.n = this.read(s); }\n  private read(s: string) { return this.count(s); }\n  private count(s: string) { return s.length; }\n  twice() { return 2; }\n  half() { return this.n / 2; }\n}\n";
    let all = tried("whose-new", sum, &sum.replace("return s.length;", "return s.length + 1;").replace("return 2;", "const two = 2; return two;").replace("return this.count(s);", "const n = this.count(s); return n;").replace("return this.n / 2;", "const n = this.n; return n / 2;"));
    assert!(all[0] == "Sum.read no_difference_seen" && all[1].starts_with("Sum.count different o = new Sum(") && all[2] == "Sum.twice no_difference_seen" && all[3].starts_with("Sum.half different "), "{all:#?}");
    // One that does not end any more is not blamed on the others.
    // Every run that does not end takes its time, so there may be none left to clear `count`.
    let all = tried("whose-endless", old, &old.replace("return this.all.length;", "const n = this.all.length; return n;").replace("this.all.push(s);", "while (this.all.length > 1); this.all.push(s);"));
    assert!(all[0].starts_with("Bag.put different ") && all[0].ends_with(" -> done / not done after 5 seconds"), "{all:#?}");
    assert!(all[1] == "Bag.count no_difference_seen" || ["it differs only after calls of others", "it takes too long"].iter().any(|w| all[1].starts_with(&format!("Bag.count not_compared {w}"))), "{all:#?}");
}

/// Why nothing can be said about some.
#[test]
fn methods_that_cannot_be_compared_say_why() {
    let cases = [
        ("abstract", "export abstract class A { n = 1; f(s: string) { return s + this.n; } }\n", "s + this.n", "this.n + s", "A.f not_compared it belongs to an abstract class"),
        ("unused", "export class A { private f(s: string) { return s; } g() { return 1; } }\n", "return s;", "return s + 1;", "A.f not_compared no call that was tried came to it"),
        ("throws", "export class A { constructor() { throw new Error(); } f(s: string) { return s; } }\n", "return s;", "return s + 1;", "A.f not_compared no call that was tried came to it"),
        ("throws2", "export class A { f(s: string) { JSON.parse('{'); return s; } }\n", "return s;", "return s + 1;", "A.f not_compared it threw for all arguments that were tried"),
        ("function", "export class A { f(s: string) { return (n) => s; } }\n", "=> s", "=> s + 1", "A.f not_compared it returns a function, or something else that cannot be compared"),
        ("waits", "export class A { f(s: string) { return new Promise(() => s); } }\n", "=> s", "=> s + 1", "A.f not_compared it waits for something that never comes"),
        ("outside", "export class A { f(s: string) { return process.env[s]; } }\n", "env[s]", "env[s + 1]", "A.f not_compared it uses `process`"),
        ("types", "export class A { f(s: string) { return s; } }\n", "f(s: string)", "f(s: number)", "A.f not_compared the parameters have other types now"),
        ("kind", "export class A { private n = 1; get f() { return this.n; } }\n", "get f()", "f()", "A.f not_compared it is another part of the class now"),
    ];
    for (name, old, from, to, want) in cases {
        assert_eq!(tried(&format!("why-{name}"), old, &old.replace(from, to)), [want]);
    }
    // Others that never end do no harm, and what nobody can read is not said.
    let old = "export class A { wait() { return new Promise(() => {}); } hook() { return () => 1; } f(s: string) { return s; } }\n";
    assert_eq!(tried("why-others", old, &old.replace("return s;", "return `${s}`;")), ["A.f no_difference_seen"]);
}

/// Every part of a class that changed is said, or else the class itself.
#[test]
fn parts_of_a_class_are_named() {
    let old = "class Base { n = 1; base() { return this.n; } }\nexport class A { n = 1; a() { return this.n; } b() { return 2; } }\nexport class B extends Base { b() { return this.base(); } }\n";
    let at = |name: &str, new: &str| {
        let dir = repository(name, &[("a.ts", old)]);
        write(&dir, &[("a.ts", new)]);
        let all = json(&dir, &[]);
        let f = &all["files"][0];
        (statuses(&all), format!("{} {} {}", f["changed_as_well"], f["new"], f["removed"]).replace('"', ""))
    };
    let (seen, others) = at("parts1", &old.replace("b() { return 2; }", "b() { return 3; } c() { return 3; }"));
    assert_eq!((seen, others.as_str()), (vec!["a.ts A.b: different".to_string()], "[] [A.c] []"));
    assert_eq!(at("parts2", &old.replace("b() { return 2; }", "")).1, "[] [] [A.b]");
    // A new field, and something that may stand for one that is there already.
    assert_eq!(at("parts3", &old.replace("a() {", "m = 2; a() {")).1, "[A] [] []");
    assert_eq!(at("parts4", &old.replace("b() { return this.base(); }", "b() { return this.base(); } base() { return 5; }")).1, "[B] [B.base] []");
    assert_eq!(at("parts5", &old.replace("extends Base", "extends A")).1, "[B] [] []");
    // A method of the class itself belongs to the objects now, which whoever calls it has to know.
    let mul = "export class P { v = 1; static mul(n: number) { return n * 2; } }\nexport function f(n: number) { return P.mul(n); }\n";
    let dir = repository("parts-moved", &[("a.ts", mul)]);
    write(&dir, &[("a.ts", &mul.replace("static mul", "mul"))]);
    let all = json(&dir, &[]);
    let f = &all["files"][0];
    assert!(f["new"][0] == "P.mul" && f["removed"][0] == "P.static mul" && statuses(&all) == ["a.ts f: different"], "{all:#}");
    // A name that would say something to a terminal is not printed.
    let odd = |n: u32| format!("export class A {{ '\\u001b[31mx\\n'() {{ return {n}; }} 'a-b'() {{ return {n}; }} }}\n");
    let dir = repository("parts-odd", &[("a.ts", &odd(1))]);
    write(&dir, &[("a.ts", &odd(2))]);
    let text = run(&dir, &[]).1;
    assert!(!text.contains('\u{1b}') && text.contains("  ✗ A.a-b: not the same\n      o = new A(); o[\"a-b\"]()  ->") && text.contains("  - changed as well: A\n"), "{text}");
    // Those of the class above are run, but not said to be another one.
    assert_eq!(at("parts6", &old.replace("return this.base();", "return this.base() + 1;")).0, ["a.ts B.b: different"]);
    let dir = repository("parts7", &[("a.ts", old)]);
    write(&dir, &[("a.ts", &old.replace("return 2;", "return 3;"))]);
    assert_eq!(json(&dir, &["--no-run"])["files"][0]["functions"][0]["reason"], "it is part of a class, which is only compared in trial runs");
    let (code, text) = run(&dir, &[]);
    assert!(code == 1 && text.contains("  ✗ A.b: not the same\n      o = new A(); o.b()  ->  before: 2, now: 3\n"), "{text}");
}

/// Others are given the object, or give one of another class: what is private in it is not said.
#[test]
fn private_fields_are_not_shown_to_anybody() {
    let old = "class Store { private rows: string[] = []; size = 0; add(s: string) { this.rows.push(s); this.size++; } }\nexport class App {\n  private store = new Store();\n  constructor(private hook: (a: App) => number) {}\n  start(s: string) { this.store.add(s); return this.hook(this); }\n  open() { return this.store; }\n}\n";
    let new = old.replace("store", "stock").replace("return this.hook(this);", "const n = this.hook(this); return n;");
    assert_eq!(tried("private-given", old, &new), ["App.start no_difference_seen", "App.open no_difference_seen"]);
    let new = old.replace("rows", "lines").replace("return this.store;", "const s = this.store; return s;");
    let all = tried("private-other", old, &new);
    assert!(all.iter().any(|a| a == "App.open not_compared it gives an object that is not the same in what is private"), "{all:#?}");
    let all = tried("private-seen", old, &old.replace("return this.store;", "const s = this.store; s.size++; return s;"));
    assert!(all[0].starts_with("App.open different ") && all[0].contains("Store { size: 0 } / Store { size: 1 }"), "{all:#?}");
}

/// What an independent look at methods found to be missed, or said about the wrong ones.
#[test]
fn what_a_review_of_methods_found() {
    let bag = "export class Bag { private items: string[] = []; add(s: string) { this.items.push(s); } clear() { this.items = []; } size() { return this.items.length; } }\n";
    let norm = "export class Reg { private m = new Map<string, number>(); private norm(s: string) { return s; } private key(s: string) { return this.norm(s); } put(s: string, n: number) { this.m.set(this.key(s), n); } names() { return [...this.m.keys()]; } }\n";
    let on = "type H = (n: number) => void;\nexport class Emitter { private hs = new Set<H>(); on(h: H) { this.hs.add(h); } off(h: H) { this.hs.delete(h); } emit(n: number) { for (const h of this.hs) h(n); } }\n";
    let email = "export class Email { private constructor(private readonly v: string) {} static parse(s: string) { return s.includes('b') ? new Email(s) : null; } domain() { return this.v.split('b')[1] ?? ''; } }\n";
    let queue = "export class Queue { private static readonly MAX = 3; private items: string[] = []; push(s: string) { if (this.items.length >= Queue.MAX) return false; this.items.push(s); return true; } }\n";
    let one = "export class S { private static i: S | undefined; private n = 0; static get() { return (S.i ??= new S()); } inc() { return ++this.n; } }\n";
    let id = "export class Id { private static next = 1; readonly id: number; constructor() { this.id = Id.next++; } static reset() { Id.next = 1; } }\n";
    let lru = "export class Lru extends Map<string, number> { constructor(private max: number) { super(); } set(k: string, v: number) { super.set(k, v); if (this.size > this.max) this.delete(this.keys().next().value!); return this; } }\n";
    let save = "export class Repo<T extends { id: string }> { private m = new Map<string, T>(); save(t: T) { this.m.set(t.id, t); } get(id: string) { return this.m.get(id); } }\n";
    let deck = "export class Deck { private xs: number[] = []; add(n: number) { this.xs.push(n); } draw(c: CanvasRenderingContext2D) { for (const x of this.xs) c.fillRect(x, 0, 1, 1); } }\n";
    let money = "export class Money { private constructor(private readonly c: number) {} static cents(n: number) { return new Money(Math.round(n)); } add(o: Money) { return new Money(this.c + o.c); } show() { return this.c / 4; } }\n";
    let slug = "export class Slug { constructor(private s: string) {} private a(s: string) { return s; } private b(s: string) { return `${s}`; } text() { return this.b(this.a(this.s)); } len() { return this.s.length; } }\n";
    let reg = "export class Reg extends Map<string, (n: number) => number> { add(k: string, k2: number) { this.set(k, n => n + k2); } }\n";
    let tags = "export class Tags { private a: string[] = []; add(s: string) { this.a.push(s); } get size() { return this.a.length; } [Symbol.iterator]() { return this.a[Symbol.iterator](); } }\n";
    let hits = "export class C extends Map<string, number> { private hits = 0; constructor(n: number) { super(); this.hits = n; } stats() { return this.hits; } }\n";
    let step = "const STEP = 1;\nexport class C { private n: number; constructor(k: number) { this.n = k; } get() { return this.n * STEP; } }\n";
    let queue2 = "export class Q { private t = ''; constructor(private f: (n: number) => Promise<void>) {} send(n: number) { this.f(n).then(() => {}); } tag(s: string) { this.t = s; } label() { return this.t; } }\n";
    let group = "export class G { constructor(private xs: { id: number }[]) {} drop(x: { id: number }) { this.xs = this.xs.filter(y => y !== x); } count() { return this.xs.length; } }\n";
    let single = "export class S { static readonly instance = new S(); private n = 0; private constructor() {} inc() { return ++this.n; } }\n";
    let later = "export class Db { private constructor(private n: string) {} static async open(n: string) { return new Db(n); } name() { return this.n; } }\n";
    let cases: &[(&str, &str, &[(&str, &str)], &[&str])] = &[
        ("money", money, &[("this.c + o.c", "this.c - o.c")], &["Money.add different o = Money.cents("]),
        ("money2", money, &[("return new Money(this.c + o.c);", "if (o.c === undefined) throw new Error(); return new Money(this.c + o.c);")], &["Money.add no_difference_seen"]),
        // That another one changed as well does not explain it.
        ("slug", slug, &[("{ return s; }", "{ return s.toLowerCase(); }"), ("return `${s}`;", "return s.toLowerCase();"), ("s.length", "s.length + 1")], &["Slug.a not_compared something is different, but only together", "Slug.b not_compared something is different, but only together", "Slug.len different "]),
        ("reg", reg, &[("n + k2", "n - k2")], &["Reg.add not_compared it returns a function"]),
        ("tags", tags, &[("push(s)", "unshift(s)")], &["Tags.add different "]),
        ("hits", hits, &[("private hits", "#hits"), ("this.hits", "this.#hits")], &["C.constructor no_difference_seen", "C.stats no_difference_seen"]),
        ("step", step, &[("STEP = 1", "STEP = 2"), ("{ this.n = k; }", "{ const s = k; this.n = s; }")], &["C.constructor not_compared something is different, but only together"]),
        ("unhandled", queue2, &[("this.f(n)", "this.f(n + 1)"), ("this.t = s;", "const v = s; this.t = v;")], &["Q.send different ", "Q.tag no_difference_seen"]),
        ("group", group, &[("y !== x", "y.id !== x.id")], &["G.drop different o = new G(["]),
        ("instance", single, &[("++this.n", "(this.n += 2)")], &["S.inc different o = S.instance; o.inc() -> 1 / 2"]),
        ("async-open", later, &[("return this.n;", "return this.n + '!';")], &["Db.name different o = await Db.open("]),
        // The one that would show it was changed as well.
        ("bag", bag, &[("this.items = []; }", "this.items.pop(); }"), ("return this.items.length;", "const { length } = this.items; return length;")], &["Bag.clear different ", "Bag.size no_difference_seen"]),
        // Each of them would be enough.
        ("norm", norm, &[("{ return s; }", "{ return s.toUpperCase(); }"), ("return this.norm(s);", "return this.norm(s).toUpperCase();")], &["Reg.norm not_compared something is different, but only together", "Reg.key not_compared something is different, but only together"]),
        ("off", on, &[("this.hs.delete(h);", "")], &["Emitter.off different o = new Emitter(); o.on(x1 = a function); o.off(x1); o.emit("]),
        ("email", email, &[(" ?? ''", "")], &["Email.domain no_difference_seen"]),
        ("email2", email, &[(" ?? ''", " + '!'")], &["Email.domain different o = Email.parse("]),
        ("queue", queue, &[("MAX = 3", "MAX = 1")], &["Queue.MAX different o = new Queue(); o.push("]),
        ("single", one, &[("(S.i ??= new S())", "new S()")], &["S.get different "]),
        ("reset", id, &[("Id.next = 1; }", "Id.next = 5; }")], &["Id.reset different Id.reset(); "]),
        ("lru", lru, &[("this.size > this.max", "this.size > this.max + 1")], &["Lru.set different "]),
        ("save", save, &[("this.m.set(t.id, t);", "if (!this.m.has(t.id)) this.m.set(t.id, t);")], &["Repo.save different "]),
        ("deck", deck, &[("push(n)", "unshift(n)")], &["Deck.add not_compared it depends on `draw`, which cannot be run"]),
    ];
    for some in cases.chunks(4) { std::thread::scope(|t| {
        for (name, old, edits, want) in some {
            t.spawn(move || {
                let new = edits.iter().fold(old.to_string(), |s, (a, b)| { assert!(s.contains(a), "{name}"); s.replace(a, b) });
                let all = tried(&format!("found-{name}"), old, &new);
                assert!(all.len() == want.len() && all.iter().zip(*want).all(|(a, w)| a.starts_with(w)), "{name}: {all:#?}");
            });
        }
    }) }
    // The other half is not in the class, and `len` has nothing to do with it.
    let half = "const norm = { f: (s: string) => s };\nexport class C { private a: string[] = []; add(s: string) { this.a.push(norm.f(this.key(s))); } private key(s: string) { return `${s}`; } all() { return this.a.join(); } len() { return this.a.length; } }\n";
    let all = tried("found-half", half, &half.replace("=> s }", "=> s.trim() }").replace("return `${s}`;", "return s.trim();").replace("this.a.length;", "this.a.length + 1;"));
    assert!(all[0].starts_with("C.key not_compared something is different, but only together") && all[1].starts_with("C.len different "), "{all:#?}");
    // What its old text needs is gone, and the constructor makes the difference.
    let gone = "function clean(s: string) { return s.trim(); }\nexport class S { private t = ''; constructor(public n: number) {} tag(s: string) { this.t = clean(s); } get show() { return this.t; } }\n";
    let all = tried("found-gone", gone, &gone.replace("function clean(s: string) { return s.trim(); }\n", "").replace("clean(s)", "s.trim()").replace("(public n: number) {}", "(public n: number) { this.n = n + 1; }"));
    assert!(all.iter().any(|a| a.starts_with("S.constructor different ")) && all.iter().any(|a| a.starts_with("S.tag no_difference_seen")), "{all:#?}");
    let all = tried("found-gone2", gone, &gone.replace("function clean(s: string) { return s.trim(); }\n", "").replace("clean(s)", "s.trim() + '!'"));
    assert!(all.iter().any(|a| a.starts_with("S.tag different ")), "{all:#?}");
    // Also a space in a regular expression.
    let split = "export class T { private t = ''; set(s: string) { this.t = s; } private parts() { return this.t.split(/ /); } count() { return this.parts().length; } }\n";
    let all = tried("found-regexp", split, &split.replace("/ /", "/  /").replace("this.t = s;", "const v = s; this.t = v;"));
    assert!(all[0] == "T.set no_difference_seen" && all[1].starts_with("T.parts different "), "{all:#?}");
    // Fields that need what the constructor is given, in the order that TypeScript gives them, without any `;`.
    let area = "class P { m = 1 }\nclass C extends P {\n  private calc = () => this.n * 2\n  b = this.calc()\n  constructor(k: string, private n: number) {\n    super()\n  }\n}\nexport function area(n: number) { return new C('', n).b }\nexport function keys(n: number) { return Object.keys(new C('', n)).join() }\n";
    let all = tried("found-area", area, &area.replace("return new C('', n).b", "return new C('', n).b + 1").replace("new C('', n)).join()", "new C('', n)).join('-')"));
    assert!(all[0].starts_with("area different ") && !all[0].contains("NaN") && all[1].contains("\"m,n,calc,b\" / "), "{all:#?}");
    // Only a space in a text has changed besides, which is a change.
    let old = "export class Csv { private xs: string[] = []; add(s: string) { this.xs.push(s); } private by() { return ', '; } line() { return this.xs.join(this.by()); } count() { return this.xs.length; } }\n";
    let new = old.replace("', '", "','").replace("this.xs.push(s);", "const x = s; this.xs.push(x);");
    let all = tried("found-space", old, &new);
    assert!(all[0] == "Csv.add no_difference_seen" && all[1].starts_with("Csv.by different "), "{all:#?}");
    // A difference was seen, so this is not fine.
    let dir = repository("found-exit", &[("a.ts", norm)]);
    write(&dir, &[("a.ts", &norm.replace("{ return s; }", "{ return s.toUpperCase(); }").replace("return this.norm(s);", "return this.norm(s).toUpperCase();"))]);
    assert_eq!(json(&dir, &[])["exit_code"], 1);
    // A field that is a function has to be there before another one uses it.
    let old = "export class T { inc = (n: number) => n + 1; one = this.inc(0); }\n";
    let dir = repository("found-order", &[("a.ts", old)]);
    write(&dir, &[("a.ts", "export class T { one = this.inc(0); inc = (n: number) => n + 1; }\n")]);
    assert_eq!(json(&dir, &[])["files"][0]["changed_as_well"][0], "T");
}

/// Something that nothing is known about only counts for the runs that come to it.
#[test]
fn names_from_outside_count_where_they_are_reached() {
    let cases = [
        // The difference is seen before it comes to it.
        ("branch", "export function f(n: number) { if (n > 2) return process.pid; return n; }", "return n;", "return n + 1;", "f different "),
        // Nothing is said if some runs come to it, also if the error is caught.
        ("same", "export function f(n: number) { if (n > 2) return process.pid; return n; }", "return n;", "return n + 0;", "f not_compared it uses `process`"),
        ("caught", "export function f(n: number) { try { process.exit(); } catch {} return n; }", "return n;", "return n + 1;", "f not_compared it uses `process`"),
        ("typeof", "export function f(n: number) { return typeof window === 'undefined' ? n : 2; }", "? n", "? n + 1", "f not_compared it uses `window`"),
        ("set", "export function f(n: number) { counter = n; return n; }", "return n;", "return n + 1;", "f not_compared it uses `counter`"),
        ("global", "export function f(n: number) { return globalThis.x ?? n; }", "?? n", "?? n + 1", "f not_compared it uses `globalThis`"),
        ("function", "export function f(n: number) { return new Function('return 1')() + n; }", "+ n", "- n", "f not_compared it uses `Function`"),
        ("import", "export async function f(n: number) { if (n > 2) { const m = await import('fs'); return m.x; } return n; }", "return n;", "return n + 1;", "f different "),
        ("meta", "export function f(n: number) { return import.meta.url + n; }", "+ n", "+ n + 1", "f not_compared it uses `import.meta`"),
        // Only one of the two versions comes to it.
        ("now", "export function f(n: number) { return n; }", "return n;", "return Buffer.from([n]).length;", "f not_compared it uses `Buffer`"),
        // As soon as the file is loaded.
        ("loaded", "const HOME = process.env.HOME;\nexport function f(n: number) { return n > 2 ? HOME : n; }", ": n;", ": n + 1;", "f different "),
        ("loaded2", "const on = home();\nfunction home() { return process.pid; }\nexport function f(n: number) { return n > 2 ? on : n; }", ": n;", ": n + 1;", "f not_compared it uses `process`"),
        ("helper", "import { readFileSync } from 'fs';\nfunction read(n: number) { return readFileSync('x').length + n; }\nexport function f(n: number) { return n > 2 ? read(n) : n; }", ": n;", ": n + 1;", "f different "),
    ];
    for some in cases.chunks(4) { std::thread::scope(|t| {
        for (name, old, from, to, want) in some {
            t.spawn(move || {
                let all = tried(&format!("far-{name}"), old, &old.replace(from, to));
                assert!(all.len() == 1 && all[0].starts_with(want), "{name}: {all:#?}");
            });
        }
    }) }
}

/// Methods that cannot be run do no harm to others, but it is said where they matter.
#[test]
fn other_methods_may_need_something_from_outside() {
    let old = "import { watch } from 'fs';\nexport class Cache {\n  private items: string[] = [];\n  private timer: unknown;\n  private every = 5;\n  add(s: string) { this.items.push(s); return this.items.length; }\n  slower(n: number) { this.every = n; }\n  start() { this.timer = process.pid + this.every; this.add('x'); }\n  look() { const w = watch('.'); this.items.push(String(w)); }\n  running() { return this.timer !== undefined; }\n  free(n: number) { return 10 - n; }\n}\n";
    let cases = [
        ("free", "10 - n", "9 - n", "Cache.free different "),
        // Nothing that the others do has to do with it.
        ("alike", "return 10 - n;", "const m = 10 - n; return m;", "Cache.free no_difference_seen"),
        // `look` puts something into the same list.
        ("list", "return this.items.length;", "const n = this.items.length; return n;", "Cache.add not_compared it depends on `"),
        // Only `start` could show it, or change what is seen.
        ("read", "this.every = n;", "this.every = n + 1;", "Cache.slower not_compared "),
        ("seen", "return this.timer !== undefined;", "return this.timer === 1;", "Cache.running not_compared "),
    ];
    std::thread::scope(|t| {
        for (name, from, to, want) in cases {
            t.spawn(move || {
                let all = tried(&format!("far-methods-{name}"), old, &old.replace(from, to));
                assert!(all.len() == 1 && all[0].starts_with(want), "{name}: {all:#?}");
            });
        }
    });
    let dir = repository("far-methods-said", &[("a.ts", old)]);
    write(&dir, &[("a.ts", &old.replace("return 10 - n;", "const m = 10 - n; return m;"))]);
    let all = json(&dir, &[]);
    assert_eq!(all["files"][0]["functions"][0]["not_run"].to_string(), "[\"look\",\"start\"]", "{all:#}");
}

/// What a review found: nothing is said if a method that cannot be run may matter, and nothing
/// is made up where something from outside is reached later.
#[test]
fn what_a_review_of_names_from_outside_found() {
    let class = |more: &str, body: &str| format!("{more}export class P {{\n  {body}\n  label() {{ return this.on ? 'on' : 'off'; }}\n  free(n: number) {{ return n + 1; }}\n}}\n");
    let on = |start: &str| class("", &format!("private on = false;\n  {start}"));
    let label = ("'on' :", "'ON' :");
    let none = "P.label not_compared it depends on `start`, which cannot be run";
    let helper = "function mark(p: any, n: number) { p.on = n > 0; }\n";
    let cases: Vec<(&str, String, (&str, &str), &str)> = vec![
        ("async", on("async start() { this.on = process.pid > 0; }"), label, none),
        ("later", on("async start() { await null; this.on = process.pid > 0; }"), label, "P.label not_compared something goes on after a call that cannot be run: it uses `process`"),
        ("nobody", on("start() { void this.go(); }\n  private async go() { await null; this.on = process.pid > 0; }"), label, "P.label not_compared "),
        ("assign", on("start() { Object.assign(this, { on: true, pid: process.pid }); }"), label, none),
        ("given", class(helper, "on = false;\n  start() { mark(this, process.pid); }"), label, none),
        ("maker", on("constructor(s?: string) { this.on = s === undefined; if (s) process.chdir(s); }"), ("'on' :", "`on` :"), "P.label not_compared it depends on `constructor`, which cannot be run"),
        ("variable", "let on = false;\nexport class P {\n  start() { on = process.pid > 0; }\n  label() { return on ? 'on' : 'off'; }\n}\n".into(), label, none),
        ("default", "export class P {\n  constructor(private step: number = 1) {}\n  start() { return process.pid + this.step; }\n}\n".into(), ("= 1", "= 2"), "P.constructor not_compared it depends on `start`, which cannot be run"),
        ("base", "export class P extends Map<string, number> {\n  start() { this.set('pid', process.pid); }\n  label() { return this.size ? 'on' : 'off'; }\n}\n".into(), label, none),
        // Those that have nothing to do with it are compared.
        ("free", on("async start() { this.on = process.pid > 0; }\n  get pid() { return process.pid; }"), ("n + 1", "n + 2"), "P.free different "),
        ("free2", on("async start() { this.on = process.pid > 0; }\n  get pid() { return process.pid; }"), ("return n + 1;", "const m = n + 1; return m;"), "P.free no_difference_seen"),
        // What is caught is not taken for an answer.
        ("caught", "export class P {\n  async load(n: number) { try { return process.version + n; } catch { return 'none'; } }\n}\n".into(), ("'none'", "'nothing'"), "P.load not_compared it uses `process`"),
        ("import", "export class P {\n  async load(n: number) { await import('./x'); return n + 1; }\n}\n".into(), ("await import('./x'); ", ""), "P.load not_compared it uses `import(...)`"),
        // A second one: what is caught stays known, also if an object is shown after that.
        ("shown", "export class P {\n  total = 0;\n  copy(cb: (p: P) => void) { let v = 'none'; try { v = process.platform; } catch {} cb(new P()); return v === 'none' ? 'a' : 'b'; }\n}\n".into(), ("'a'", "'c'"), "P.copy not_compared it uses `process`"),
        ("itself", "export class P {\n  sent = 0;\n  flush(all: number[]) { if (all.length > 1) Promise.resolve(all).then(a => { if (process.env.QUIET !== '1') this.sent += a.length; }); }\n  async done() { await null; await null; }\n}\n".into(), ("a.length;", "a.length + 1;"), "P.flush not_compared it uses `process`"),
        ("function", on("start() { boot(v => { this.on = v; }); }\n  async ping() { await null; }") + "async function boot(f: (v: boolean) => void) { await null; f(process.pid > 0); }\n", label, "P.label not_compared "),
        ("bound", on("private turn: (n: number) => void;\n  constructor() { this.turn = this.set.bind(this); }\n  private set(n: number) { this.on = n > 0; }\n  start() { this.turn(process.pid); }"), label, none),
        ("handed", "export class P {\n  private s = { on: false };\n  state() { return this.s; }\n  start() { this.state().on = process.pid > 0; }\n  label() { return this.s.on ? 'on' : 'off'; }\n}\n".into(), label, none),
        ("other", "export class P {\n  private static all: P[] = [];\n  private on = false;\n  constructor() { P.all.push(this); }\n  static start() { for (const p of this.all) p.on = process.pid > 0; }\n  label() { return this.on ? 'on' : 'off'; }\n}\n".into(), label, none),
        ("const", "const S = { flags: new Map<string, boolean>() } as const;\nexport class P {\n  start() { S.flags.set('on', process.pid > 0); }\n  label() { return S.flags.get('on') ? 'on' : 'off'; }\n}\n".into(), label, none),
        ("field", "export class P {\n  private on = Math.random() < .5 ? process.pid > 0 : false;\n  label() { return this.on ? 'on' : 'off'; }\n}\n".into(), label, "P.label not_compared it depends on `constructor`, which cannot be run"),
        ("each", "export class P {\n  private items: number[] = [];\n  add(n: number) { this.items.push(n); }\n  [Symbol.iterator]() { return (process.env.SORTED ? [] : this.items)[Symbol.iterator](); }\n}\n".into(), ("push(n)", "push(n + 1)"), "P.add not_compared it depends on `[Symbol.iterator]`, which cannot be run"),
        // A third one: functions of the file, methods of another object, and what is shown.
        ("static", "function opened(n: number) { P.count += n > 0 ? 1 : 0; }\nexport class P {\n  static count = 0;\n  start() { opened(process.pid); }\n  label() { return P.count > 0 ? 'on' : 'off'; }\n}\n".into(), label, none),
        ("another", on("private mark(n: number) { this.on = n > 0; }\n  start(p: P) { p.mark(process.pid); return p; }"), label, none),
        ("listener", "export class P {\n  private state = { on: false };\n  private hooks: ((n: number) => void)[] = [];\n  constructor() { this.hooks.push(n => { const { state } = this; state.on = n > 0; }); }\n  start() { this.hooks.forEach(h => h(process.pid)); }\n  label() { return this.state.on ? 'on' : 'off'; }\n}\n".into(), label, none),
        ("innocent", on("async start() { await null; process.exit(1); }"), ("return n + 1;", "const m = n + 1; return m;"), "P.free no_difference_seen"),
        ("getter", on("status() { return { ok: true, get pid() { return process.pid; } }; }"), ("n + 1", "n + 2"), "P.free different "),
        ("throws", on("status() { return { ok: true, get pid() { throw new Error('no'); } }; }"), ("n + 1", "n + 2"), "P.free different "),
        ("gives", "export function f(n: number) { return { n, get pid() { return process.pid; } }; }\n".into(), ("{ n,", "{ n: n + 1,"), "f not_compared it uses `process`"),
        ("after", "export function f(o: number[]) { Promise.resolve().then(() => { o.push(process.pid + 1); }); return o.length; }\n".into(), ("+ 1", "+ 2"), "f not_compared it uses `process`"),
    ];
    for some in cases.chunks(4) { std::thread::scope(|t| {
        for (name, old, (from, to), want) in some {
            t.spawn(move || {
                let new = old.replace(from, to);
                assert!(*old != new, "{name}");
                let all = tried(&format!("far-review-{name}"), old, &new);
                // Functions that use the class may be listed after it.
                assert!(all[0].starts_with(want), "{name}: {all:#?}");
            });
        }
    }) }
}

/// Tries all of these, a few at once, and says everything that is wrong: name, the code
/// before, what is written there and what now, and how the first answer has to begin.
fn all_tried(group: &str, cases: &[(&str, &str, &str, &str, &str)]) {
    let wrong = std::sync::Mutex::new(vec![]);
    for some in cases.chunks(4) { std::thread::scope(|t| {
        for (name, old, from, to, want) in some {
            let wrong = &wrong;
            t.spawn(move || {
                let new = old.replace(from, to);
                assert!(*old != new, "{name}");
                let all = tried(&format!("{group}-{name}"), old, &new);
                if !all.first().is_some_and(|a| a.starts_with(want)) {
                    wrong.lock().unwrap().push(format!("{name}: {all:#?}, not {want}"));
                }
            });
        }
    }) }
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `off = store.subscribe(f)` is called as well, between the other calls.
#[test]
fn functions_that_given_functions_give() {
    const STORE: &str = "export interface Store { get(): number; set(n: number): void; subscribe(f: (n: number) => void): () => void }\nexport function createStore(first: number): Store { let v = first; const l = new Set<(n: number) => void>(); return { get: () => v, set(n) { if (n === v) return; v = n; l.forEach(f => f(n)); }, subscribe(f) { l.add(f); return () => { l.delete(f); }; } }; }\n";
    const BUS: &str = "export function createBus() { const l: ((n: number) => void)[] = []; function on(f: (n: number) => void) { l.push(f); return () => { const i = l.indexOf(f); if (i >= 0) l.splice(i, 1); }; } return { on, emit: (n: number) => { for (const f of [...l]) f(n); }, size: () => l.length }; }\n";
    const ROWS: &str = "export function rows() { let from = -1; return { api: { row(index: number) { return { index, start: () => { from = index; }, end: () => { from = -1; } }; }, current: () => from } }; }\n";
    const COUNTERS: &str = "export function counters() { return { open() { const o = { n: 0, up() { o.n++; } }; return o; } }; }\n";
    const LOCK: &str = "export function createLock() { let held = 0; return { async take(): Promise<() => void> { held++; await Promise.resolve(); let done = false; return () => { if (!done) { done = true; held--; } }; }, held: () => held }; }\n";
    const WRAP: &str = "export function debouncer(ms: number) { return { wrap(f: (n: number) => void) { let t: ReturnType<typeof setTimeout> | undefined; const g = (n: number) => { clearTimeout(t); t = setTimeout(() => f(n), ms); }; g.cancel = () => { clearTimeout(t); }; return g; } }; }\n";
    const CURRY: &str = "export const between = (lo: number) => (hi: number) => (n: number): boolean => n >= lo && n < hi;\n";
    const SEVERAL: &str = "export interface Many { on(t: 'a' | 'b', f: (n: number) => void): () => void; on(t: 'b', f: (n: number) => void): () => void; emit(t: 'a' | 'b', n: number): void }\nexport function createMany(): Many { const m = new Map<string, Set<(n: number) => void>>(); return { on(t: string, f: (n: number) => void) { if (!m.has(t)) m.set(t, new Set()); m.get(t)!.add(f); return () => { m.get(t)?.delete(f); }; }, emit(t, n) { m.get(t)?.forEach(f => f(n)); } }; }\n";
    const HUB: &str = "export function hub() { const all = new Set<(n: number) => void>(); return { on(f: (n: number) => void): () => void { all.add(f); return () => { all.delete(f); }; }, emit(n: number) { all.forEach(f => f(n)); } }; }\n";
    const WATCH: &str = "export function watch() { return { start() { const t = Date.now(); return () => Date.now() - t; } }; }\n";
    const POOL: &str = "export function pool(size: number) { const wait: (() => void)[] = []; let used = 0; return { async enter(): Promise<() => void> { if (used >= size) await new Promise<void>(r => wait.push(r)); used++; let out = false; return () => { if (out) return; out = true; used--; wait.shift()?.(); }; }, used: () => used }; }\n";
    const TAKE: &str = "export function takes() { const a: number[] = []; return { take(n: number): (() => void) | null { if (a.length < 2) { a.push(n); return () => { a.pop(); }; } return null; } }; }\n";
    all_tried("given-give", &[
        ("off", STORE, "{ l.delete(f); }", "{}", "createStore different first = "),
        ("off-all", STORE, "l.delete(f);", "l.clear();", "createStore different first = "),
        ("off-same", STORE, "l.add(f); return () => { l.delete(f); };", "l.add(f); const off = () => { if (l.has(f)) l.delete(f); }; return off;", "createStore no_difference_seen"),
        ("bus", BUS, "if (i >= 0) l", "l", "createBus different "),
        ("bus-same", BUS, "i >= 0", "i !== -1", "createBus no_difference_seen"),
        ("row", ROWS, "from = -1; } }", "from = 0; } }", "rows different result2 = result.api.row("),
        ("row-same", ROWS, "() => { from = index; }", "() => void (from = index)", "rows no_difference_seen"),
        ("state", COUNTERS, "o.n++", "o.n += 2", "counters different result2 = result.open(); result2.up() -> undefined, and what it is part of is { n: 1, up: a function } then / undefined, and what it is part of is { n: 2, up: a function } then"),
        ("promise", LOCK, "done = true; ", "", "createLock different result2 = await result.take(); "),
        ("promise-same", LOCK, "if (!done) { done = true; held--; }", "if (done) return; done = true; held -= 1;", "createLock no_difference_seen"),
        ("cancel", WRAP, "g.cancel = () => { clearTimeout(t); };", "g.cancel = () => {};", "debouncer different "),
        ("cancel-same", WRAP, "setTimeout(() => f(n), ms)", "setTimeout(f, ms, n)", "debouncer no_difference_seen"),
        // All signatures of the type are tried, and nothing that only what is written inside allows.
        ("several", SEVERAL, "m.get(t)?.delete(f);", "", "createMany different "),
        ("several-same", SEVERAL, "m.get(t)?.delete(f);", "if (t !== 'a' && t !== 'b') throw new Error(t); m.get(t)?.delete(f);", "createMany no_difference_seen"),
        // `void` says that nobody looks at it, also where it is written at the function itself.
        ("void", HUB, "return () => { all.delete(f); };", "return () => all.delete(f);", "hub no_difference_seen"),
        // Time passes for whatever asks for it, also without a timer.
        ("clock", WATCH, "Date.now() - t", "t - Date.now()", "watch different "),
        ("clock-same", WATCH, "Date.now() - t", "-(t - Date.now())", "watch no_difference_seen"),
        // Where some calls wait for what never comes, others may still show a difference.
        ("waits", POOL, "if (out) return; ", "", "pool different "),
        ("waits-same", POOL, "wait.shift()?.();", "const n = wait.shift(); if (n) n();", "pool not_compared it waits for something that never comes"),
        ("tuple", "export function pair(): [() => number, (by: number) => void] { let n = 0; return [() => n, by => { n += by; }]; }\n", "n += by", "n -= by", "pair different result[1]("),
        // The name of what it gave is no difference.
        ("step", TAKE, "a.length < 2", "a.length < 1", "takes different result.take("),
        ("no-end", "export function trim(keep: number) { const a: string[] = []; return { push(s: string) { a.push(s); while (a.length > keep) a.shift(); return () => a.length; } }; }\n", "a.length > keep", "a.length >= keep", "trim different keep = 0; result.push("),
        ("curry", CURRY, "n < hi", "n <= hi", "between different lo = "),
        ("curry-same", CURRY, "n >= lo && n < hi", "!(n < lo || n >= hi)", "between no_difference_seen"),
    ]);
}

/// `object` is an object, and one with a field `__proto__` is an object like the others.
#[test]
fn objects_of_no_type() {
    const MERGE: &str = "const UNSAFE = new Set(['__proto__', 'constructor']);\nexport function merge(target: object, ...sources: object[]): object { const result: Record<string, unknown> = { ...target }; for (const s of sources) for (const k of Object.keys(s)) { if (UNSAFE.has(k)) continue; result[k] = (s as Record<string, unknown>)[k]; } return result; }\n";
    const KEYS: &str = "export interface P { x: number; y: number }\nexport function size(p: P | { r: number }): number { return Object.keys(p).length; }\n";
    const TYPED: &str = "export function bad(o: object): boolean { return typeof o !== 'object'; }\n";
    all_tried("object", &[
        ("merge-same", MERGE, "if (UNSAFE.has(k)) continue; result[k]", "if (!UNSAFE.has(k)) result[k]", "merge no_difference_seen"),
        ("merge", MERGE, "if (UNSAFE.has(k)) continue; ", "", "merge different "),
        ("wider", KEYS, "p: P | { r: number }): number { return Object.keys(p).length", "p: object): number { return Object.keys(p).length + 1", "size different "),
        ("wider-same", KEYS, "p: P | { r: number }", "p: object", "size no_difference_seen"),
        ("no-number", TYPED, "typeof o !== 'object'", "false", "bad no_difference_seen"),
    ]);
}

/// What goes through a whole tree comes to its end: where it may not get deeper, a list is
/// empty and a field that may be missing is not there.
#[test]
fn trees_come_to_an_end() {
    const NODE: &str = "export interface Node { name: string; left?: Node; right?: Node; all?: Node[]; any?: Node[] }\nexport class E { private n = 0; size(c: Node): number { if (c.all) return 1 + c.all.reduce((n, x) => n + this.size(x), 0); return this.n; } }\n";
    const ITEM: &str = "export interface Item { id: number; text: string; replies: Item[] }\nexport function count(all: Item[]): number { let n = 0; for (const c of all) n += 1 + count(c.replies); return n; }\n";
    const DIR: &str = "export interface Dir { files: string[]; dirs: Map<string, Dir> }\nexport function all(d: Dir): string[] { return [...d.files, ...[...d.dirs].flatMap(([k, x]) => all(x).map(f => `${k}/${f}`))]; }\n";
    const TREE: &str = "export interface Item { id: string; items: Item[] }\nexport class Tree { private all: Item[] = []; set(all: Item[]) { this.all = all; } ids(): string[] { const out: string[] = []; const go = (x: Item) => { out.push(x.id); x.items.forEach(go); }; this.all.forEach(go); return out; } }\n";
    const RULE: &str = "export interface Cond { field?: string; all?: Cond[]; any?: Cond[]; not?: Cond }\nexport interface Rule { name: string; when: Cond }\nexport function fields(rules: Rule[]): string[] { const go = (c: Cond): string[] => [...(c.field ? [c.field] : []), ...[...(c.all ?? []), ...(c.any ?? []), ...(c.not ? [c.not] : [])].flatMap(go)]; return rules.flatMap(r => go(r.when)); }\n";
    const LOOP: &str = "export interface Loop { v: number; next: Loop }\nexport function last(l: Loop): number { let n = 0; while (l) { n = l.v; l = l.next; } return n; }\n";
    all_tried("trees", &[
        ("typed", &NODE.replace("c: Node", "c: any"), "c: any", "c: Node", "E.size no_difference_seen"),
        ("class", NODE, "1 + c.all", "2 + c.all", "E.size different o = new E(); o.size("),
        ("list", ITEM, "let n = 0; for (const c of all) n += 1 + count(c.replies); return n;", "return all.reduce((n, c) => n + 1 + count(c.replies), 0);", "count no_difference_seen"),
        ("list-other", ITEM, "1 + count(c.replies)", "Math.max(1, count(c.replies))", "count different all = "),
        ("map", DIR, "[...d.dirs].flatMap", "Array.from(d.dirs).flatMap", "all no_difference_seen"),
        ("map-other", DIR, "`${k}/${f}`", "f", "all different d = "),
        ("held", TREE, "x.items.forEach(go)", "for (const y of x.items) go(y)", "Tree.ids no_difference_seen"),
        ("held-other", TREE, "out.push(x.id); x.items.forEach(go);", "x.items.forEach(go); out.push(x.id);", "Tree.ids different o = new Tree(); "),
        ("needed", RULE, "rules.flatMap(r => go(r.when))", "rules.map(r => r.when).flatMap(go)", "fields no_difference_seen"),
        ("needed-other", RULE, "...(c.not ? [c.not] : [])", "", "fields different rules = "),
        // There is none without an end.
        ("endless", LOOP, "let n = 0; while (l) { n = l.v; l = l.next; } return n;", "let n = 0; for (; l; l = l.next) n = l.v; return n;", "last not_compared the type of a parameter is too large"),
    ]);
}

/// `o.release(result)` for `result = o.get()`, and `o.toggle(result.id)`: what a call gave is
/// handed back to the object or to the other functions, and not only something like it.
#[test]
fn values_are_handed_back() {
    const TODOS: &str = "export interface Todo { id: string; text: string; done: boolean }\nexport function createTodos() { let all: Todo[] = []; let n = 0; return { add(text: string): Todo { const t = { id: `t${++n}`, text, done: false }; all = [...all, t]; return t; }, toggle(id: string): void { all = all.map(t => t.id === id ? { ...t, done: !t.done } : t); }, list(): Todo[] { return all; } }; }\n";
    const POOL: &str = "export interface Conn { id: number; busy: boolean }\nexport function createPool(max: number) { const free: Conn[] = [], out = new Set<Conn>(); let n = 0; return { get(): Conn | null { const c = free.pop() ?? (n < max ? { id: ++n, busy: false } : null); if (!c) return null; c.busy = true; out.add(c); return c; }, release(c: Conn): boolean { if (!out.delete(c)) return false; c.busy = false; free.push(c); return true; }, used: () => out.size }; }\n";
    const FILES: &str = "export interface File { name: string; open: boolean }\nexport function createFiles() { const all: File[] = []; return { async open(name: string): Promise<File> { const f = { name, open: true }; all.push(f); return f; }, async finish(f: File): Promise<number> { const i = all.indexOf(f); if (i < 0) return -1; all.splice(i, 1); return all.length; } }; }\n";
    const TODO: &str = "export class Todo { private items: { id: string; text: string; done: boolean }[] = []; private n = 0; add(text: string) { const item = { id: `t${++this.n}`, text, done: false }; this.items.push(item); return item; } toggle(id: string) { const t = this.items.find(x => x.id === id); if (t) t.done = !t.done; return t?.done; } remove(id: string) { this.items = this.items.filter(x => x.id !== id); } list() { return this.items.map(x => `${x.text}:${x.done}`); } }\n";
    const CONNS: &str = "export interface Conn { id: number; busy: boolean }\nexport class Pool { private free: Conn[] = []; private n = 0; private out = new Set<Conn>(); get(): Conn { const c = this.free.pop() ?? { id: ++this.n, busy: true }; c.busy = true; this.out.add(c); return c; } release(c: Conn): void { if (!this.out.delete(c)) throw new Error('unknown'); c.busy = false; this.free.push(c); } }\n";
    const LOADS: &str = "export interface Row { id: number }\nexport class Rows { private all: Row[] = []; private n = 0; async open(): Promise<Row> { const r = { id: ++this.n }; this.all.push(r); await Promise.resolve(); return r; } async close(r: Row): Promise<number> { const i = this.all.indexOf(r); if (i < 0) return -1; this.all.splice(i, 1); return this.all.length; } }\n";
    const TABS: &str = "export interface Tab { title: string; pos: number }\nexport class Tabs { private all: Tab[] = []; open(title: string): Tab { const t = { title, pos: this.all.length }; this.all.push(t); return t; } close(tab: Tab): void { const i = this.all.indexOf(tab); if (i >= 0) this.all.splice(i, 1); } at(pos: number): string | null { return this.all.find(t => t.pos === pos)?.title ?? null; } }\n";
    const LIST: &str = "export interface Item { id: number }\nexport class List { private items: Item[] = []; private n = 0; fill(): Item[] { this.items.push({ id: ++this.n }, { id: ++this.n }); return this.items; } remove(item: Item): boolean { const i = this.items.indexOf(item); if (i < 0) return false; this.items.splice(i, 1); return true; } }\n";
    const SHIFTED: &str = "export interface Item { id: number }\nexport class Shifted { private items: Item[] = []; private out: Item[] = []; private n = 0; fill(): Item[] { const a = { id: ++this.n }, b = { id: ++this.n }; this.items.push(a, b); this.out.splice(0, 9, a, b); return this.out; } remove(item: Item): boolean { this.out.shift(); const i = this.items.indexOf(item); if (i < 0) return false; this.items.splice(i, 1); return true; } }\n";
    const DATED: &str = "export interface Entry { at: Date; tags: Set<string>; more: Record<string, number> }\nexport class Diary { private all: Entry[] = []; write(tag: string): Entry { const e = { at: new Date(0), tags: new Set([tag]), more: {} }; this.all.push(e); return e; } drop(e: Entry): void { this.all = this.all.filter(x => x !== e); } count(): number { return this.all.length; } }\n";
    const REST: &str = "export interface Box { id: number }\nexport function createBoxes() { let all: Box[] = []; let n = 0; return { make(): Box { const b = { id: ++n }; all.push(b); return b; }, cut(...some: Box[]): void { all = all.filter(b => !some.includes(b)); }, count: () => all.length }; }\n";
    const RANKS: &str = "export function createRanks() { const m = new WeakMap<object, number>(); let n = 0; return { put(o: object): number { const r = m.get(o) ?? ++n; m.set(o, r); return r; } }; }\n";
    const ROWS: &str = "export interface Row { id: number; rev: number }\nexport function createRows() { const m = new Map<number, Row>(); let n = 0; return { add(): Row { const r = { id: ++n, rev: 1 }; m.set(r.id, r); return r; }, save(id: number): boolean { const r = m.get(id); if (!r) return false; m.set(id, { ...r, rev: r.rev + 1 }); return true; } }; }\n";
    const ENTRIES: &str = "export class Entry { readonly key: string; private hash = 0; constructor(key: string) { this.key = key; } code(): number { if (!this.hash) for (const c of this.key) this.hash = (this.hash * 31 + c.charCodeAt(0)) | 0; return this.hash; } }\nexport function createIndex() { const nodes: Entry[] = []; return { add(key: string): Entry { const n = new Entry(key); nodes.push(n); return n; }, all(): Entry[] { return [...nodes]; }, find(key: string): number { const code = new Entry(key).code(); return nodes.findIndex(n => n.code() === code && n.key === key); } }; }\n";
    const DESK: &str = "export class Ticket { readonly id: number; private reads = 0; constructor(id: number) { this.id = id; } read(): number { this.reads++; return this.id; } }\nexport function createDesk() { const all = new Map<number, Ticket>(); return { take(): Ticket { const t = new Ticket(all.size + 1); all.set(t.id, t); return t; }, has(id: number): boolean { const t = all.get(id); return t !== undefined && t.read() === id; } }; }\n";
    const DESKS: &str = "export class Ticket { readonly id: number; private reads = 0; constructor(id: number) { this.id = id; } read(): number { this.reads++; return this.id; } }\nexport class Desk { private all = new Map<number, Ticket>(); take(): Ticket { const t = new Ticket(this.all.size + 1); this.all.set(t.id, t); return t; } has(id: number): boolean { const t = this.all.get(id); return t !== undefined && t.read() === id; } }\n";
    const FIELD: &str = "export class Bag { items: number[] = []; put(x: number): void { this.items.push(x); } }\n";
    const MARKS: &str = "export class Marks { private all = new Map<object, number>(); mark(o: object, n: number): void { this.all.set(o, n); } of(o: object): number | undefined { return this.all.get(o); } }\n";
    all_tried("handed-back", &[
        // A value that is another one by then is written as it was, as only that is true for both.
        ("moved", TABS, "if (i >= 0) this.all.splice(i, 1);", "if (i >= 0) { this.all.splice(i, 1); this.all.forEach((t, k) => { t.pos = k; }); }", "Tabs.close different "),
        ("moved-list", LIST, "this.items.splice(i, 1);", "this.items.splice(i, 2);", "List.remove different o = new List(); result = o.fill(); o.remove(result[0]); result -> [{ id: 2 }] / []"),
        ("moved-both", SHIFTED, "this.items.splice(i, 1);", "this.items.splice(i, 2);", "Shifted.remove different o = new Shifted(); result = o.fill(); o.remove(result[0]); o.remove(the earlier result[1]) -> true / false"),
        ("dated", DATED, "this.all = this.all.filter(x => x !== e);", "", "Diary.drop different o = new Diary(); result = o.write("),
        ("dated-same", DATED, "this.all.filter(x => x !== e)", "this.all.filter(x => !(x === e))", "Diary.drop no_difference_seen"),
        ("rest", REST, "all = all.filter(b => !some.includes(b));", "", "createBoxes different result2 = result.make(); result.cut(result2); result.count()"),
        ("rest-same", REST, "!some.includes(b)", "some.indexOf(b) < 0", "createBoxes no_difference_seen"),
        // Whoever got something still has it after other calls.
        ("still", LIST, "fill(): Item[] { this.items.push({ id: ++this.n }, { id: ++this.n }); return this.items; }", "fill(): Item[] { this.items.push({ id: ++this.n }, { id: ++this.n }); return [...this.items]; }", "List.fill different o = new List(); "),
        ("still-same", LIST, "this.items.push({ id: ++this.n }, { id: ++this.n });", "this.items.push({ id: ++this.n }); this.items.push({ id: ++this.n });", "List.fill no_difference_seen"),
        ("still-in-place", ROWS, "m.set(id, { ...r, rev: r.rev + 1 });", "r.rev++;", "createRows different result2 = result.add(); result.save(result2.id); result2 -> { id: 1, rev: 1 } / { id: 1, rev: 2 }"),
        ("still-in-place-same", ROWS, "{ ...r, rev: r.rev + 1 }", "{ id: r.id, rev: r.rev + 1 }", "createRows no_difference_seen"),
        // What is private may be filled by a later call, and nobody sees that.
        ("still-private", DESK, "t !== undefined && t.read() === id", "t !== undefined", "createDesk no_difference_seen"),
        ("still-private-class", DESKS, "t !== undefined && t.read() === id", "t !== undefined", "Desk.has no_difference_seen"),
        // If nothing else is not the same, nobody knows whether it counts. What can be seen is told.
        ("private-kept", ENTRIES, "n.code() === code && n.key === key", "n.key === key && n.code() === code", "createIndex not_compared it gives an object that is not the same in what is private"),
        ("private-list", ENTRIES, "return [...nodes];", "return nodes.slice(1);", "createIndex different result"),
        ("private-plain", "export class Money { private readonly cents: number; constructor(n: number) { this.cents = n; } text(): string { return `${this.cents}`; } }\nexport function money(n: number): Money { return new Money(n * 100); }\n", "n * 100", "n * 10", "money different n = "),
        // A field is read from the object itself, so it is no matter whether the list in it is a new one.
        ("still-field", FIELD, "this.items.push(x);", "this.items = [...this.items, x];", "Bag.put no_difference_seen"),
        // `object` is no number and no text.
        ("object-again", RANKS, "const r = m.get(o) ?? ++n; m.set(o, r); return r;", "const r = ++n; m.set(o, r); return r;", "createRanks different result.put({}); result.put(the same {}) -> 1 / 2"),
        ("object", MARKS, "new Map<object, number>()", "new WeakMap<object, number>()", "Marks.all no_difference_seen"),
        ("todo", TODOS, "done: !t.done", "done: true", "createTodos different result2 = result.add("),
        ("todo-same", TODOS, "t.id === id ? { ...t, done: !t.done } : t", "t.id !== id ? t : { ...t, done: !t.done }", "createTodos no_difference_seen"),
        ("pool", POOL, "free.push(c); ", "", "createPool different max = "),
        ("pool-state", POOL, "c.busy = false; ", "", "createPool different max = "),
        ("pool-same", POOL, "if (!out.delete(c)) return false;", "if (!out.has(c)) return false; out.delete(c);", "createPool no_difference_seen"),
        ("files", FILES, "all.splice(i, 1); ", "", "createFiles different result2 = await result.open("),
        ("files-same", FILES, "if (i < 0) return -1;", "if (i === -1) return -1;", "createFiles no_difference_seen"),
        ("class", TODO, "t.done = !t.done", "t.done = true", "Todo.toggle different o = new Todo(); result = o.add("),
        ("class-same", TODO, "this.items.find(x => x.id === id)", "this.items.filter(x => x.id === id)[0]", "Todo.toggle no_difference_seen"),
        ("class-object", CONNS, "this.free.push(c);", "", "Pool.release different o = new Pool(); result = o.get(); o.release(result); o.get()"),
        ("class-state", CONNS, "c.busy = false; ", "", "Pool.release different o = new Pool(); result = o.get(); o.release(result) -> undefined, and what it was given is { busy: false, id: 1 } then / undefined"),
        ("class-object-same", CONNS, "if (!this.out.delete(c)) throw new Error('unknown');", "const was = this.out.has(c); this.out.delete(c); if (!was) throw new Error('unknown');", "Pool.release no_difference_seen"),
        ("class-promise", LOADS, "this.all.splice(i, 1); ", "", "Rows.close different o = new Rows(); result = await o.open(); "),
        ("class-promise-same", LOADS, "if (i < 0) return -1;", "if (i === -1) return -1;", "Rows.close no_difference_seen"),
    ]);
}

/// Timers go off with a clock of their own, which `Date` shows as well.
#[test]
fn calls_of_an_object_overlap() {
    const GET: &str = "export class A {\n  n = 0; busy = false;\n  constructor(private readonly f: (k: string) => Promise<number>) {}\n  async get(k: string): Promise<number> { this.busy = true; try { const v = await this.f(k); this.n += v; return v; } finally { this.busy = false; } }\n}\n";
    const SEARCH: &str = "export class Search {\n  items: string[] = [];\n  private id = 0;\n  constructor(private readonly find: (q: string) => Promise<string[]>) {}\n  async run(q: string): Promise<void> { const id = ++this.id; const r = await this.find(q); if (id !== this.id) return; this.items = r; }\n}\n";
    const ONCE: &str = "export class Once {\n  private going = new Map<string, Promise<number>>();\n  constructor(private get: (url: string) => Promise<number>) {}\n  ask(url: string): Promise<number> { const p = this.going.get(url); if (p) return p; const q = this.get(url).finally(() => this.going.delete(url)); this.going.set(url, q); return q; }\n}\n";
    const LOCK: &str = "export class Lock {\n  private held = false; private all: (() => void)[] = [];\n  acquire(): Promise<void> { if (!this.held) { this.held = true; return Promise.resolve(); } return new Promise(r => this.all.push(r)); }\n  release(): void { const next = this.all.shift(); if (next) next(); else this.held = false; }\n  get waiting(): number { return this.all.length; }\n}\n";
    const ROOM: &str = "export class Room {\n  private used = 0; private all: (() => void)[] = [];\n  constructor(private readonly size: number = 2) {}\n  get free(): number { return this.size - this.used; }\n  async enter(): Promise<() => void> { if (this.used >= this.size) await new Promise<void>(r => this.all.push(r)); this.used++; let left = false; return () => { if (left) return; left = true; this.used--; this.all.shift()?.(); }; }\n}\n";
    const BATCH: &str = "export class Batch {\n  sent: string[][] = []; private some: string[] = []; private soon = false;\n  add(x: string): void { this.some.push(x); if (this.soon) return; this.soon = true; Promise.resolve().then(() => { this.soon = false; this.sent.push(this.some); this.some = []; }); }\n}\n";
    const PAGES: &str = "export class Pages {\n  items: number[] = []; private next: string | undefined;\n  constructor(private readonly load: (at?: string) => Promise<{ items: number[]; next?: string }>) {}\n  async more(): Promise<number[]> { const page = await this.load(this.next); this.items.push(...page.items); this.next = page.next; return page.items; }\n}\n";
    const PROFILE: &str = "export class Profile {\n  name = ''; error = '';\n  constructor(private readonly me: () => Promise<string>) {}\n  refresh(): void { this.me().then(n => { this.name = n; this.error = ''; }).catch(() => { this.error = 'offline'; }); }\n}\n";
    const BOTH: &str = "export class Both {\n  sum = 0; last = 0;\n  constructor(private readonly f: (k: string) => Promise<number>) {}\n  async add(a: string, b: string): Promise<void> { const x = await this.f(a).catch(() => 1), y = await this.f(b).catch(() => 2); this.sum += x - y; this.last = x; }\n}\n";
    const ALONE: &str = "export class Alone {\n  n = 0;\n  wait(): Promise<void> { this.n++; return new Promise(() => {}); }\n}\n";
    all_tried("overlap", &[
        ("busy", GET, "this.busy = true; ", "", "A.get different "),
        ("no-await", GET, "const v = await this.f(k); this.n += v; return v;", "return this.f(k).then(v => { this.n += v; return v; });", "A.get different "),
        ("one-more", GET, "const v = await this.f(k);", "const p = this.f(k); await null; const v = await p;", "A.get no_difference_seen"),
        ("then", GET, "try { const v = await this.f(k); this.n += v; return v; } finally { this.busy = false; }", "return this.f(k).then(v => { this.n += v; return v; }).finally(() => { this.busy = false; });", "A.get no_difference_seen"),
        ("stale", SEARCH, "if (id !== this.id) return; ", "", "Search.run different "),
        ("stale-same", SEARCH, "if (id !== this.id) return; this.items = r;", "if (id === this.id) this.items = r;", "Search.run no_difference_seen"),
        ("twice", ONCE, "if (p) return p; ", "", "Once.ask different "),
        ("twice-same", ONCE, "const p = this.going.get(url); if (p) return p;", "if (this.going.has(url)) return this.going.get(url)!;", "Once.ask no_difference_seen"),
        ("lock", LOCK, "this.held = true; ", "", "Lock.acquire different "),
        ("lock-wakes", LOCK, "if (next) next(); else this.held = false;", "this.held = false;", "Lock.release different "),
        ("lock-same", LOCK, "if (!this.held) { this.held = true; return Promise.resolve(); } return new Promise(r => this.all.push(r));", "return new Promise(r => { if (this.held) this.all.push(r); else { this.held = true; r(); } });", "Lock.acquire no_difference_seen"),
        // What it gives comes only after somebody else has called what they got.
        ("room", ROOM, " this.all.shift()?.();", "", "Room.enter different "),
        ("room-same", ROOM, "this.all.shift()?.();", "const next = this.all.shift(); if (next) next();", "Room.enter no_difference_seen"),
        ("batch", BATCH, "if (this.soon) return; ", "", "Batch.add different "),
        // A list that is changed later is not the same as one that is changed before it is read.
        ("list", PAGES, "this.items.push(...page.items);", "this.items = this.items.concat(page.items);", "Pages.more no_difference_seen"),
        // Nobody may rely on which of two answers comes first if they come at once.
        ("order", PROFILE, "this.me().then(n => { this.name = n; this.error = ''; }).catch(() => { this.error = 'offline'; });", "void (async () => { try { this.name = await this.me(); this.error = ''; } catch { this.error = 'offline'; } })();", "Profile.refresh no_difference_seen"),
        // Nothing was seen that brings it to its end.
        ("never", ALONE, "this.n++;", "this.n += 1;", "Alone.wait not_compared it waits for something that never comes"),
        ("never-seen", ALONE, "this.n++;", "this.n += 2;", "Alone.wait different "),
        // What a second look found: two requests at once instead of one after the other.
        ("at-once", BOTH, "const x = await this.f(a).catch(() => 1), y = await this.f(b).catch(() => 2);", "const [x, y] = await Promise.all([this.f(a).catch(() => 1), this.f(b).catch(() => 2)]);", "Both.add no_difference_seen"),
        ("how-long", BOTH, "this.sum += x - y;", "const s = x - y; this.sum += s;", "Both.add no_difference_seen"),
        ("at-once-not", BOTH, "await this.f(b).catch(() => 2)", "await this.f(b).catch(() => 3)", "Both.add different "),
        // What is asked for does not depend on what was asked before.
        ("swapped", "export class Cart {\n  constructor(private readonly find: (id: string) => Promise<{ price: number; name: string }>) {}\n  async sum(a: string, b: string): Promise<number> { const get = (id: string) => this.find(id).then(i => i.price, () => 1); const x = await get('a' + a); const y = await get('b' + b); return x - y; }\n}\n", "const x = await get('a' + a); const y = await get('b' + b);", "const [x, y] = await Promise.all([get('a' + a), get('b' + b)]);", "Cart.sum no_difference_seen"),
        // Two answers may be the same object.
        ("same-object", "export class Watcher {\n  changes = 0; private value: { size: number } | undefined;\n  constructor(private readonly read: () => { size: number }) {}\n  check(): boolean { const next = this.read(); if (next === this.value) return false; this.value = next; this.changes++; return true; }\n}\n", "if (next === this.value) return false; ", "", "Watcher.check different "),
        // Nobody waits for these, and the second one may still be done first.
        ("nobody", "export class View {\n  text = ''; private wanted = 0;\n  constructor(private readonly load: (id: number) => Promise<string>) {}\n  select(id: number): void { this.wanted = id; void this.load(id).then(t => { if (this.wanted === id) this.text = t; }, () => {}); }\n}\n", "if (this.wanted === id) ", "", "View.select different "),
        ("debounced", "export class Box {\n  found = ''; private timer: ReturnType<typeof setTimeout> | undefined; private version = 0;\n  constructor(private readonly find: (q: string) => Promise<string>) {}\n  input(q: string): void { clearTimeout(this.timer); this.timer = setTimeout(() => { void this.run(q); }, 200); }\n  private async run(q: string): Promise<void> { const mine = ++this.version; const r = await this.find(q).catch(() => ''); if (mine !== this.version) return; this.found = r; }\n}\n", "if (mine !== this.version) return; ", "", "Box.run different "),
        // Only the class itself can make one.
        ("private", "export class Lazy {\n  calls = 0; private busy = false;\n  private constructor(private readonly f: (n: number) => Promise<number>) {}\n  static of(f: (n: number) => Promise<number>): Lazy { return new Lazy(f); }\n  async run(n: number): Promise<number | null> { if (this.busy) return null; this.busy = true; try { this.calls++; return await this.f(n); } finally { this.busy = false; } }\n}\n", "if (this.busy) return null; ", "", "Lazy.run different "),
        ("finally", "export class Saver {\n  saving = false;\n  constructor(private readonly put: (s: string) => Promise<void>) {}\n  save(s: string): Promise<void> { this.saving = true; const p = this.put(s); p.catch(() => {}).then(() => { this.saving = false; }); return p; }\n}\n", "p.catch(() => {}).then(() => { this.saving = false; });", "void p.finally(() => { this.saving = false; }).catch(() => {});", "Saver.save no_difference_seen"),
    ]);
}

#[test]
fn time_passes() {
    const CACHE: &str = "export class Cache {\n  private items = new Map<string, number>();\n  private timer: ReturnType<typeof setInterval> | null;\n  constructor(private ttl = 100, every = 50) { this.timer = setInterval(() => this.clean(), every); (this.timer as any).unref?.(); }\n  private clean() { const now = Date.now(); for (const [k, end] of this.items) if (end <= now) this.items.delete(k); }\n  set(k: string) { this.items.set(k, Date.now() + this.ttl); }\n  get size() { return this.items.size; }\n  key(n: number) { return 'k' + n; }\n  stop() { if (this.timer) { clearInterval(this.timer); this.timer = null; } }\n}\n";
    const LATER: &str = "export class Later {\n  done = 0;\n  private t: any;\n  change() { clearTimeout(this.t); this.t = setTimeout(() => { this.done++; }, 300); }\n}\n";
    const FRESH: &str = "export class Fresh {\n  private at = 0;\n  put() { this.at = Date.now(); }\n  fresh() { return Date.now() - this.at < 1000; }\n}\n";
    const SLEEP: &str = "const sleep = (ms: number) => new Promise(r => setTimeout(r, ms));\nexport async function f(n: number, say: (n: number) => void) { await sleep(20); say(n); return n + 1; }\n";
    const ASKED: &str = "export function f(cb: () => void, n: number) { setTimeout(cb, n); }\n";
    all_tried("time", &[
        ("key", CACHE, "'k' + n", "'k' + n + 1", "Cache.key different "),
        ("key-same", CACHE, "return 'k' + n", "const s = 'k' + n; return s", "Cache.key no_difference_seen"),
        // Only the timer calls it.
        ("clean", CACHE, "end <= now", "end <= now + 40", "Cache.clean different o = new Cache("),
        ("clean-same", CACHE, "const now = Date.now()", "const now = new Date().getTime()", "Cache.clean no_difference_seen"),
        ("stop", CACHE, "clearInterval(this.timer); this", "this", "Cache.stop different "),
        ("inside", LATER, "this.done++", "this.done += 2", "Later.change different o = new Later(); o.change(); wait("),
        ("delay", LATER, "300", "400", "Later.change different "),
        ("clear", LATER, "clearTimeout(this.t); ", "", "Later.change different "),
        ("date", FRESH, "< 1000", "< 2000", "Fresh.fresh different "),
        ("sleep", SLEEP, "n + 1", "n + 2", "f different "),
        ("sleep-same", SLEEP, "n + 1", "1 + n", "f no_difference_seen"),
        ("sleep-longer", SLEEP, "20", "30", "f different "),
        // As long as nothing is done with them, functions only ask for timers.
        ("asked", ASKED, "cb, n", "cb, n + 1", "f different "),
        ("handle", ASKED, "setTimeout(cb, n);", "const t = setTimeout(() => cb(), n); t.unref();", "f no_difference_seen"),
        ("nobody", "export function f(n: number) { const t = setTimeout(() => { if (n > 2) throw new Error('x'); }, 5); return t.hasRef(); }\n", "n > 2", "n > 3", "f different n = 3 -> true, and it calls after 5 ms; an error that nobody catches / "),
        // What a review found.
        ("again", "export function f(cb: (s: string) => void) { let n = 0; const t = setInterval(() => { cb('i'); if (++n === 3) clearInterval(t); else setTimeout(() => cb('t'), 10); }, 10); }\n", "const t = setInterval(() => { cb('i'); if (++n === 3) clearInterval(t); else setTimeout(() => cb('t'), 10); }, 10);", "const go = () => { cb('i'); if (++n === 3) return; setTimeout(() => cb('t'), 10); setTimeout(go, 10); }; setTimeout(go, 10);", "f no_difference_seen"),
        ("refresh", "export class I { idle = false; private t = setTimeout(() => { this.idle = true; }, 100); touch() { this.idle = false; this.t.refresh(); } }\n", "this.t.refresh();", "clearTimeout(this.t); this.t = setTimeout(() => { this.idle = true; }, 100);", "I.touch no_difference_seen"),
        ("never-fails", "export async function f(cb: () => void, go: () => Promise<void>) { try { setTimeout(cb, 100); await go(); } catch { return 1; } return 2; }\n", "try { setTimeout(cb, 100); await go();", "setTimeout(cb, 100); try { await go();", "f no_difference_seen"),
        ("now", "export function f(out: number[], n: number) { out.push(n); return out; }\n", "out.push(n);", "setTimeout(() => out.push(n), 0);", "f different "),
        ("how-long", "export function sleep(ms: number) { return new Promise<void>(done => { setTimeout(done, ms); }); }\n", ", ms);", ", ms * 1000);", "sleep different "),
        ("method-long", "export class A { async f() { await new Promise(r => setTimeout(r, 100)); return 1; } }\n", "100", "10000", "A.f different "),
        ("product", "export class T { private m = new Map<string, number>(); put(k: string) { this.m.set(k, Date.now() + 5 * 60 * 1000); } has(k: string) { return (this.m.get(k) ?? 0) > Date.now(); } }\n", "5 * 60", "10 * 60", "T.put different "),
        ("race", "export async function f(p: () => Promise<number>) { let t; const late = new Promise<number>(r => { t = setTimeout(() => r(-1), 50); }); try { return await Promise.race([p(), late]); } finally { clearTimeout(t); } }\n", "r(-1)", "r(-2)", "f different "),
        ("unused", "export function f(cb: (n: number) => void, n: number) { const t = setInterval(() => { if (n >= 3) { clearInterval(t); return; } cb(n++); }, 10); }\n", "n >= 3", "n > 3", "f different "),
        ("many", "const sleep = (ms: number) => new Promise(r => setTimeout(r, ms));\nexport async function f(n: 1 | 2 | 3000) { for (let i = 0; i < n; i++) await sleep(1); return n; }\n", "return n;", "return n + 0;", "f no_difference_seen"),
        // A second one.
        ("unread", "export function f(el: HTMLElement, cb: (n: number) => void) { setTimeout(() => { el.focus(); cb(1); }, 10); }\n", "cb(1)", "cb(2)", "f not_compared a parameter has the type `HTMLElement`"),
        ("unread-later", "export function f(el: HTMLElement, cb: (n: number) => void) { void Promise.resolve().then(() => { el.focus(); cb(1); }); }\n", "cb(1)", "cb(2)", "f not_compared a parameter has the type `HTMLElement`"),
        ("days", "export class S { private at = Date.now(); expired() { return Date.now() - this.at > 7 * 24 * 60 * 60 * 1000; } }\n", "7 *", "30 *", "S.expired different "),
        ("far-off", "export function f(cb: () => void) { setTimeout(cb, 14 * 24 * 60 * 60 * 1000); }\n", "14 *", "15 *", "f different "),
        ("left", "export function f(p: Promise<number>) { let t: any; return Promise.race([p, new Promise<never>((_, no) => { t = setTimeout(() => no(new Error('late')), 30000); })]); }\n", "30000); })]);", "30000); })]).finally(() => clearTimeout(t));", "f no_difference_seen"),
        ("order", "async function log(n: number, cb: (n: number) => void) { await Promise.resolve(); await Promise.resolve(); cb(n); }\nconst sleep = (ms: number) => new Promise(r => setTimeout(r, ms));\nexport async function f(n: number, cb: (n: number) => void) { await sleep(10); log(n, cb).catch(() => {}); return n; }\n", "await sleep(10); log(n, cb).catch(() => {}); return n;", "return sleep(10).then(() => { log(n, cb).catch(() => {}); return n; }).then(x => x);", "f no_difference_seen"),
        ("whose", "export class A { private n = 0; private t: any; constructor() { this.t = setInterval(() => this.tick(), 100); } read() { return this.n; } private tick() { this.n++; } }\n", "return this.n; } private tick() { this.n++;", "const v = this.n; return v; } private tick() { this.n += 2;", "A.read no_difference_seen"),
        ("size", "export function f(size: number) { return size > 5 * 1024 * 1024; }\n", "5 *", "6 *", "f different "),
        // It has to come to an end in enough runs, also on a slow computer.
        ("often", "export function f(cb: () => void) { return setInterval(() => cb(), 5); }\n", "() => cb()", "() => { cb(); }", "f no_difference_seen"),
        ("number", "export function f(n: number) { return +setTimeout(() => {}, n) + n; }\n", "+ n;", "- n;", "f not_compared it looks at the number of a timer"),
    ]);
}

/// A method that cannot be run is in nobody's way if both only read what they share.
#[test]
fn reading_is_no_change() {
    // `start` cannot be run, and `label` was written in another way.
    let class = |fields: &str, start: &str, label: &str| format!("export class P {{\n  {fields}\n  start() {{ {start} }}\n  label(n: number) {{ return {label}; }}\n}}\n");
    let same = "P.label no_difference_seen";
    let refused = "P.label not_compared it depends on `start`, which cannot be run";
    let cases = [
        ("text", class("constructor(private readonly name: string) {}", "process.stdout.write(this.name);", "this.name + n"), same),
        ("literal", class("private step = 2;", "process.exit(this.step);", "this.step * n"), same),
        ("option", class("constructor(private o: { level: 'a' | 'b'; tags: string[] }) {}", "if (this.o.level === 'a') process.exit(this.o.tags.length);", "`${this.o.level}${n}`"), same),
        ("list", class("private all: string[] = ['a'];", "if (this.all.includes('b')) process.exit(1); process.exit(0);", "this.all.length + n"), same),
        // One of them changes it.
        ("set", class("private step = 2;", "this.step = process.pid;", "this.step * n"), refused),
        ("more", class("private step = 2;", "this.step += process.pid;", "this.step * n"), refused),
        ("part", class("private o = { n: 1 };", "this.o.n = process.pid;", "this.o.n * n"), refused),
        ("push", class("private all: number[] = [];", "this.all.push(process.pid);", "this.all.length + n"), refused),
        ("taken", class("private all: number[] = [];", "const { all } = this; all.push(process.pid);", "this.all.length + n"), refused),
        ("index", class("private all: number[] = [];", "this.all[0] = process.pid;", "this.all.length + n"), refused),
        ("given", class("private o: { n: number } = { n: 1 };", "Object.assign(this.o, { n: process.pid });", "this.o.n * n"), refused),
        ("unknown", class("private o: any = {};", "process.exit(this.o.n);", "this.o.n * n"), refused),
        // What the changed one does is only seen in the other.
        ("other-way", "export class P {\n  private step = 2;\n  start() { return process.pid + this.step; }\n  label(n: number) { this.step = n + 1; }\n}\n".to_string(), refused),
    ];
    let texts: Vec<(&str, String, &str, &str, &str)> = cases.iter().map(|(name, old, want)| (*name, old.clone(), "label(n: number) {", "label(n: number) { void 0;", *want)).collect();
    all_tried("reading", &texts.iter().map(|c| (c.0, c.1.as_str(), c.2, c.3, c.4)).collect::<Vec<_>>());
}

/// Something of the class itself and something of its objects with one name, and a getter that
/// is a field now.
#[test]
fn parts_with_one_name_are_told_apart() {
    let rate = "export class P {\n  private v = 1;\n  static mul(n: number) { return n * 2; }\n  mul(n: number) { return n * this.v; }\n  bump() { this.v += 1; }\n}\n";
    let uses = rate.replace("return n * this.v", "return P.mul(n) + this.v");
    let get = "export class P {\n  private v = 1;\n  get x() { return this.v; }\n  bump() { this.v += 1; }\n  more() { return this.v + 1; }\n}\n";
    let fixed = get.replace("get x() { return this.v; }", "get x() { return 3; }");
    let hidden = fixed.replace("get x()", "get #x()").replace("this.v + 1", "this.v + this.#x");
    let all: Vec<(&str, &str, String, i32, &[&str])> = vec![
        ("static", rate, rate.replace("n * 2", "n * 3"), 1, &["P.static mul different P.mul("]),
        ("object", rate, rate.replace("n * this.v", "n * this.v + 1"), 1, &["P.mul different o = new P(); o.mul("]),
        // Only one of them does something else.
        ("one", rate, rate.replace("n * 2", "n * 3").replace("n * this.v", "this.v * n"), 1, &["P.static mul different P.mul(", "P.mul no_difference_seen"]),
        ("other", rate, rate.replace("n * 2", "2 * n").replace("n * this.v", "n * this.v + 1"), 1, &["P.static mul no_difference_seen", "P.mul different o = new P(); o.mul("]),
        ("none", rate, rate.replace("n * 2", "2 * n").replace("n * this.v", "this.v * n"), 0, &["P.static mul no_difference_seen", "P.mul no_difference_seen"]),
        ("used", &uses, uses.replace("n * 2", "2 * n").replace("+ this.v", "- this.v"), 1, &["P.static mul no_difference_seen", "P.mul different o = new P(); o.mul("]),
        // One of them is gone.
        ("gone", rate, rate.replace("  static mul(n: number) { return n * 2; }\n", "").replace("n * this.v", "n * this.v + 1"), 1, &["P.mul different o = new P(); o.mul("]),
        ("field", get, get.replace("get x() { return this.v; }", "x = 1;").replace("this.v + 1", "1 + this.v"), 1, &["P.x different o = new P(); ", "P.more no_difference_seen"]),
        // Nobody would see it by reading, but a copy of the object has it now.
        ("same-field", &fixed, fixed.replace("get x() { return 3; }", "x = 3;"), 0, &["P.x not_compared reading it gave the same, but it is a field in only one of the versions"]),
        ("hidden-field", &hidden, hidden.replace("get #x() { return 3; }", "#x = 3;"), 0, &["P.#x no_difference_seen"]),
    ];
    // Not all at once: a slow machine would give up on other tests.
    std::thread::scope(|t| {
        for part in 0..3 {
            let mine = all.iter().skip(part).step_by(3);
            t.spawn(move || mine.for_each(|(name, old, new, code, want)| {
                let dir = repository(&format!("one-name-{name}"), &[("a.ts", old)]);
                write(&dir, &[("a.ts", new)]);
                let all = json(&dir, &[]);
                let found = told(&all);
                assert!(found.len() == want.len() && found.iter().zip(*want).all(|(a, w)| a.starts_with(w)), "{name}: {found:#?}");
                assert_eq!(all["exit_code"], *code, "{name}");
            }));
        }
    });
}

/// Methods that changed together, and that need something that the other version does not have.
#[test]
fn of_several_methods_it_is_said_which_one_it_is() {
    let cal = "export class Cal {\n  static week(n: number) { return Math.floor(n / 7); }\n  static quarter(n: number) { return Math.floor(n / 3) + 1; }\n  static info(n: number) { return { w: this.week(n), q: this.quarter(n) }; }\n}\n";
    let cal_now = |helpers: &str| format!("export class Cal {{\n  static week(n: number) {{ return weekOf(n); }}\n  static quarter(n: number) {{ return quarterOf(n); }}\n  static info(n: number) {{ return infoOf(n); }}\n}}\nfunction infoOf(n: number) {{ return {{ w: weekOf(n), q: quarterOf(n) }}; }}\n{helpers}");
    let (week, quarter) = ("function weekOf(n: number) { return Math.floor(n / 7) + 1; }\n", "function quarterOf(n: number) { return Math.floor(n / 3) + 1; }\n");
    let slug = "export class Slug {\n  constructor(private s: string) {}\n  private a(s: string) { return s; }\n  private b(s: string) { return `${s}`; }\n  text() { return this.b(this.a(this.s)); }\n  len() { return this.s.length; }\n}\n";
    let slug_now = "const low = (s: string) => s.toLowerCase();\nconst more = (n: number) => n + 1;\nexport class Slug {\n  constructor(private s: string) {}\n  private a(s: string) { return low(s); }\n  private b(s: string) { return low(s); }\n  text() { return this.b(this.a(this.s)); }\n  len() { return more(this.s.length); }\n}\n";
    let half = "const norm = { f: (s: string) => s };\nexport class C {\n  private a: string[] = [];\n  add(s: string) { this.a.push(norm.f(this.key(s))); }\n  private key(s: string) { return `${s}`; }\n  all() { return this.a.join(); }\n  len() { return this.a.length; }\n}\n";
    let half_now = half.replace("=> s }", "=> s.trim() }").replace("return `${s}`;", "return s.trim();").replace("this.a.length;", "more(this.a.length);") + "const more = (n: number) => n + 1;\n";
    let retry = "export class Retry {\n  private max = 3;\n  private again(n: number) { return n < this.max; }\n  api() { return { again: (n: number) => this.again(n) }; }\n  left(n: number) { return this.again(n) ? this.max - n : 0; }\n  limit() { return this.max; }\n}\n";
    let retry_now = retry.replace("return n < this.max;", "return this.#fits(n);").replace("return this.max;", "return this.#top();").replace("  api()", "  #fits(n: number) { return this.max > n; }\n  #top() { return this.max + this.more; }\n  private more = 1;\n  api()");
    let keep = "export class Keep {\n  private rows: string[] = [];\n  add(s: string) { this.rows.push(s); }\n  size() { return this.rows.length - 1; }\n}\n";
    let keep_now = keep.replace("rows", "lines").replace("length - 1", "length");
    let plugins = "type P = { name: string; stop?: () => void };\nexport class Plugins {\n  private all = new Map<string, P>();\n  add(p: P) { this.all.set(p.name, p); }\n  private stop(p: P) { p.stop?.(); }\n  clear() { for (const p of this.all.values()) this.stop(p); this.all.clear(); }\n  names() { return [...this.all.keys()]; }\n}\n";
    let plugins_now = plugins.replace("this.stop(p); this.all.clear();", "this.stop(p); this.all = new Map();").replace("{ p.stop?.(); }", "{ quiet(() => p.stop?.()); }").replace("[...this.all.keys()]", "sorted([...this.all.keys()])") + "function quiet(f: () => void) { try { f(); } catch {} }\nconst sorted = (all: string[]) => all.reverse();\n";
    let all: Vec<(&str, &str, String, &[&str])> = vec![
        ("helpers", cal, cal_now(&format!("{week}{quarter}")), &["Cal.week different ", "Cal.quarter no_difference_seen", "Cal.info different "]),
        ("wrong-too", cal, cal_now(&format!("{week}{}", quarter.replace("+ 1", "+ 2"))), &["Cal.week different ", "Cal.quarter different ", "Cal.info different "]),
        // Each of them would be enough, also if they need what is new.
        ("slug", slug, slug_now.into(), &["Slug.a not_compared something is different, but only together", "Slug.b not_compared something is different, but only together", "Slug.len different "]),
        // The other half is something that both versions have.
        ("half", half, half_now, &["C.key not_compared something is different, but only together", "C.len different "]),
        ("private", retry, retry_now, &["Retry.again no_difference_seen", "Retry.limit different "]),
        // The old text fills a list that nobody reads any more.
        ("renamed", keep, keep_now, &["Keep.add not_compared it differs only after calls of others", "Keep.size different "]),
        ("inside", plugins, plugins_now, &["Plugins.stop different ", "Plugins.clear different ", "Plugins.names different "]),
    ];
    std::thread::scope(|t| {
        for (name, old, new, want) in &all {
            t.spawn(move || {
                let all = tried(&format!("several-{name}"), old, new);
                let of_class: Vec<_> = all.iter().filter(|a| a.split(' ').next().is_some_and(|n| n.contains('.'))).collect();
                assert!(of_class.len() == want.len() && of_class.iter().zip(*want).all(|(a, w)| a.starts_with(w)), "{name}: {all:#?}");
            });
        }
    });
    // What is new comes from another file, and it is said whose difference it is.
    let dir = repository("several-files", &[("a.ts", cal), ("b.ts", "export const one = 1;\n")]);
    let now = cal_now("").replace("export class", "import { weekOf } from './b';\nimport { quarterOf } from './c';\nexport class");
    write(&dir, &[("a.ts", &now), ("b.ts", &format!("export const one = 1;\nexport {week}")), ("c.ts", &format!("export {quarter}"))]);
    let (code, out) = run(&dir, &[]);
    assert!(code == 1 && out.contains("✗ Cal.week: not the same") && out.contains("~ Cal.quarter: no difference in") && out.contains("but that is explained by `week`, `info`"), "{out}");
    let all = json(&dir, &[]);
    let quarter = all["files"][0]["functions"].as_array().and_then(|f| f.iter().find(|f| f["name"] == "Cal.quarter")).cloned().unwrap_or_default();
    assert!(quarter["status"] == "no_difference_seen" && quarter["explained_by"] == serde_json::json!(["week", "info"]), "{all:#}");
}

/// What an independent look at mixed classes found to be blamed on the wrong ones.
#[test]
fn what_a_review_of_mixed_classes_found() {
    let limit = "export class Lim {\n  private hits = 0;\n  private open = false;\n  hit() { this.hits++; if (this.hits > 2) this.open = true; }\n  blocked() { return this.open; }\n}\n";
    let state = "let on = false;\nexport class Lamp {\n  start() { on = true; }\n  lit() { return on; }\n}\n";
    let tag = "export class Tag {\n  private s = 'a';\n  both() { return `<${this}>`; }\n  set(s: string) { this.s = s; }\n  static kind() { return 'tag'; }\n}\n";
    let made = "let made = 0;\nexport class Obj {\n  private n = 0;\n  static count() { return made; }\n  add(k: number) { this.n += k; return this.n; }\n  twice(k: number) { return k * 2; }\n}\n";
    let door = "export class Conn {\n  private up = false;\n  private n = 0;\n  open() { this.up = true; return 'ok'; }\n  send(s: string) { if (!this.up) throw new Error('closed'); this.count(s); }\n  private count(s: string) { this.n += s.length; }\n  get sent() { return this.n; }\n}\n";
    let others = "not_compared it differs only after calls of others";
    let all: Vec<(&str, &str, String, Vec<String>)> = vec![
        // Another name for a field, and the one that reads it means the opposite now.
        ("flipped", limit, limit.replace("open", "closed").replace("return this.closed", "return !this.closed"), vec![format!("Lim.hit {others}"), "Lim.blocked different ".into()]),
        ("module", state, "let active = false;\nexport class Lamp {\n  start() { active = true; }\n  lit() { return !active; }\n}\n".into(), vec![format!("Lamp.start {others}"), "Lamp.lit different ".into()]),
        // The reason is something new, and not the one that is different as well.
        ("new-text", tag, tag.replace("this.s = s;", "this.s = `${s}`;").replace("'tag'", "'TAG'").replace("  static kind", "  toString() { return this.s; }\n  static kind"), vec!["Tag.set not_compared something is different, but only together".into(), "Tag.kind different ".into()]),
        ("new-field", made, made.replace("private n = 0;", "private n = 0;\n  private id = ++made;").replace("this.n += k;", "this.n = this.n + k;").replace("k * 2", "k * 3"), vec!["Obj.add not_compared something is different, but only together".into(), "Obj.twice different ".into()]),
        // Calls do come to it.
        ("before-it", door, door.replace("s.length;", "s.length + 1;").replace("'ok'", "'OK'"), vec!["Conn.open different ".into(), format!("Conn.count {others}")]),
    ];
    std::thread::scope(|t| {
        for (name, old, new, want) in &all {
            t.spawn(move || {
                let all = tried(&format!("mixed-{name}"), old, new);
                assert!(all.len() == want.len() && all.iter().zip(want).all(|(a, w)| a.starts_with(w)), "{name}: {all:#?}");
            });
        }
    });
}

/// If it is not known which part of a class makes a difference, what the class does is shown.
#[test]
fn a_difference_that_nobody_is_blamed_for_is_shown() {
    let slug = "export class Slug {\n  constructor(private s: string) {}\n  private a(s: string) { return s; }\n  private b(s: string) { return `${s}`; }\n  text() { return this.b(this.a(this.s)); }\n}\n";
    let low = slug.replace("{ return s; }", "{ return s.toLowerCase(); }").replace("return `${s}`;", "return s.toLowerCase();");
    let dir = repository("nobody", &[("a.ts", slug)]);
    write(&dir, &[("a.ts", &low)]);
    let (code, out) = run(&dir, &[]);
    assert!(code == 1 && out.contains("✗ Slug: not the same\n      o = new Slug(") && out.contains(".text()  ->  before: ") && out.contains("seen with Slug.a, Slug.b\n") && out.contains("only together with others"), "{out}");
    let all = json(&dir, &[]);
    for f in all["files"][0]["functions"].as_array().unwrap() {
        let text = |k: &str| f["seen"][k]["code"].as_str().unwrap_or_default();
        assert!(f["status"] == "not_compared" && text("arguments").ends_with(".text()") && text("now") == text("before").to_lowercase() && text("now") != text("before"), "{all:#}");
    }
    // One that is blamed shows its own, so nothing is said twice.
    let more = |t: &str, n: &str| t.replace("  text()", &format!("  len() {{ return this.s.length{n}; }}\n  text()"));
    let dir = repository("somebody", &[("a.ts", &more(slug, ""))]);
    write(&dir, &[("a.ts", &more(&low, " + 1"))]);
    let (code, out) = run(&dir, &[]);
    assert!(code == 1 && out.contains("✗ Slug.len: not the same") && !out.contains("✗ Slug: "), "{out}");
    // Nothing is shown where there is none.
    let dir = repository("nobody-same", &[("a.ts", slug)]);
    write(&dir, &[("a.ts", &slug.replace("{ return s; }", "{ const t = s; return t; }").replace("return `${s}`;", "return s;"))]);
    let (code, out) = run(&dir, &[]);
    assert!(code == 0 && !out.contains('✗') && !json(&dir, &[]).to_string().contains("\"seen\""), "{out}");
}

/// A body that only throws has nothing else to show. One that may do more was never seen doing it.
#[test]
fn what_only_throws_is_compared_by_that() {
    let store = "export class Store {\n  async get(_key: string): Promise<string> { throw new Error('get() is missing'); }\n  size(): number { throw new Error('size() is missing'); }\n}\n";
    all_tried("throws", &[
        ("same", store, "_key: string", "key: string", "Store.get no_difference_seen"),
        // Nobody compares the texts of errors, and here nothing else has changed.
        ("text", store, "'size() is missing'", "'size is missing'", "Store.size not_compared it threw for all arguments"),
        ("other", store, "new Error('size()", "new TypeError('size()", "Store.size not_compared it threw for all arguments"),
        ("no-more", store, "{ throw new Error('size() is missing'); }", "{ return 0; }", "Store.size different "),
        ("gate", "export class Gate {\n  open(n: number) { if (n !== Math.PI * 1234.5) throw new Error('no'); return 1; }\n}\n", "return 1;", "return 2;", "Gate.open not_compared it threw for all arguments"),
        ("second", "export class Late {\n  open(n: number): number { const t = n; throw new Error('no'); }\n}\n", "const t = n;", "const t = n + 1;", "Late.open not_compared it threw for all arguments"),
        ("function", "export function gone(_a: string, b = {}): string { throw new Error('gone'); }\n", "_a: string", "a: string", "gone no_difference_seen"),
        ("function-gate", "export function gate(s: string, b = {}) { if (s !== 'a' + 'kq' + 'z') throw new Error('no'); return 1; }\n", "return 1;", "return 2;", "gate not_compared it threw for all arguments"),
    ]);
}

/// Methods that are handed out in a field, or that wait for another one.
#[test]
fn methods_are_reached_as_a_program_would_do_it() {
    const API: &str = "interface Api { add(s: string): number; size(): number; first(): string | undefined }\nexport class Plugin {\n  private all: string[] = [];\n  api!: Api;\n  install() { this.api = { add: this.add.bind(this), size: () => this.all.length, first: () => this.first() }; }\n  private add(s: string) { this.all.push(s); return this.all.length; }\n  private first() { return this.all[0]; }\n}\n";
    const READY: &str = "export class Kernel {\n  private ready = false;\n  private all: number[] = [];\n  init() { if (this.ready) throw new Error('twice'); this.ready = true; }\n  a() { return 1; }\n  b() { return 2; }\n  c() { return 3; }\n  d() { return 4; }\n  e() { return 5; }\n  f() { return 6; }\n  private need() { if (!this.ready) throw new Error('not yet'); }\n  sum() { this.need(); return this.all.reduce((x, y) => x + y, 0); }\n  push(n: number) { this.need(); this.all.push(n); return this.all.length; }\n}\n";
    const BOUND: &str = "export class Counter {\n  private n = 0;\n  api!: { up(k: number): number };\n  install() { this.api = { up: this.up.bind(this) }; }\n  up(k: number) { this.n += k; return this.n; }\n  down(k: number) { this.n -= k; return this.n; }\n}\n";
    let (frozen, nested) = (API.replace("{ add: this.add.bind(this)", "Object.freeze({ add: this.add.bind(this)").replace("this.first() };", "this.first() });"), API.replace("api!: Api", "api!: { v1: Api }").replace("this.api = {", "this.api = { v1: {").replace("this.first() };", "this.first() } };"));
    let maybe = API.replace("install() { this.api = {", "install(on: boolean) { if (on) this.api = {");
    all_tried("reached", &[
        ("api", API, "this.all.push(s);", "this.all.push(s, s);", "Plugin.add different o = new Plugin(); o.install(); o.api.add("),
        ("api-arrow", API, "this.all[0]", "this.all.at(-1)", "Plugin.first different "),
        ("api-same", API, "return this.all[0]", "const s = this.all[0]; return s", "Plugin.first no_difference_seen"),
        ("api-frozen", &frozen, "this.all[0]", "this.all.at(-1)", "Plugin.first different "),
        ("api-nested", &nested, "this.all[0]", "this.all.at(-1)", "Plugin.first different "),
        ("api-maybe", &maybe, "this.all[0]", "this.all.at(-1)", "Plugin.first different "),
        ("api-bound", BOUND, "this.up.bind(this)", "this.down.bind(this)", "Counter.install different "),
        ("ready", READY, "x + y", "x - y", "Kernel.sum different o = new Kernel(); o.init(); "),
        ("ready-same", READY, "return this.all.length;", "const k = this.all.length; return k;", "Kernel.push no_difference_seen"),
    ]);
}

/// What a review of reading and writing found.
#[test]
fn what_a_review_of_reading_and_writing_found() {
    let class = |fields: &str, start: &str, label: &str| format!("export class P {{\n  {fields}\n  start() {{ {start} process.stdout.write('x'); }}\n  label(n: number) {{ return {label} ? 'on' : 'off'; }}\n}}\n");
    let sure = class("private count?: number = 0;", "this.count!++;", "(this.count ?? 0) > 0");
    let cast = class("private mode: string | number = '';", "(this.mode as string) = 'a';", "this.mode !== ''");
    let given = "export class P {\n  constructor(private level: string) { if (level === 'debug') process.stdout.write('on'); }\n  label(n: number) { return this.level === 'debug' ? 'on' : 'off'; }\n}\n";
    let taken = "export class P {\n  private mode = '';\n  label(n: number) { return this.mode !== '' ? 'on' : 'off'; }\n  set(m: number) { this.mode = String(m); }\n}\n";
    let other_type = taken.replace("set(m: number)", "set(m: string)").replace("'on'", "'ON'");
    let apart = "export class P {\n  private mode = '';\n  label(n: number) { return n > 0 ? 'on' : 'off'; }\n  set(m: number) { this.mode = String(m); }\n}\n";
    let apart_now = apart.replace("set(m: number)", "set(m: string)").replace("n > 0", "0 < n");
    let hidden = "export interface O { a: number }\nexport class P {\n  private x = 0;\n  api = { add: this.add.bind(this) };\n  private add(o: O) { this.x += o.a; return this.x; }\n  go(o: O) { return this.add(o); }\n}\n";
    let more = hidden.replace("a: number", "a: number; b: number").replace("+= o.a", "+= o.a + o.b");
    let open = hidden.replace("private add", "add");
    let union = "export type O = { kind: 'a'; n: number } | { kind: 'b'; s: string };\nexport function label(o: O): string { return o.kind === 'a' ? String(o.n) : o.s; }\n";
    let named = "interface A { kind: 'a'; n: number }\ninterface B { kind: 'b'; s: string }\nexport function label(o: A | B): string { return o.kind === 'a' ? String(o.n) : o.s; }\n";
    let wider = |t: &str| t.replace("s: string }", "s: string; t: number }").replace(": o.s;", ": o.s + '!';");
    all_tried("read-write", &[
        ("own-type", &open, "add(o: O)", "add(o: string)", "P.add not_compared the parameters have other types now"),
        ("own-type-hidden", hidden, hidden, &more, "P.add not_compared "),
        ("union", union, union, &wider(union), "label not_compared the parameters have other types now"),
        ("union-named", named, named, &wider(named), "label not_compared the parameters have other types now"),
        // One that is gone is not tried.
        ("union-less", union, union, &union.replace(" | { kind: 'b'; s: string };", ";").replace("o.kind === 'a'", "'a' === o.kind"), "label no_difference_seen"),
        ("sure", &sure, "'on'", "'ON'", "P.label not_compared it depends on `start`"),
        ("cast", &cast, "'on'", "'ON'", "P.label not_compared it depends on `start`"),
        ("given", given, "'on' : 'off'", "'ON' : 'off'", "P.label not_compared it depends on `constructor`"),
        ("other-type", taken, taken, &other_type, "P.label not_compared it may depend on `set`, whose parameters have other types now"),
        ("other-type-apart", apart, apart, &apart_now, "P.label no_difference_seen"),
    ]);
}

/// What a second review of that found: how a field says its functions are called, and
/// members that were left out without a word.
#[test]
fn what_a_second_review_of_fields_with_functions_found() {
    const OVER: &str = "export interface Api { add(s: string): number; add(n: number): number }\nexport class P {\n  private all: string[] = [];\n  api!: Api;\n  install() { this.api = { add: this.add.bind(this) }; }\n  private add(x: string | number): number { this.all.push(String(x)); return typeof x === 'number' ? x * 2 : this.all.length; }\n}\n";
    const NULL: &str = "export class P {\n  private all: string[] = [];\n  api: { add(s: string): number } | null = null;\n  install() { this.api = { add: this.add.bind(this) }; }\n  private add(s: string, quiet?: boolean) { this.all.push(s); return quiet ? 0 : this.all.length; }\n}\n";
    const ALIAS: &str = "export interface Item { id: string }\nexport type Api = { put(x: Item): string };\nexport class P {\n  api?: Api;\n  install() { this.api = { put: x => this.put(x) }; }\n  private put(x: Item) { return 'item ' + x.id; }\n}\n";
    const PACKAGE: &str = "import type { Plugin } from 'some-package';\nexport class P {\n  private active = false;\n  label() { return this.active ? 'on' : 'off'; }\n  use(p: Plugin) { this.active = p !== undefined; }\n}\n";
    const LOOKS: &str = "export class P {\n  private active = false;\n  private w = 0;\n  label() { return this.active ? 'on' : 'off'; }\n  mount(el: HTMLElement) { this.w = el.offsetWidth; this.active = true; }\n}\n";
    const NEVER: &str = "export class P {\n  private active = false;\n  label() { return this.active ? 'on' : 'off'; }\n  async hold() { this.active = true; await new Promise<void>(() => {}); }\n}\n";
    const SIZE: &str = "export class P {\n  private items: string[] = [];\n  add(s: string) { this.items.push(s); this.size++; return s; }\n  size = 0;\n}\n";
    let getter = SIZE.replace("size = 0;", "get size() { return this.items.length; }").replace("this.items.push(s); this.size++;", "if (!this.items.includes(s)) this.items.push(s);");
    let given = ALIAS.replace("Api = { put(x: Item): string }", "Api<T> = { put(x: T): string }").replace("api?: Api;", "api?: Api<Item>;");
    all_tried("fields", &[
        ("overloads", OVER, "x * 2", "x * 3", "P.add different "),
        ("null", NULL, "quiet ? 0", "quiet ? -1", "P.add no_difference_seen"),
        ("alias", ALIAS, "'item ' + x.id", "`item ${x.id.toString()}`", "P.put no_difference_seen"),
        ("given", &given, "'item ' + x.id", "`item ${x.id.toString()}`", "P.put not_compared "),
        ("package", PACKAGE, "'on'", "'ON'", "P.label not_compared it may depend on `use`, which is not tried"),
        ("any", &NULL.replace("{ add(s: string): number } | null", "any"), "this.all.push(s);", "this.all.push(s, s);", "P.add different "),
        ("any-name", &NULL.replace("{ add(s: string): number } | null", "Record0 | null").replace("export class", "type Record0 = { [name: string]: (s: string) => number };\nexport class"), "this.all.push(s);", "this.all.push(s, s);", "P.add different "),
        ("never", NEVER, "'on'", "'ON'", "P.label different o = new P(); o.hold(); o.label() -> "),
        ("looks", LOOKS, "'on'", "'ON'", "P.label not_compared it depends on `mount`"),
    ]);
    let all = tried("fields-getter", SIZE, &getter);
    assert!(!all.iter().any(|a| a.starts_with("P.add no_difference_seen")), "{all:#?}");
}

/// The functions that a function gives are called as well, in both versions with the same.
#[test]
fn functions_that_give_functions_are_compared_by_calling_those() {
    const DEBOUNCE: &str = "export function debounce<T extends (...args: any[]) => void>(fn: T, wait: number): (...args: Parameters<T>) => void {\n  let t: ReturnType<typeof setTimeout> | undefined;\n  return (...args: Parameters<T>) => { clearTimeout(t); t = setTimeout(() => fn(...args), wait); };\n}\n";
    const COUNTER: &str = "export interface Counter { add(n: number): number; reset(): void; inner: { get: () => number } }\nexport function counter(start: number): Counter {\n  let n = start;\n  return { add(k) { n += k; return n; }, reset() { n = start; }, inner: { get: () => n } };\n}\n";
    const MEMO: &str = "export function memo(fn: (x: number) => number) {\n  const known = new Map<number, number>();\n  return (x: number) => { if (!known.has(x)) known.set(x, fn(x)); return known.get(x)!; };\n}\n";
    // The type says nothing about what is in `api`, but the code does.
    const PLUGIN: &str = "export interface Plugin { name: string; api?: Record<string, unknown> }\nexport function plugin(): Plugin {\n  let on = false;\n  const api = { turn(x: boolean) { on = x; }, asks: () => on };\n  return { name: 'p', api };\n}\n";
    const LATER: &str = "export const later = (ms: number) => async (x: string) => { await new Promise<void>(r => setTimeout(r, ms)); return x + '!'; };\n";
    // It comes to something that cannot be run, and is asked to wait after that.
    const FAR: &str = "export function far() {\n  let t: unknown;\n  const all: unknown[] = [];\n  return { keep(x: HTMLElement): number { all.push(typeof WeakRef === 'function' ? new WeakRef(x) : x); return 1; }, wait(): void { t = setTimeout(() => {}, 5); } };\n}\n";
    all_tried("give-functions", &[
        ("debounce", DEBOUNCE, "clearTimeout(t); t =", "if (t) return; t =", "debounce different "),
        ("debounce-same", DEBOUNCE, "() => fn(...args), wait", "() => { fn(...args); }, wait", "debounce no_difference_seen"),
        ("counter", COUNTER, "n = start; }", "n = 0; }", "counter different "),
        ("counter-inner", COUNTER, "get: () => n }", "get: () => n + 1 }", "counter different "),
        ("counter-same", COUNTER, "n += k; return n;", "return n = n + k;", "counter no_difference_seen"),
        ("memo", MEMO, "if (!known.has(x)) known.set(x, fn(x)); return known.get(x)!;", "return fn(x);", "memo different "),
        ("plugin", PLUGIN, "on = x;", "on = !x;", "plugin different "),
        ("plugin-same", PLUGIN, "on = x;", "on = x === true;", "plugin no_difference_seen"),
        ("later", LATER, "'!'", "'?'", "later different "),
        ("values", "export const level = (l: 'a' | 'b') => (m: 'x' | 'y') => l === 'a' ? m : m + l;\n", ": m + l", ": m === 'x' || m === 'y' ? `${m}${l}` : 'never'", "level no_difference_seen"),
        // Nothing is known here.
        ("three", "export const add = (a: number) => (b: number) => (c: number) => a + b + c;\n", "a + b + c", "a + c + b", "add no_difference_seen"),
        ("throws", "export const no = (a: number) => (b: number): number => { throw new Error('no ' + a + b); };\n", "'no '", "'NO '", "no not_compared the function that it gives threw nearly each time"),
        ("quiet", "export const quiet = (a: string[]) => (b: string) => { a.length; };\n", "a.length", "b.length", "quiet not_compared nothing that a caller can see"),
        ("far", FAR, "return 1;", "return 2;", "far not_compared it uses `WeakRef`"),
        ("untyped", "import type { Handler } from 'some-package';\nexport const handler = (a: string): Handler => (b, c) => a + b;\n", "a + b", "b + a", "handler not_compared it returns a function"),
        ("other-type", "export const f = (a: string) => (b: string) => a + b;\n", "(b: string) => a + b", "(b: number) => a + b", "f not_compared it returns a function"),
        ("missing", "export const g = (a: string) => (b: string) => a + b;\n", "=> a + b", "=> { nobody(b); return a + b; }", "g not_compared "),
    ]);
}

#[test]
fn what_a_given_function_was_asked_is_shown() {
    let before = "export function counter(start: number) {\n  let n = start;\n  return { add(k: number) { n += k; return n; }, reset() { n = start; } };\n}\n";
    let dir = repository("give-shown", &[("a.ts", before)]);
    write(&dir, &[("a.ts", &before.replace("n = start; }", "n = 0; }"))]);
    let (exit, text) = run(&dir, &[]);
    assert_eq!(exit, 1);
    assert!(text.contains("; result.reset()"), "{text}");
}

/// What a review of that found: what it gives itself comes first, the arguments and the time
/// count, and nothing is called with what its type forbids.
#[test]
fn what_a_review_of_functions_that_give_functions_found() {
    all_tried("give-review", &[
        ("getfield", "export function getfield(k: number): { readonly add: (n: number) => number; two(): number } { const add = (n: number) => n + k; return { get add() { return add; }, two: () => k }; }\n", "{ get add() { return add; }, two", "{ add, two", "getfield not_compared it returns a function"),
        ("branches", "export function branches(kind: boolean) { if (kind) return { is: (x: number) => x > 3 }; return { is: (x: string) => x === \"\" }; }\n", "x === \"\"", "!x", "branches not_compared it returns a function"),
        ("throttleMaybe", "export function throttleMaybe(f: (n: number) => void, on: boolean): (n: number) => void { if (!on) return f; let seen = false; return n => { if (!seen) { seen = true; f(n); } }; }\n", "if (!on) return f; let seen = false; return n => {", "let seen = false; return n => { if (!on) { f(n); return; }", "throttleMaybe not_compared it returns a function"),
        ("wraps", "export function wraps(log: (s: string) => void, n: number): { log: (s: string) => void; n: number } { return { log, n }; }\n", "{ log, n }", "{ log: s => log(s), n }", "wraps not_compared it returns a function"),
        ("balance", "export function balance() { return (a: number, b: number) => a + b - 1000000; }\n", "a + b - 1000000", "a - 1000000 + b", "balance not_compared it differs by no more"),
        ("lazy", "export function lazy(init: () => number) { const v = init(); return () => v; }\n", "const v = init(); return () => v", "let v: number | undefined; return () => v ??= init()", "lazy different "),
        ("sorter", "export function sorter(desc: boolean) { return (xs: number[]) => [...xs].sort((a, b) => desc ? b - a : a - b); }\n", "[...xs]", "xs", "sorter different "),
        ("slow", "export function slow(k: number) { return async (n: number) => { await new Promise<void>(r => setTimeout(r, 100)); return n + k; }; }\n", "100", "90000", "slow different "),
        ("flight", "export function flight(load: (s: string) => Promise<number>) { const open = new Map<string, Promise<number>>(); return (s: string): Promise<number> => { const had = open.get(s); if (had) return had; const p = load(s).finally(() => { open.delete(s); }); open.set(s, p); return p; }; }\n", "if (had) return had; ", "", "flight different "),
        ("prop", "export function prop() { const d = (n: number) => n; d.limit = 5; return d; }\n", "= 5", "= 7", "prop different "),
        ("deb", "interface Deb { (n: number): void; cancel(): void }\nexport function deb(f: (n: number) => void): Deb { let t: any; const d = ((n: number) => { t = setTimeout(() => f(n), 50); }) as Deb; d.cancel = () => { clearTimeout(t); }; return d; }\n", "clearTimeout(t);", "", "deb different "),
        ("debsame", "interface Deb { (n: number): void; cancel(): void }\nexport function debsame(f: (n: number) => void): Deb { let t: any; const d = ((n: number) => { t = setTimeout(() => f(n), 50); }) as Deb; d.cancel = () => { clearTimeout(t); }; return d; }\n", "clearTimeout(t);", "clearTimeout(t); t = undefined;", "debsame no_difference_seen"),
        ("over", "export function over(): { (n: number): number; (s: string): string } { return ((v: any) => typeof v === 'string' ? v + 'a' : v) as any; }\n", "'a'", "'b'", "over different result("),
        ("overm", "export function overm(): { on(n: number): number; on(s: string): string } { return { on: (v: any) => typeof v === 'string' ? v + 'a' : v } as any; }\n", ": v }", ": v + 1 }", "overm different result.on("),
        ("chain", "export function chain(): { on(): unknown; off(): unknown } { const on = (): unknown => off, off = (): unknown => on; return { on, off }; }\n", "(): unknown => off", "(): unknown => on", "chain different "),
        ("withproc", "export function withproc() { return { version: 1, start(n: number) { process.exit(n); } }; }\n", "version: 1", "version: 2", "withproc different "),
        ("never", "export function never() { return { version: 1, async start(n: number) { await new Promise<void>(() => {}); } }; }\n", "version: 1", "version: 2", "never different "),
        ("bump", "export function bump() { return (o: { a: number }) => { return o.a; }; }\n", "return o.a;", "o.a++; return o.a - 1;", "bump different "),
        ("header", "export function header(tag: string) { return (req: { headers: Record<string, string> }) => { req.headers['x-tag'] = tag; }; }\n", "= tag;", "= tag + '!';", "header different "),
        ("busy", "export function busy() { let on = 0; return async (n: number) => { if (on) return -1; on = 1; await new Promise<void>(r => setTimeout(r, 5)); on = 0; return n; }; }\n", "on = 0; return n", "return n", "busy different "),
        ("clash", "export function clash(result: number) { return { take: (n: number) => n > result }; }\n", "n > result", "n >= result", "clash different "),
        ("same2", "export function same2(k: number) { const f = (n: number) => n + k; return { one: f, two: f }; }\n", "{ one: f, two: f }", "{ one: f, two: (n: number) => k + n }", "same2 no_difference_seen"),
        ("cache2", "export function cache2(load: (k: string) => Promise<number>) { const get = async (k: string) => await load(k); let last = 0; return { async warm(k: string) { last = await get(k); }, async ping(n: number) { return n; }, last: () => last }; }\n", "await get(k)", "await load(k)", "cache2 no_difference_seen"),
        ("cutd", "export function cutd() { return { get: (n: number) => n, async bad(n: number) { process.exit(n); } }; }\n", "=> n,", "=> n + 1,", "cutd different "),
        ("cutsame", "export function cutsame() { return { get: (n: number) => n, async bad(n: number) { process.exit(n); } }; }\n", "=> n,", "=> 0 + n,", "cutsame not_compared it uses `process`"),
        ("names3", "export function names3() { const f = (n: number) => n; return { one: f, get: (): unknown => f }; }\n", "one: f", "one: (n: number) => f(n)", "names3 not_compared it returns a function"),
        ("ties", "export function ties() { let on = false; return { set() { on = true; setTimeout(() => { on = false; }, 1000); }, on: () => on }; }\n", "setTimeout(() => { on = false; }, 1000)", "setTimeout(() => { setTimeout(() => { on = false; }, 500); }, 500)", "ties no_difference_seen"),
        ("alias", "export function alias() { let last: { n: number } | undefined; return { put(o: { n: number }) { last = o; }, bump() { if (last) last.n++; } }; }\n", "last = o;", "last = { ...o };", "alias different "),
        ("cancel", "export function cancel(f: (n: number) => void) { let t: any; const d = (n: number) => { clearTimeout(t); t = setTimeout(() => f(n), 50); }; d.cancel = () => { clearTimeout(t); }; return d; }\n", "{ clearTimeout(t); };", "{ };", "cancel different "),
    ]);
}

/// `localStorage`, `sessionStorage`, `performance` and `crypto` do what they do in a browser,
/// with the same in them for both versions.
#[test]
fn what_a_browser_keeps() {
    all_tried("browser", &[
        ("theme", "export function theme(): string { return localStorage.getItem('theme') ?? 'light'; }\n", "'light'", "'dark'", "theme different "),
        ("themesame", "export function themesame(): string { const t = localStorage.getItem('theme'); return t === null ? 'light' : t; }\n", "const t = localStorage.getItem('theme'); return t === null ? 'light' : t;", "return localStorage.getItem('theme') ?? 'light';", "themesame no_difference_seen"),
        ("key", "export function key(u: string) { return localStorage.getItem('a:' + u); }\n", "'a:'", "'b:'", "key different "),
        ("load", "export function load(): number { try { const v = JSON.parse(localStorage.getItem('n') ?? '0'); return typeof v === 'number' ? v : 0; } catch { return 0; } }\n", ": 0; } catch", ": 1; } catch", "load different "),
        ("visits", "export function visits(): number { const n = Number(localStorage.getItem('v') ?? 0) + 1; localStorage.setItem('v', String(n)); return n; }\n", "String(n)", "String(n + 1)", "visits different "),
        ("State", "export class State { save(s: string) { sessionStorage.setItem('s', s); } read() { return sessionStorage.getItem('s'); } drop() { sessionStorage.removeItem('s'); } }\n", "removeItem('s')", "setItem('s', '')", "State.drop different "),
        ("full", "export function full(s: string) { try { localStorage.setItem('k', s); return true; } catch { return false; } }\n", "return false", "return true", "full different "),
        ("all", "export function all() { return localStorage.length; }\n", "localStorage.length", "localStorage.length + 1", "all different "),
        ("scan", "export function scan(): string[] { const out: string[] = []; for (let i = 0; i < localStorage.length; i++) { const k = localStorage.key(i); if (k?.startsWith('app:')) out.push(k); } return out; }\n", "'app:'", "'app'", "scan different "),
        ("scansame", "export function scansame(): string[] { const out: string[] = []; for (let i = 0; i < localStorage.length; i++) { const k = localStorage.key(i); if (k?.startsWith('app:')) out.push(k); } return out; }\n", "const out: string[] = []; for (let i = 0; i < localStorage.length; i++) { const k = localStorage.key(i); if (k?.startsWith('app:')) out.push(k); } return out;", "return Object.keys(localStorage).filter(k => k.startsWith('app:'));", "scansame no_difference_seen"),
        ("drops", "export function drops() { Object.keys(localStorage).filter(k => k.startsWith('app:')).forEach(k => localStorage.removeItem(k)); }\n", "'app:'", "'ap'", "drops different "),
        ("other", "export function other() { localStorage.getItem('zzz'.repeat(2)); return localStorage.length; }\n", "return localStorage.length", "return 1 + localStorage.length", "other different "),
        ("win", "export function win(s: string) { window.localStorage.setItem('k', s); }\n", "window.localStorage", "localStorage", "win no_difference_seen"),
        ("timed", "export async function timed(f: () => Promise<number>) { const a = performance.now(); await f(); return performance.now() - a; }\n", "performance.now() - a", "Math.round(performance.now() - a) + 1", "timed different "),
        ("timedsame", "export async function timedsame(f: () => Promise<number>) { const a = performance.now(); await f(); return performance.now() - a; }\n", "return performance.now() - a", "const b = performance.now(); return b - a", "timedsame no_difference_seen"),
        ("Every", "export class Every { private last = 0; ready() { const n = performance.now(); if (n - this.last < 100) return false; this.last = n; return true; } }\n", "< 100", "<= 1000", "Every.ready different "),
        ("ids", "export function ids(n: string) { return { id: crypto.randomUUID(), n }; }\n", "id: crypto", "uid: crypto", "ids different "),
        ("idsame", "export function idsame(n: string) { return { id: crypto.randomUUID(), n }; }\n", "return { id: crypto.randomUUID(), n }", "const id = crypto.randomUUID(); return { n, id }", "idsame no_difference_seen"),
        ("bytes", "export function bytes() { return Array.from(crypto.getRandomValues(new Uint8Array(4)), b => b.toString(16)).join(''); }\n", "join('')", "join('-')", "bytes different "),
        ("guard", "export function guard(k: string) { if (typeof localStorage === 'undefined') return null; return localStorage.getItem(k); }\n", "return null; return", "return null; return k === '' ? null :", "guard different "),
        ("order", "export function order(a: string) { localStorage.setItem('a', a); localStorage.setItem('b', a); }\n", "localStorage.setItem('a', a); localStorage.setItem('b', a);", "localStorage.setItem('b', a); localStorage.setItem('a', a);", "order no_difference_seen"),
        ("twice", "export function twice(a: string) { localStorage.setItem('a', a); }\n", "localStorage.setItem('a', a);", "localStorage.setItem('a', ''); if (localStorage.getItem('a') !== a) localStorage.setItem('a', a);", "twice no_difference_seen"),
        ("skip", "export function skip(a: string) { localStorage.setItem('a', a); }\n", "localStorage.setItem", "if (localStorage.getItem('a') !== a) localStorage.setItem", "skip no_difference_seen"),
        ("clears", "export function clears(a: string) { localStorage.clear(); localStorage.setItem('a', a); return localStorage.getItem('b'); }\n", "localStorage.clear(); ", "localStorage.removeItem('b'); ", "clears different "),
        ("handler", "export function handler(k: string) { return { put(v: string) { localStorage.setItem(k, v); }, get: () => localStorage.getItem(k) }; }\n", "setItem(k, v)", "setItem(k, v.trim())", "handler different "),
        ("mark", "export function mark(n: string) { performance.mark(n); }\n", "mark(n)", "mark(n + '!')", "mark different "),
        ("frame", "export function frame(f: (n: number) => void) { let id = 0; return { ask(n: number) { if (id) return; id = requestAnimationFrame(() => { id = 0; f(n); }); }, stop() { cancelAnimationFrame(id); id = 0; } }; }\n", "cancelAnimationFrame(id); ", "", "frame different "),
        ("framesame", "export function framesame(f: (n: number) => void) { let id = 0; return { ask(n: number) { if (id) return; id = requestAnimationFrame(() => { id = 0; f(n); }); }, stop() { cancelAnimationFrame(id); id = 0; } }; }\n", "if (id) return; id =", "if (id !== 0) return; id =", "framesame no_difference_seen"),
        ("moves", "export function moves(f: (n: number) => void) { let i = 0; const go = () => { f(i); if (++i < 3) requestAnimationFrame(go); }; requestAnimationFrame(go); }\n", "< 3", "< 4", "moves different "),
        ("prop", "export function prop(): string { return localStorage.theme ?? 'x'; }\n", "?? 'x'", "?? 'y'", "prop different "),
        ("entries", "export function entries() { return Object.entries(localStorage).length; }\n", "Object.entries(localStorage).length", "localStorage.length", "entries no_difference_seen"),
        ("listed", "export function listed(k: string) { return Object.keys(localStorage).includes(k) ? localStorage.getItem(k) : null; }\n", "Object.keys(localStorage).includes(k) ? localStorage.getItem(k) : null", "localStorage.getItem(k)", "listed no_difference_seen"),
        ("mixed", "export function mixed() { const jitter = Math.random(); return { id: crypto.randomUUID(), jitter }; }\n", "const jitter = Math.random(); return { id: crypto.randomUUID(), jitter }", "const id = crypto.randomUUID(); return { id, jitter: Math.random() }", "mixed no_difference_seen"),
        ("clearall", "export function clearall() { localStorage.clear(); }\n", "localStorage.clear()", "Object.keys(localStorage).forEach(k => localStorage.removeItem(k))", "clearall no_difference_seen"),
        ("clear2", "export function clear2() { localStorage.removeItem('a'); localStorage.clear(); }\n", "localStorage.removeItem('a'); localStorage.clear();", "localStorage.clear(); localStorage.clear();", "clear2 no_difference_seen"),
        ("Pub", "export class Pub { private all: ((s: string) => void)[] = []; on(f: (s: string) => void) { this.all.push(f); } set(v: string) { localStorage.setItem('v', v); this.all.forEach(f => f(v)); } }\n", "localStorage.setItem('v', v); this.all.forEach(f => f(v));", "this.all.forEach(f => f(v)); localStorage.setItem('v', v);", "Pub.set different "),
        ("late", "export function late(a: string) { localStorage.setItem('a', a); }\n", "localStorage.setItem('a', a);", "setTimeout(() => localStorage.setItem('a', a), 10);", "late different "),
        ("saver", "export function saver() { return (v: string) => { localStorage.setItem('v', v); }; }\n", "localStorage.setItem('v', v);", "const s = v; localStorage.setItem('v', s);", "saver no_difference_seen"),
        ("atload", "const start = localStorage.getItem('theme') ?? 'light';\nexport function atload(d: string) { return start + d; }\n", "start + d", "`${start}${d}`", "atload no_difference_seen"),
        ("twofail", "export function twofail(t: string, u: string) { try { localStorage.setItem('t', t); localStorage.setItem('u', u); } catch { localStorage.removeItem('t'); localStorage.removeItem('u'); } }\n", "localStorage.setItem('t', t); localStorage.setItem('u', u);", "localStorage.setItem('u', u); localStorage.setItem('t', t);", "twofail no_difference_seen"),
        ("inner", "export function inner(a: string) { localStorage.setItem('a', a); return localStorage.getItem('b'); }\n", "return localStorage", "(window as any).empty(); return localStorage", "inner different "),
        ("el", "export function el(e: HTMLElement, v: string) { localStorage.setItem('v', v); return e; }\n", "'v', v", "'v', v + '!'", "el different "),
        ("KvList", "export class KvList { keys() { return Object.keys(localStorage); } get(id: string) { return localStorage.getItem('user/' + id + '/name') ?? 'none'; } }\n", "?? 'none'", "?? 'NONE'", "KvList.get different "),
        ("found", "export function found(): string { return localStorage.getItem('a1') ?? 'none'; }\n", "?? 'none'", "?? localStorage.getItem('b1') ?? 'none'", "found different "),
        ("own", "export function own(): string[] { const o: string[] = []; for (const k in localStorage) if (localStorage.hasOwnProperty(k)) o.push(k); return o; }\n", "const o: string[] = []; for (const k in localStorage) if (localStorage.hasOwnProperty(k)) o.push(k); return o;", "return Object.keys(localStorage);", "own no_difference_seen"),
        ("forin", "export function forin() { let n = 0; for (const k in localStorage) n++; return n; }\n", "let n = 0; for (const k in localStorage) n++; return n;", "return Object.keys(localStorage).length;", "forin different "),
        ("there", "export function there(v: string) { try { localStorage.setItem('v', v); return true; } catch { return false; } }\n", "localStorage.setItem", "if (localStorage.getItem('v') !== v) localStorage.setItem", "there no_difference_seen"),
        ("hashed", "export function hashed(n: number): string | null { if (localStorage.length === 0) return null; const s = localStorage.getItem('k' + (n * 7 + 3) + 'q'); return s; }\n", "return s;", "return s && s + '!';", "hashed not_compared "),
    ]);
}

/// Components and hooks are drawn, used as somebody in front of the page would, given
/// something else, and taken away.
#[test]
fn components_with_hooks_are_used() {
    all_tried("hooks", &[
        ("Toggle", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Toggle({ title }: { title: string }) { const [open, setOpen] = useState(false); return <div><button onClick={() => setOpen(!open)}>{title}</button>{open && <p>text</p>}</div>; }\n", "setOpen(!open)", "setOpen(true)", "Toggle different "),
        ("ToggleSame", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function ToggleSame({ title }: { title: string }) { const [open, setOpen] = useState(false); return <div><button onClick={() => setOpen(!open)}>{title}</button>{open && <p>text</p>}</div>; }\n", "setOpen(!open)", "setOpen(o => !o)", "ToggleSame no_difference_seen"),
        ("Counter", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Counter({ step = 1 }: { step?: number }) { const [n, setN] = useState(0); return <button onClick={() => { setN(n + step); setN(n + step); }}>{n}</button>; }\n", "setN(n + step); setN(n + step);", "setN(x => x + step); setN(x => x + step);", "Counter different "),
        ("Search", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Search({ items }: { items: string[] }) { const [q, setQ] = useState(''); const found = useMemo(() => items.filter(i => i.includes(q)), [items, q]); return <div><input value={q} onChange={e => setQ(e.target.value)} /><ul>{found.map(i => <li key={i}>{i}</li>)}</ul></div>; }\n", "[items, q]", "[q]", "Search different "),
        ("SearchSame", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function SearchSame({ items }: { items: string[] }) { const [q, setQ] = useState(''); const found = useMemo(() => items.filter(i => i.includes(q)), [items, q]); return <div><input value={q} onChange={e => setQ(e.target.value)} /><ul>{found.map(i => <li key={i}>{i}</li>)}</ul></div>; }\n", "useMemo(() => items.filter(i => i.includes(q)), [items, q])", "items.filter(i => i.includes(q))", "SearchSame no_difference_seen"),
        ("Clock", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Clock() { const [n, setN] = useState(0); useEffect(() => { const t = setInterval(() => setN(x => x + 1), 1000); return () => clearInterval(t); }, []); return <span>{n}</span>; }\n", "x + 1", "x + 2", "Clock different "),
        ("Leak", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Leak({ on, off }: { on: (f: () => void) => void; off: () => void }) { useEffect(() => { on(() => {}); return () => off(); }, [on, off]); return <i>x</i>; }\n", "return () => off();", "", "Leak different "),
        ("Order", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Order({ a }: { a: string }) { const [x, setX] = useState(a); const [y, setY] = useState(0); return <div><input value={x} onChange={e => setX(e.target.value)} /><button onClick={() => setY(y + 1)}>{y}</button></div>; }\n", "const [x, setX] = useState(a); const [y, setY] = useState(0);", "const [y, setY] = useState(0); const [x, setX] = useState(a);", "Order no_difference_seen"),
        ("Save", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Save({ save }: { save: (s: string) => void }) { const [t, setT] = useState(''); return <form onSubmit={e => { e.preventDefault(); save(t); setT(''); }}><input value={t} onChange={e => setT(e.target.value)} /></form>; }\n", "save(t); setT('');", "save(t);", "Save different "),
        ("Trim", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Trim({ save }: { save: (s: string) => void }) { const [t, setT] = useState(''); return <form onSubmit={e => { e.preventDefault(); save(t); }}><input value={t} onChange={e => setT(e.target.value)} /></form>; }\n", "save(t)", "save(t.trim())", "Trim different "),
        ("Load", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Load({ get, id }: { get: (id: string) => Promise<string>; id: string }) { const [v, setV] = useState<string | null>(null); useEffect(() => { let on = true; setV(null); get(id).then(x => { if (on) setV(x); }); return () => { on = false; }; }, [get, id]); return <b>{v ?? '...'}</b>; }\n", "setV(null); ", "", "Load different "),
        ("LoadSame", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function LoadSame({ get, id }: { get: (id: string) => Promise<string>; id: string }) { const [v, setV] = useState<string | null>(null); useEffect(() => { let on = true; setV(null); get(id).then(x => { if (on) setV(x); }); return () => { on = false; }; }, [get, id]); return <b>{v ?? '...'}</b>; }\n", "get(id).then(x => { if (on) setV(x); });", "(async () => { const x = await get(id); if (on) setV(x); })();", "LoadSame no_difference_seen"),
        ("Focus", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Focus() { const box = useRef<HTMLInputElement>(null); return <div><input ref={box} /><button onClick={() => box.current?.focus()}>go</button></div>; }\n", "focus()", "select()", "Focus different "),
        ("useToggle", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function useToggle(start = false) { const [on, setOn] = useState(start); const toggle = useCallback(() => setOn(o => !o), []); return { on, toggle }; }\n", "o => !o", "() => true", "useToggle different "),
        ("useToggle2", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function useToggle2(start = false) { const [on, setOn] = useState(start); const toggle = useCallback(() => setOn(o => !o), []); return { on, toggle }; }\n", "setOn(o => !o), []", "setOn(!on), [on]", "useToggle2 different "),
        ("useStale", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function useStale(start = false) { const [on, setOn] = useState(start); const toggle = useCallback(() => setOn(o => !o), []); return { on, toggle }; }\n", "setOn(o => !o), []", "setOn(!on), []", "useStale different "),
        ("useDebounced", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function useDebounced(v: string, ms: number): string { const [x, setX] = useState(v); useEffect(() => { const t = setTimeout(() => setX(v), ms); return () => clearTimeout(t); }, [v, ms]); return x; }\n", "return () => clearTimeout(t); ", "", "useDebounced different "),
        ("useDebounced2", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function useDebounced2(v: string, ms: number): string { const [x, setX] = useState(v); useEffect(() => { const t = setTimeout(() => setX(v), ms); return () => clearTimeout(t); }, [v, ms]); return x; }\n", "const t = setTimeout(() => setX(v), ms); return () => clearTimeout(t);", "const t = setTimeout(setX, ms, v); return () => { clearTimeout(t); };", "useDebounced2 no_difference_seen"),
        ("Todo", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\ntype A = { type: 'add'; text: string } | { type: 'drop'; at: number };\nexport function Todo() { const [all, send] = useReducer(step, []); const [t, setT] = useState(''); return <div><input value={t} onChange={e => setT(e.target.value)} /><button onClick={() => { if (t) { send({ type: 'add', text: t }); setT(''); } }}>add</button><ul>{all.map((x, i) => <li key={i} onClick={() => send({ type: 'drop', at: i })}>{x}</li>)}</ul></div>; }\nfunction step(s: string[], a: A): string[] { return a.type === 'add' ? [...s, a.text] : s.filter((_, i) => i !== a.at); }\n", "i !== a.at", "i > a.at", "step different "),
        ("Plain", "export function Plain({ go }: { go: (n: number) => void }) { return <button onClick={() => go(1)}>x</button>; }\n", "go(1)", "go(2)", "Plain different "),
        ("PlainSame", "export function PlainSame({ go }: { go: (n: number) => void }) { return <button onClick={() => go(1)}>x</button>; }\n", "() => go(1)", "() => { go(1); }", "PlainSame no_difference_seen"),
        ("Kid", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\ndeclare function Row(p: { f: () => void }): any;\nexport function Kid() { const [n, setN] = useState(0); return <Row f={() => setN(n + 1)} />; }\n", "n + 1", "n + 2", "Kid no_difference_seen"),
        ("Endless", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer } from 'react';\nexport function Endless({ a }: { a: number }) { const [n, setN] = useState(0); if (n < a) setN(n + 1); return <b>{n}</b>; }\n", "n < a", "n <= a", "Endless different "),
        ("Themed", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\ntype T = { dark: boolean; flip: () => void };\nconst Theme = createContext<T | null>(null);\nexport function Themed({ a }: { a: string }) { const t = useContext(Theme); return <p className={t?.dark ? 'd' : 'l'}>{a}</p>; }\n", "'d'", "'dark'", "Themed different "),
        ("ThemedSame", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\ntype T = { dark: boolean; flip: () => void };\nconst Theme = createContext<T | null>(null);\nexport function ThemedSame({ a }: { a: string }) { const t = useContext(Theme); return <p className={t?.dark ? 'd' : 'l'}>{a}</p>; }\n", "t?.dark ? 'd' : 'l'", "!t?.dark ? 'l' : 'd'", "ThemedSame no_difference_seen"),
        ("useTheme", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\ntype T = { dark: boolean; flip: () => void };\nconst Theme = createContext<T | null>(null);\nexport function useTheme(): T { const t = useContext(Theme); if (!t) throw new Error('no theme'); return t; }\n", "!t", "t === null", "useTheme no_difference_seen"),
        ("useTheme2", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\ntype T = { dark: boolean; flip: () => void };\nconst Theme = createContext<T | null>(null);\nexport function useTheme2(): T { const t = useContext(Theme); if (!t) throw new Error('no theme'); return t; }\n", "return t", "return { ...t, dark: !t.dark }", "useTheme2 different "),
        ("Flip", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\ntype T = { dark: boolean; flip: () => void };\nconst Theme = createContext<T | null>(null);\nexport function Flip() { const t = useContext(Theme)!; return <button onClick={() => t.flip()}>x</button>; }\n", "t.flip()", "t.dark && t.flip()", "Flip different "),
        ("Provide", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\ntype T = { dark: boolean; flip: () => void };\nconst Theme = createContext<T | null>(null);\nexport function Provide({ children }: { children: any }) { const [dark, set] = useState(false); return <Theme.Provider value={{ dark, flip: () => set(!dark) }}>{children}</Theme.Provider>; }\n", "useState(false)", "useState(true)", "Provide different "),
        ("Provide2", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\ntype T = { dark: boolean; flip: () => void };\nconst Theme = createContext<T | null>(null);\nexport function Provide2({ children }: { children: any }) { const [dark, set] = useState(false); const v = { dark, flip: () => set(!dark) }; return <Theme.Provider value={v}>{children}</Theme.Provider>; }\n", "set(!dark)", "set(true)", "Provide2 different "),
    ]);
}

#[test]
fn events_effects_and_refs_do_what_react_does() {
    all_tried("react", &[
        ("Off", "import { useState, useEffect, useMemo, useCallback } from 'react';\nimport { Row } from 'ui';\nexport function Off({ save }: { save: (n: number) => void }) { const [n, setN] = useState(0); return <div><button onClick={() => setN(n + 1)}>{n}</button><button disabled onClick={() => save(1)}>x</button></div>; }\n", "save(1)", "save(2)", "Off not_compared `onClick of <button>` threw nearly each time, or was hardly ever there"),
        ("Asks", "import { useState, useEffect, useMemo, useCallback } from 'react';\nimport { Row } from 'ui';\nexport function Asks({ go }: { go: (n: number) => void }) { const [n, setN] = useState(0); return <Row onAsk={() => { setN(n + 1); go(n); return n > 1; }} />; }\n", "return n > 1;", "return n > 2;", "Asks not_compared a function that it gives to a component"),
        ("AsksNot", "import { useState, useEffect, useMemo, useCallback } from 'react';\nimport { Row } from 'ui';\nexport function AsksNot({ go }: { go: (n: number) => void }) { const [n, setN] = useState(0); return <Row n={n} onAdd={() => { setN(n + 1); }} onGo={() => n > 1 && go(n)} />; }\n", "n > 1 && go(n)", "{ if (n > 1) go(n); }", "AsksNot no_difference_seen"),
        ("Slow", "import { useState, useEffect, useMemo, useCallback } from 'react';\nimport { Row } from 'ui';\nexport function Slow({ v }: { v: number }) { const [n, setN] = useState(v); useEffect(() => { if (n > 100) setN(n - 1); }, [n]); return <p>{n}</p>; }\n", "setN(n - 1)", "setN(100)", "Slow not_compared it draws again and again"),
        ("useSelf", "import { useState, useEffect, useMemo, useCallback } from 'react';\nimport { Row } from 'ui';\nexport function useSelf(a: number) { const f: any = useCallback(f, []); const g: any = useMemo(() => h, []); const h: any = useMemo(() => [g, g], []); return { f, g, h, a }; }\n", "a }", "a: a + 1 }", "useSelf "),
        ("Handle", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\nexport const Handle = forwardRef<{ clear: () => void }, { a: string }>(({ a }, ref) => { const [t, set] = useState(a); useImperativeHandle(ref, () => ({ clear: () => set('') }), []); return <i>{t}</i>; });\n", "set('')", "set('x')", "Handle different "),
        ("Tick", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\nexport function Tick({ n }: { n: number }) { const box = useRef(0); useEffect(() => { box.current = n; }); return <i>{box.current}</i>; }\n", "useRef(0)", "useRef(1)", "Tick different "),
        ("Star", "import * as React from 'react';\nexport function Star() { const [n, set] = React.useState(0); return <button onClick={() => set(n + 1)}>{n}</button>; }\n", "n + 1", "n + 2", "Star different "),
        ("StarSame", "import React from 'react';\nexport function StarSame() { const [n, set] = React.useState(0); return <button onClick={() => set(n + 1)}>{n}</button>; }\n", "n + 1", "1 + n", "StarSame no_difference_seen"),
        ("Loop", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\nexport function Loop({ a }: { a: number }) { const [n, set] = useState(0); useEffect(() => { set(x => x + 1); }, [a]); return <i>{n}</i>; }\n", "[a]", "[]", "Loop different "),
        ("Dead", "import { useState, useEffect, useRef, useMemo, useCallback, useReducer, createContext, useContext, useImperativeHandle, forwardRef } from 'react';\nexport function Dead({ a }: { a: number }) { const [n, set] = useState(0); return <i title={String(a)}>{n > 3 ? 'many' : 'few'}</i>; }\n", "'many'", "'lots'", "Dead no_difference_seen"),
        ("MountSet", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function MountSet({ v, log }: { v: number; log: (s: string) => void }) { const [p, setP] = useState<number | null>(null); if (p !== v) setP(v); useEffect(() => { log('m'); }, []); return <p>{v}</p>; }\n", "const [p, setP] = useState<number | null>(null); if (p !== v) setP(v); ", "", "MountSet no_difference_seen"),
        ("RefIn", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function RefIn() { const r = useRef<HTMLInputElement>(null); return <Card><input ref={r} /><button onClick={() => r.current?.focus()}>go</button></Card>; }\n", "r.current?.focus()", "{}", "RefIn different "),
        ("RefOn", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function RefOn() { const r = useRef<HTMLInputElement>(null); useEffect(() => { r.current?.focus(); }, []); return <Input ref={r} />; }\n", "r.current?.focus(); ", "", "RefOn different "),
        ("RefCall", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function RefCall() { const r = useRef<HTMLInputElement | null>(null); return <div><input ref={r} /><button onClick={() => r.current?.focus()}>go</button></div>; }\n", "ref={r}", "ref={el => { r.current = el; }}", "RefCall no_difference_seen"),
        ("useAuto", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function useAuto() { const r = useRef<HTMLInputElement>(null); useEffect(() => { r.current?.focus(); }, []); return r; }\n", "focus()", "blur()", "useAuto different "),
        ("Radio", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Radio() { const [c, setC] = useState('a'); return <div>{['a', 'b'].map(o => <input key={o} type=\"radio\" value={o} checked={c === o} onChange={e => setC(e.target.value)} />)}</div>; }\n", "e => setC(e.target.value)", "() => setC(o)", "Radio no_difference_seen"),
        ("Busy", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Busy({ save }: { save: (s: string) => Promise<void> }) { const [b, setB] = useState(false); const go = async () => { setB(true); await save('x'); setB(false); }; return <button disabled={b} onClick={go}>go</button>; }\n", "onClick={go}", "onClick={() => { void go(); }}", "Busy no_difference_seen"),
        ("Latest", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Latest({ id, leave }: { id: number; leave: (n: number) => void }) { const cb = useRef(leave); useLayoutEffect(() => { cb.current = leave; }); useEffect(() => () => cb.current(id), [id]); return <p>{id}</p>; }\n", "useLayoutEffect(() => { cb.current = leave; });", "cb.current = leave;", "Latest no_difference_seen"),
        ("Ids", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Ids() { const a = useId(); const b = useId(); return <div><label htmlFor={a} /><input id={a} aria-describedby={b} /><p id={b} /></div>; }\n", "const a = useId(); const b = useId();", "const b = useId(); const a = useId();", "Ids no_difference_seen"),
        ("IdsLost", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function IdsLost() { const a = useId(); const b = useId(); return <div><label htmlFor={a} /><input id={a} aria-describedby={b} /><p id={b} /></div>; }\n", "aria-describedby={b}", "aria-describedby={a}", "IdsLost different "),
        ("Bubbles", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Bubbles() { const [on, setOn] = useState(false); const [k, setK] = useState(0); return <div onClick={() => setOn(true)}><button onClick={() => { setOn(true); setK(k + 1); }}>{k}</button>{String(on)}</div>; }\n", "setOn(true); setK", "setK", "Bubbles no_difference_seen"),
        ("Stops", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Stops({ close }: { close: () => void }) { return <div onClick={() => close()}><p onClick={e => e.stopPropagation()}>x</p></div>; }\n", "e.stopPropagation()", "{}", "Stops different "),
        ("Self", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Self({ close }: { close: () => void }) { return <div onClick={e => { if (e.target === e.currentTarget) close(); }}><p>x</p></div>; }\n", "if (e.target === e.currentTarget) close();", "close();", "Self different "),
        ("Footer", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Footer({ save }: { save: (n: number) => void }) { const [n, setN] = useState(1); return <Modal footer={<button onClick={() => save(n)}>ok</button>} onNext={() => setN(n + 1)} />; }\n", "save(n)", "save(n + 1)", "Footer different "),
        ("Pick", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Pick() { const [s, set] = useState(0); return <Row active={s} onPick={(id: number) => set(id)} />; }\n", "set(id)", "set(id + 1)", "Pick not_compared it returns a function"),
        ("Hooks", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Hooks({ user }: { user?: string }) { const [n, setN] = useState(0); const up = useMemo(() => user?.toUpperCase(), [user]); if (!user) return <p>none</p>; return <b onClick={() => setN(n + 1)}>{up}{n}</b>; }\n", "const up = useMemo(() => user?.toUpperCase(), [user]); if (!user) return <p>none</p>;", "if (!user) return <p>none</p>; const up = useMemo(() => user.toUpperCase(), [user]);", "Hooks different "),
        ("Lang", "import { useContext, createContext } from 'react';\nconst Lang = createContext({ lang: 'en', dark: false });\nexport function Hi() { const { lang } = useContext(Lang); return <p>{lang === 'de' ? 'Hallo' : 'Hello'}</p>; }\n", "'Hallo'", "'Halo'", "Hi different "),
        ("LangOf", "import { useContext, createContext } from 'react';\nconst Lang = createContext(null);\nexport function Hi() { const l: any = useContext(Lang); return <p>{l ? 'Hallo' : 'Hello'}</p>; }\n", "l ? 'Hallo' : 'Hello'", "!l ? 'Hello' : 'Halo'", "Hi not_compared nothing says what `Lang` may have in it"),
        ("Closes", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Closes() { const [open, setOpen] = useState(true); return <div>{open && <p onClick={() => setOpen(false)}>x</p>}</div>; }\n", "setOpen(false)", "setOpen(true)", "Closes different "),
        ("useCount", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function useCount(start: number) { const [n, setN] = useState(start); return [n, setN, () => setN(n + 1)] as const; }\n", "n + 1", "n + 2", "useCount different "),
        ("Mod", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Mod({ find }: { find: () => void }) { return <input onKeyDown={e => { if ((e.metaKey || e.ctrlKey) && e.key === 'k') find(); }} />; }\n", "(e.metaKey || e.ctrlKey)", "e.ctrlKey", "Mod different "),
        ("Enter", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Enter({ add }: { add: (s: string) => void }) { return <input onKeyDown={e => { const v = e.currentTarget.value.trim(); if (e.key === 'Enter' && v) add(v); }} />; }\n", "add(v)", "add('')", "Enter different "),
        ("Steps", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Steps({ undo }: { undo: () => void }) { const [n, setN] = useState(0); return <div><i onClick={() => setN(n + 1)}>{n}</i>{n >= 9 ? 'many' : ''}</div>; }\n", "'many'", "'lots'", "Steps different "),
        ("Updater", "import { useState, useEffect, useLayoutEffect, useRef, useMemo, useCallback, useId, createContext, useContext } from 'react';\nimport { Card, Input, Row, Modal } from 'ui';\nexport function Updater({ u }: { u: { a?: { b: number } } }) { const [n, setN] = useState(0); return <button onClick={() => { try { setN(x => x + u.a!.b); } catch { setN(-1); } }}>{n}</button>; }\n", "try { setN(x => x + u.a!.b); } catch { setN(-1); }", "setN(x => x + u.a!.b);", "Updater no_difference_seen"),
    ]);
}

/// Pages have an address, and go to others.
#[test]
fn routers_say_where_a_page_is() {
    all_tried("router", &[
        ("GObjParams", "import { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams } from 'react-router-dom';\nexport function GObjParams() { const navigate = useNavigate(); const at = useLocation(); const [params, setParams] = useSearchParams(); return <button onClick={() => { const p = new URLSearchParams(params); p.delete('page'); navigate({ pathname: '/list', search: p.toString() }); }}>{at.pathname}</button>; }\n", "navigate({ pathname: '/list', search: p.toString() })", "navigate(`/list?${p}`)", "GObjParams no_difference_seen"),
        ("GDotReal", "import { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams } from 'react-router-dom';\nexport function GDotReal() { const navigate = useNavigate(); const at = useLocation(); const [params, setParams] = useSearchParams(); return <button onClick={() => { navigate('./edit'); }}>{at.pathname}</button>; }\n", "'./edit'", "'edit'", "GDotReal no_difference_seen"),
        ("NCond", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nexport function NCond() { const router = useRouter(); const path = usePathname(); const sp = useSearchParams(); return <button onClick={() => { router.push(`${path}?${sp}`); }}>{path}</button>; }\n", "router.push(`${path}?${sp}`)", "const q = sp.toString(); router.push(q ? `${path}?${q}` : path)", "NCond no_difference_seen"),
        ("NToggle", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nexport function NToggle() { const router = useRouter(); const path = usePathname(); const sp = useSearchParams(); return <button onClick={() => { const p = new URLSearchParams(sp); if (p.has('open')) p.delete('open'); else p.set('open', '1'); router.replace('?' + p); }}>{path}</button>; }\n", "if (p.has('open'))", "if (p.get('open'))", "NToggle different "),
        ("PUnionStr2", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nexport function PUnionStr2() { const params = useParams<{ id: string | string[] }>(); const id = Array.isArray(params.id) ? params.id[0] : params.id; return <p>{id}</p>; }\n", ": params.id;", ": undefined;", "PUnionStr2 different "),
        ("PStrOther", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nexport function PStrOther({ tags }: { tags: string | number[] }) { const { id } = useParams<{ id: string }>(); return <p>{id}{Array.isArray(tags) ? tags.length : 1}</p>; }\n", "{id}", "{`${id ?? ''}`}", "PStrOther no_difference_seen"),
        ("AMatch", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nexport function AMatch() { const path = usePathname(); const m = path.match(/^\\/team\\/([^/]+)\\/members\\/(\\d+)$/); return <p>{m ? m[1] : 'none'}</p>; }\n", "m[1]", "m[2]", "AMatch different "),
        ("xUnary", "export function xUnary(s: string): string { const n = +s; return n >= 1000 ? 'big' : 'small'; }\n", "'big'", "'bigger'", "xUnary different "),
        ("xDur", "export function xDur(s: string): number { const m = /^(\\d+)(ms|s|m)$/.exec(s); if (!m) return 0; const n = Number(m[1]); return m[2] === 'ms' ? n : m[2] === 's' ? n * 1000 : n * 60000; }\n", "n * 60000", "n * 6000", "xDur different "),
        ("PAliasFirst", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\ntype Params = { slug?: string[] };\nexport function PAliasFirst() { const { slug } = useParams<Params>(); return <p>{slug?.[0] ?? 'home'}</p>; }\n", "slug?.[0]", "slug?.[0]?.[0]", "PAliasFirst different "),
        ("PIfaceFirst", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\ninterface Params { slug?: string[] }\nexport function PIfaceFirst() { const { slug } = useParams() as unknown as Params; return <p>{slug?.[0] ?? 'home'}</p>; }\n", "slug?.[0]", "slug?.[0]?.[0]", "PIfaceFirst different "),
        ("PLen", "import { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function PLen() { const { id } = useParams(); return <p>{id && id.length > 12 ? 'long' : 'short'}</p>; }\n", "> 12", "> 14", "PLen different "),
        ("NSlug3", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NSlug3() { const p = useParams<{ slug?: string[] }>(); return <ul>{(p.slug ?? []).map(s => <li key={s}>{s}</li>)}</ul>; }\n", "{s}</li>", "{s.toUpperCase()}</li>", "NSlug3 different "),
        ("NScroll", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NScroll() { const r = useRouter(); return <button onClick={() => r.push('/a', { scroll: false })}>x</button>; }\n", ", { scroll: false }", "", "NScroll different "),
        ("NScrollS", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NScrollS() { const r = useRouter(); return <button onClick={() => r.push('/a', { scroll: true })}>x</button>; }\n", ", { scroll: true }", "", "NScrollS no_difference_seen"),
        ("LocRegex2", "import { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function LocRegex2() { const { pathname } = useLocation(); return <p>{/^\\/posts\\/\\d+$/.test(pathname) ? 'post' : 'list'}</p>; }\n", "'post'", "'article'", "LocRegex2 different "),
        ("NDecode", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NDecode() { const { tag } = useParams<{ tag: string }>(); return <h1>{decodeURIComponent(tag ?? '')}</h1>; }\n", "decodeURIComponent(tag ?? '')", "tag ?? ''", "NDecode different "),
        ("QClearS", "import { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function QClearS() { const go = useNavigate(); return <button onClick={() => go('?')}>x</button>; }\n", "go('?')", "go({ search: '' })", "QClearS no_difference_seen"),
        ("NHereS", "'use client';\nimport { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NHereS() { const r = useRouter(); const at = usePathname(); return <button onClick={() => r.push('?a=1')}>{at}</button>; }\n", "r.push('?a=1')", "r.push(at + '?a=1')", "NHereS no_difference_seen"),
        ("PNum2", "import { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function PNum2() { const { id } = useParams(); return <p>{Number(id) > 100 ? 'new' : 'old'}</p>; }\n", "'new'", "'newer'", "PNum2 different "),
        ("Nav", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function Nav() { const { pathname } = useLocation(); return <nav><Link to='/docs' className={pathname === '/docs' ? 'on' : ''}>Docs</Link></nav>; }\n", "pathname === '/docs'", "pathname.startsWith('/docs')", "Nav different "),
        ("NavSame", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function NavSame() { const { pathname } = useLocation(); return <nav><Link to='/docs' className={pathname === '/docs' ? 'on' : ''}>Docs</Link></nav>; }\n", "const { pathname } = useLocation();", "const pathname = useLocation().pathname;", "NavSame no_difference_seen"),
        ("Menu", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function Menu() { const at = useLocation(); const [open, set] = useState(false); useEffect(() => { set(false); }, [at.pathname]); return <div><button onClick={() => set(!open)}>m</button>{open && <p>x</p>}</div>; }\n", "[at.pathname]", "[]", "Menu different "),
        ("MenuSame", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function MenuSame() { const at = useLocation(); const [open, set] = useState(false); useEffect(() => { set(false); }, [at.pathname]); return <div><button onClick={() => set(!open)}>m</button>{open && <p>x</p>}</div>; }\n", "const at = useLocation(); const [open, set] = useState(false);", "const [open, set] = useState(false); const at = useLocation();", "MenuSame no_difference_seen"),
        ("MenuKey", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function MenuKey() { const at = useLocation(); const [open, set] = useState(false); useEffect(() => { set(false); }, [at.pathname]); return <div><button onClick={() => set(!open)}>m</button>{open && <p>x</p>}</div>; }\n", "[at.pathname]", "[at.pathname, at.search]", "MenuKey different "),
        ("Go", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function Go({ id }: { id: string }) { const go = useNavigate(); return <button onClick={() => go('/item/' + id)}>x</button>; }\n", "'/item/' + id", "`/items/${id}`", "Go different "),
        ("GoSame", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function GoSame({ id }: { id: string }) { const go = useNavigate(); return <button onClick={() => go('/item/' + id)}>x</button>; }\n", "go('/item/' + id)", "go({ pathname: `/item/${id}` }, { replace: false })", "GoSame no_difference_seen"),
        ("GoReplace", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function GoReplace() { const go = useNavigate(); return <button onClick={() => go('/')}>x</button>; }\n", "go('/')", "go('/', { replace: true })", "GoReplace different "),
        ("GoBack", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function GoBack() { const go = useNavigate(); return <button onClick={() => go(-1)}>x</button>; }\n", "go(-1)", "go('..')", "GoBack different "),
        ("Guard", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function Guard({ user, children }: { user: string | null; children: any }) { const go = useNavigate(); const at = useLocation(); useEffect(() => { if (!user) go('/login', { state: { from: at.pathname } }); }, [user]); return <>{user ? children : null}</>; }\n", "{ from: at.pathname }", "{ from: at }", "Guard different "),
        ("Query", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function Query() { const [q, setQ] = useSearchParams(); const tab = q.get('tab') ?? 'all'; return <div><p>{tab}</p><button onClick={() => setQ({ tab: 'new' })}>n</button></div>; }\n", "setQ({ tab: 'new' })", "setQ(p => { p.set('tab', 'new'); return p; })", "Query different "),
        ("QuerySame", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function QuerySame() { const [q, setQ] = useSearchParams(); const tab = q.get('tab') ?? 'all'; return <div><p>{tab}</p><button onClick={() => setQ({ tab: 'new' })}>n</button></div>; }\n", "setQ({ tab: 'new' })", "setQ(new URLSearchParams([['tab', 'new']]))", "QuerySame no_difference_seen"),
        ("QueryOr", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function QueryOr() { const [q] = useSearchParams(); return <p>{q.get('tab') ?? 'all'}</p>; }\n", "??", "||", "QueryOr different "),
        ("QueryType", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function QueryType() { const [q, setQ] = useSearchParams(); return <input value={q.get('q') ?? ''} onChange={e => setQ({ q: e.target.value })} />; }\n", "e.target.value", "e.target.value.trim()", "QueryType different "),
        ("QueryPage", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function QueryPage() { const [q, setQ] = useSearchParams({ page: '1' }); const n = Number(q.get('page')); return <button onClick={() => setQ({ page: String(n + 1) })}>{n}</button>; }\n", "n + 1", "n + 2", "QueryPage different "),
        ("Item", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function Item() { const { id } = useParams<{ id: string }>(); return <h1>{id}</h1>; }\n", "{id}</h1>", "{id?.trim() ?? 'none'}</h1>", "Item different "),
        ("ItemSame", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function ItemSame() { const { id } = useParams<{ id: string }>(); return <h1>{id}</h1>; }\n", "const { id } = useParams<{ id: string }>();", "const p = useParams(); const id = p.id;", "ItemSame no_difference_seen"),
        ("ItemLoad", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function ItemLoad({ get }: { get: (id: string) => Promise<string> }) { const { id } = useParams(); const [v, set] = useState(''); useEffect(() => { get(id!).then(set); }, [id]); return <h1>{v}</h1>; }\n", "[id]", "[]", "ItemLoad different "),
        ("useBack", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function useBack(to: string) { const go = useNavigate(); return () => { go(to, { replace: true }); }; }\n", "replace: true", "replace: false", "useBack different "),
    ]);
}

/// Files and values that are only known by their names, and what stands behind `?`.
#[test]
fn styles_pictures_and_queries() {
    all_tried("styles", &[
        ("CAny", "import styles from './A.module.css';\nimport clsx from 'clsx';\nexport function CAny() { return <p className={styles.box}>x</p>; }\n", "styles.box", "(styles as any).box", "CAny no_difference_seen"),
        ("QJson", "import { useState, useEffect, useMemo, useCallback, useRef, memo, forwardRef } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function QJson() { const [q] = useSearchParams(); let f: any = {}; try { f = JSON.parse(q.get('f') ?? '{}'); } catch {} return <p>{f.name ?? 'none'}</p>; }\n", "f.name", "f.title", "QJson different "),
        ("CTern", "import styles from './A.module.css';\nimport clsx from 'clsx';\nexport function CTern({ v }: { v: 'a' | 'b' }) { return <p className={styles[v]}>x</p>; }\n", "return <p className={styles[v]}>", "const c = v === 'a' ? styles.a : styles.b; return <p className={c}>", "CTern no_difference_seen"),
        ("ATypeIn2", "import logo from './logo.svg';\nexport function ATypeIn2() { const src: any = logo; return typeof src === 'string' ? <img src={src} alt='s' /> : <i>none</i>; }\n", "alt='s'", "alt='logo'", "ATypeIn2 not_compared before: it asks for the type of something"),
        ("uPage", "export function uPage(s: string): number { const n = parseInt(new URLSearchParams(s).get('page') ?? '', 10); return n >= 1 && n <= 500 ? n : 1; }\n", "500", "50", "uPage different "),
        ("useTab", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function useTab(): string { const at = useLocation(); return at.hash.slice(1) || 'home'; }\n", "slice(1)", "slice(2)", "useTab different "),
        ("Spread", "import { useState, useEffect, useMemo } from 'react';\nimport { useLocation, useNavigate, useParams, useSearchParams, createSearchParams, Link, NavLink } from 'react-router-dom';\nexport function Spread() { const p = useParams(); return <p>{JSON.stringify(p)}</p>; }\n", "<p>{", "<p> {", "Spread not_compared it looks at all that `useParams` gives"),
        ("NextNav", "'use client';\nimport { useState, useEffect } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NextNav({ items }: { items: { href: string; name: string }[] }) { const at = usePathname(); return <nav>{items.map(i => <Link key={i.href} href={i.href} aria-current={at === i.href ? 'page' : undefined}>{i.name}</Link>)}</nav>; }\n", "at === i.href", "at.startsWith(i.href)", "NextNav different "),
        ("NextGo", "'use client';\nimport { useState, useEffect } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NextGo() { const r = useRouter(); return <button onClick={() => r.push('/a')}>x</button>; }\n", "r.push", "r.replace", "NextGo different "),
        ("NextGoSame", "'use client';\nimport { useState, useEffect } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NextGoSame() { const r = useRouter(); return <button onClick={() => r.push('/a')}>x</button>; }\n", "const r = useRouter(); return <button onClick={() => r.push('/a')}>", "const { push } = useRouter(); return <button onClick={() => { push('/a'); }}>", "NextGoSame no_difference_seen"),
        ("NextQuery", "'use client';\nimport { useState, useEffect } from 'react';\nimport { usePathname, useRouter, useSearchParams, useParams } from 'next/navigation';\nimport Link from 'next/link';\nexport function NextQuery() { const q = useSearchParams(); return <p>{q.get('a')}</p>; }\n", "q.get('a')", "q.getAll('a').join()", "NextQuery different "),
        ("Styled", "import styles from './Styled.module.css';\nexport function Styled({ a }: { a: string }) { return <div className={styles.box}><p className={styles.text}>{a}</p></div>; }\n", "styles.text", "styles.title", "Styled different "),
        ("StyledSame", "import styles from './Styled.module.css';\nexport function StyledSame({ a }: { a: string }) { return <div className={styles.box}><p className={styles.text}>{a}</p></div>; }\n", "styles.text", "styles['text']", "StyledSame no_difference_seen"),
        ("Sized", "import styles from './Styled.module.css';\nexport function Sized({ size }: { size: 's' | 'm' }) { return <p className={styles[size] ?? styles.m}>x</p>; }\n", " ?? styles.m", "", "Sized different "),
        ("All", "import styles from './Styled.module.css';\nexport function All() { return <p>{Object.keys(styles).length}</p>; }\n", "<p>{", "<p> {", "All not_compared it looks at all classes of `Styled.module`"),
        ("Code", "import { Prism } from 'react-syntax-highlighter';\nimport { oneDark, oneLight } from 'react-syntax-highlighter/dist/esm/styles/prism';\nexport function Code({ code }: { code: string }) { return <Prism style={oneDark}>{code}</Prism>; }\n", "style={oneDark}", "style={oneLight}", "Code different "),
        ("CodeSame", "import { Prism } from 'react-syntax-highlighter';\nimport { oneDark } from 'react-syntax-highlighter/dist/esm/styles/prism';\nexport function CodeSame({ code }: { code: string }) { return <Prism style={oneDark}>{code}</Prism>; }\n", "({ code }: { code: string }) { return <Prism style={oneDark}>{code}", "(p: { code: string }) { return <Prism style={oneDark}>{p.code}", "CodeSame no_difference_seen"),
        ("Logo", "import logo from './assets/logo.svg';\nexport function Logo({ alt }: { alt: string }) { return <img src={logo} alt={alt} />; }\n", "alt={alt}", "alt={alt || 'logo'}", "Logo different "),
        ("LogoSame", "import logo from './assets/logo.svg';\nexport function LogoSame({ alt }: { alt: string }) { return <img src={logo} alt={alt} />; }\n", "<img src={logo} alt={alt} />", "<img alt={alt} src={logo} />", "LogoSame no_difference_seen"),
        ("LogoMoved", "import logo from './assets/logo.svg';\nexport function LogoMoved() { return <img src={logo} />; }\n", "./assets/logo.svg", "./img/logo.svg", "LogoMoved different "),
        ("LogoText", "import logo from './assets/logo.svg';\nexport function LogoText() { return <i style={{ backgroundImage: `url(${logo})` }} />; }\n", "<i style", "<b style", "LogoText not_compared it looks at `assets/logo.svg`"),
        ("enc", "export function enc(a: string, b: number) { const q = new URLSearchParams({ a, b: String(b) }); return `?${q}`; }\n", "a, b: String(b)", "a: encodeURIComponent(a), b: String(b)", "enc different "),
        ("encSame", "export function encSame(a: string, b: number) { const q = new URLSearchParams({ a, b: String(b) }); return `?${q}`; }\n", "const q = new URLSearchParams({ a, b: String(b) });", "const q = new URLSearchParams(); q.append('a', a); q.append('b', `${b}`);", "encSame no_difference_seen"),
        ("dec", "export function dec(s: string): Record<string, string> { return Object.fromEntries(new URLSearchParams(s)); }\n", "Object.fromEntries(new URLSearchParams(s))", "Object.fromEntries([...new URLSearchParams(s)].reverse())", "dec different "),
        ("gives", "export function gives(a: string) { return new URLSearchParams({ a }); }\n", "{ a }", "{ a: a.trim() }", "gives different "),
    ]);
}

/// Functions with parameters that a component inside gets are called with what its props say.
#[test]
fn functions_given_to_components_are_called() {
    all_tried("hands", &[
        ("Prov", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype T = { list: string[]; add: (s: string) => void; drop: (at: number) => void };\nconst Ctx = createContext<T | null>(null);\nexport function Prov({ children }: { children: ReactNode }) { const [list, set] = useState<string[]>([]); const add = useCallback((s: string) => { set(l => [...l, s]); }, []); const drop = useCallback((at: number) => { set(l => l.filter((_, i) => i !== at)); }, []); return <Ctx.Provider value={{ list, add, drop }}>{children}</Ctx.Provider>; }\n", "i !== at", "i > at", "Prov different "),
        ("ProvStale", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype T = { list: string[]; add: (s: string) => void; drop: (at: number) => void };\nconst Ctx = createContext<T | null>(null);\nexport function ProvStale({ children }: { children: ReactNode }) { const [list, set] = useState<string[]>([]); const add = useCallback((s: string) => { set([...list, s]); }, [list]); const drop = (at: number) => { set(list.filter((_, i) => i !== at)); }; return <Ctx.Provider value={{ list, add, drop }}>{children}</Ctx.Provider>; }\n", "[list]", "[]", "ProvStale different "),
        ("ProvMemo", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype T = { list: string[]; add: (s: string) => void; drop: (at: number) => void };\nconst Ctx = createContext<T | null>(null);\nexport function ProvMemo({ children }: { children: ReactNode }) { const [list, set] = useState<string[]>([]); const add = (s: string) => { set(l => [...l, s]); }; const drop = (at: number) => { set(l => l.filter((_, i) => i !== at)); }; const value = { list, add, drop }; return <Ctx.Provider value={value}>{children}</Ctx.Provider>; }\n", "const value = { list, add, drop };", "const value = useMemo(() => ({ list, add, drop }), [list]);", "ProvMemo no_difference_seen"),
        ("Prov19", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype T = { list: string[]; add: (s: string) => void; drop: (at: number) => void };\nconst Ctx = createContext<T | null>(null);\nexport function Prov19({ children }: { children: ReactNode }) { const [list, set] = useState<string[]>([]); return <Ctx value={{ list, add: s => set(l => [...l, s]), drop: at => set(l => l.filter((_, i) => i !== at)) }}>{children}</Ctx>; }\n", "[...l, s]", "[s, ...l]", "Prov19 different "),
        ("ProvTrim", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype T = { list: string[]; add: (s: string) => void; drop: (at: number) => void };\nconst Ctx = createContext<T | null>(null);\nexport function ProvTrim({ children }: { children: ReactNode }) { const [list, set] = useState<string[]>([]); return <Ctx.Provider value={{ list, add: s => { if (s) set(l => [...l, s]); }, drop: () => {} }}>{children}</Ctx.Provider>; }\n", "if (s)", "if (s.trim())", "ProvTrim different "),
        ("Tog", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Toggle({ on, onChange }: { on: boolean; onChange: (v: boolean) => void }) { return <input type='checkbox' checked={on} onChange={e => onChange(e.target.checked)} />; }\nexport function Tog({ save }: { save: (b: boolean) => void }) { const [on, set] = useState(false); return <Toggle on={on} onChange={v => { set(v); save(v); }} />; }\n", "save(v)", "save(!v)", "Tog different "),
        ("TogSame", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Toggle({ on, onChange }: { on: boolean; onChange: (v: boolean) => void }) { return <input type='checkbox' checked={on} onChange={e => onChange(e.target.checked)} />; }\nexport function TogSame({ save }: { save: (b: boolean) => void }) { const [on, set] = useState(false); return <Toggle on={on} onChange={v => { set(v); save(v); }} />; }\n", "v => { set(v); save(v); }", "(next: boolean) => { save(next); set(next); }", "TogSame no_difference_seen"),
        ("Rend", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype Item = { id: number; name: string };\nfunction List({ items, renderItem, pick }: { items: Item[]; renderItem: (i: Item, n: number) => ReactNode; pick?: (id: number) => boolean }) { return <ul>{items.map(renderItem)}</ul>; }\nexport function Rend({ items }: { items: Item[] }) { return <List items={items} renderItem={(i, n) => <li key={i.id}>{n + 1}. {i.name}</li>} />; }\n", "n + 1", "n", "Rend different "),
        ("RendSame", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype Item = { id: number; name: string };\nfunction List({ items, renderItem, pick }: { items: Item[]; renderItem: (i: Item, n: number) => ReactNode; pick?: (id: number) => boolean }) { return <ul>{items.map(renderItem)}</ul>; }\nexport function RendSame({ items }: { items: Item[] }) { return <List items={items} renderItem={(i, n) => <li key={i.id} className='a b'>{n + 1}. {i.name}</li>} />; }\n", "(i, n) => <li key={i.id} className='a b'>{n + 1}. {i.name}</li>", "({ id, name }, n) => { return <li className='b a' key={id}>{1 + n}. {name}</li>; }", "RendSame no_difference_seen"),
        ("RendClick", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype Item = { id: number; name: string };\nfunction List({ items, renderItem, pick }: { items: Item[]; renderItem: (i: Item, n: number) => ReactNode; pick?: (id: number) => boolean }) { return <ul>{items.map(renderItem)}</ul>; }\nexport function RendClick({ items, go }: { items: Item[]; go: (id: number) => void }) { return <List items={items} renderItem={i => <li key={i.id} onClick={() => go(i.id)}>{i.name}</li>} />; }\n", "go(i.id)", "go(i.id + 1)", "RendClick not_compared it returns a function"),
        ("PickB", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype Item = { id: number; name: string };\nfunction List({ items, renderItem, pick }: { items: Item[]; renderItem: (i: Item, n: number) => ReactNode; pick?: (id: number) => boolean }) { return <ul>{items.map(renderItem)}</ul>; }\nexport function PickB({ items }: { items: Item[] }) { return <List items={items} renderItem={() => null} pick={id => id > 3} />; }\n", "id > 3", "id >= 3", "PickB different "),
        ("Pkg", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nimport { Select } from 'ui';\nexport function Pkg() { const [v, set] = useState(''); return <Select value={v} onValueChange={(x: string) => set(x.trim())} />; }\n", "x.trim()", "x", "Pkg not_compared it returns a function"),
        ("FCd", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nconst Row: FC<{ onPick: (id: number, name: string) => void }> = ({ onPick }) => <b onClick={() => onPick(1, 'a')} />;\nexport function FCd({ log }: { log: (s: string) => void }) { return <Row onPick={(id, name) => log(id + name)} />; }\n", "id + name", "name + id", "FCd different "),
        ("Memod", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nconst Row = memo(function Row({ onPick }: { onPick: (id: number) => void }) { return <b onClick={() => onPick(1)} />; });\nexport function Memod({ log }: { log: (s: number) => void }) { return <Row onPick={id => log(id)} />; }\n", "log(id)", "log(-id)", "Memod different "),
        ("Fwd", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nconst Row = forwardRef<HTMLDivElement, { onPick: (id: number) => void }>(({ onPick }, ref) => <b ref={ref as any} onClick={() => onPick(1)} />);\nexport function Fwd({ log }: { log: (s: number) => void }) { return <Row onPick={id => log(id)} />; }\n", "log(id)", "log(-id)", "Fwd different "),
        ("Gen", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Gen0<T>({ all, pick }: { all: T[]; pick: (t: T) => void }) { return <i onClick={() => pick(all[0]!)} />; }\nexport function Gen({ log }: { log: (s: number) => void }) { return <Gen0 all={[1, 2]} pick={n => log(n)} />; }\n", "log(n)", "log(n + 1)", "Gen not_compared it returns a function"),
        ("Setter", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Tabs({ at, onAt }: { at: 'a' | 'b'; onAt: (t: 'a' | 'b') => void }) { return <i onClick={() => onAt('b')}>{at}</i>; }\nexport function Setter() { const [at, set] = useState<'a' | 'b'>('a'); return <div><Tabs at={at} onAt={set} />{at === 'b' && <p>two</p>}</div>; }\n", "two", "zwei", "Setter different "),
        ("Never", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Toggle({ on, onChange }: { on: boolean; onChange: (v: boolean) => void }) { return <input type='checkbox' checked={on} onChange={e => onChange(e.target.checked)} />; }\nexport function Never({ ok }: { ok: boolean }) { return <Toggle on onChange={v => { if (v && !v) console.log(1); }} />; }\n", "console.log(1)", "console.log(2)", "Never no_difference_seen"),
        ("Asyn", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Form({ onSave }: { onSave: (s: string) => Promise<void> }) { return <i onClick={() => { void onSave('a'); }} />; }\nexport function Asyn({ put }: { put: (s: string) => Promise<void> }) { const [busy, set] = useState(false); return <div>{busy && '...'}<Form onSave={async s => { set(true); await put(s); set(false); }} /></div>; }\n", "await put(s); set(false);", "put(s); set(false);", "Asyn different "),
        ("Two", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Toggle({ on, onChange }: { on: boolean; onChange: (v: boolean) => void }) { return <input type='checkbox' checked={on} onChange={e => onChange(e.target.checked)} />; }\nexport function Two() { const [a, setA] = useState(false); const [b, setB] = useState(false); return <div><Toggle on={a} onChange={v => setA(v)} /><Toggle on={b} onChange={v => setB(v)} />{a && b && <p>both</p>}</div>; }\n", "setB(v)", "{ setB(v); setA(v); }", "Two different "),
        ("Reduce", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\ntype A = { type: 'add'; n: number } | { type: 'reset' };\nconst D = createContext<{ n: number; send: (a: A) => void } | undefined>(undefined);\nexport function Reduce({ children }: { children: ReactNode }) { const [n, set] = useState(0); const send = (a: A) => { if (a.type === 'add') set(x => x + a.n); else set(0); }; return <D.Provider value={{ n, send }}>{children}</D.Provider>; }\n", "set(0)", "set(1)", "Reduce different "),
        ("Child", "import { useState, useCallback, useMemo, useEffect, createContext, useContext, memo, forwardRef, type ReactNode, type FC } from 'react';\nfunction Show({ children }: { children: (n: number) => ReactNode }) { return <>{children(1)}</>; }\nexport function Child() { return <Show>{n => <b>{n}</b>}</Show>; }\n", "<b>{n}</b>", "<b>{n + 1}</b>", "Child not_compared it returns a function"),
    ]);
}

/// What they give, what they do to what they get, and what is changed in place.
#[test]
fn what_functions_given_to_components_do_counts() {
    all_tried("hands2", &[
        ("backoff", "export function backoff(base: number): { wait: (n: number) => Promise<void> } { return { wait: n => new Promise<void>(done => { setTimeout(done, base * n); }) }; }\n", "base * n", "base * n * n", "backoff different "),
        ("stuck", "export function stuck(base: number): { wait: (n: number) => Promise<void> } { return { wait: n => new Promise<void>(done => { setTimeout(done, base * n); }) }; }\n", "setTimeout(done,", "setTimeout(() => {},", "stuck not_compared"),
        ("given", "export function given(put: (s: string) => Promise<number>): { save: (v: string) => Promise<void> } { return { save: async v => { await put(v); } }; }\n", "await put(v);", "return put(v) as any;", "given no_difference_seen"),
        ("CellNull", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Grid({ title, onSave, render, cell, onPick, load, sub, icon, both, row, nodes }: { title?: string; onSave?: (v: string) => void; render?: (n: number) => ReactNode; cell?: (n: number) => { content: ReactNode; span: number }; onPick?: (n: number) => void | Promise<void>; load?: (id: string) => Promise<string | null>; sub?: (n: number) => () => void; icon?: (on: boolean) => ReactElement | null; both?: (n: number) => string | JSX.Element; row?: (n: number) => { className: string; selected?: boolean }; nodes?: (n: number) => ReactNode[] }) { return <div title={title}>{render?.(1)}</div>; }\nexport function CellNull() { return <Grid cell={n => ({ content: n > 0 ? <b>{n}</b> : null, span: 1 })} />; }\n", "n > 0 ? <b>{n}</b> : null", "n > 0 && <b>{n}</b>", "CellNull not_compared"),
        ("CloseNested", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Post = { id: number; title: string; author: { id: number; name: string } };\nfunction Card({ post, onLike, onDelete }: { post: Post; onLike: (id: number) => void; onDelete?: (postId: number) => void }) { return <p onClick={() => onLike(post.id)}>{post.title} {post.author.name}</p>; }\nexport function CloseNested({ post, like }: { post: Post; like: (n: number) => void }) { return <Card post={post} onLike={id => like(id)} />; }\n", "id => like(id)", "() => like(post.id)", "CloseNested not_compared it differs only if"),
        ("CopyRows", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Item = { id: number; name: string; done: boolean };\nfunction Tbl({ rows, first, onName, onNum, onId }: { rows: Item[]; first?: Item; onName?: (name: string) => void; onNum?: (n: number) => void; onId?: (id: number) => void }) { return <ul onClick={() => { onName?.('a'); }}>{first?.name}{rows.map(r => <li key={r.id}>{r.name}</li>)}</ul>; }\nexport function CopyRows({ rows }: { rows: Item[] }) { const [s, set] = useState(0); return <div>{s}<Tbl rows={rows} first={rows[0]} onNum={n => set(n)} /></div>; }\n", "rows={rows} first", "rows={rows.map(r => ({ ...r }))} first", "CopyRows no_difference_seen"),
        ("usePutDecl", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\ntype R = { get: () => number; put: (x: number) => void };\nexport function usePutDecl(): R { const r = useRef(0); return { get: () => r.current, put: x => { r.current = x; } }; }\n", "x => { r.current = x; }", "x => (r.current = x)", "usePutDecl no_difference_seen"),
        ("useKeepMut", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\nexport function useKeepMut() { const l = useRef<number[]>([]); return { read: () => l.current.join(), put: (v: number[]) => { l.current = [...v]; }, add: (n: number) => { l.current.push(n); } }; }\n", "l.current = [...v];", "l.current = v;", "useKeepMut different "),
        ("BoxStyle", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Box({ style, onDrag }: { style: { left: number }; onDrag: (x: number) => void }) { return <div style={style} onClick={() => onDrag(1)} />; }\nexport function BoxStyle() { const s = useRef({ left: 0 }); return <Box style={s.current} onDrag={x => { s.current.left = x; }} />; }\n", "style={s.current}", "style={{ left: s.current.left }}", "BoxStyle not_compared something that a component"),
        ("CtxModal", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\nconst S = createContext<{ openId: string | null; open: (openId: string) => void; close: () => void } | null>(null);\nexport function CtxModal({ children }: { children: ReactNode }) { const [openId, set] = useState<string | null>(null); return <S.Provider value={{ openId, open: v => set(v), close: () => set(null) }}>{children}</S.Provider>; }\n", "v => set(v)", "v => set(o => o ?? v)", "CtxModal different "),
        ("CtxTheme", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type ReactElement, type FC, type Dispatch, type SetStateAction } from 'react';\nconst S = createContext<{ themeId: string; setTheme: (themeId: string) => void } | null>(null);\nexport function CtxTheme({ children }: { children: ReactNode }) { const [themeId, set] = useState('light'); return <S.Provider value={{ themeId, setTheme: v => { set(v); localStorage.setItem('theme', v); } }}>{children}</S.Provider>; }\n", "set(v); localStorage", "localStorage", "CtxTheme different "),
        ("CellFrag", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Item = { id: number; name: string; done: boolean };\ntype Col = { key: 'id' | 'name' | 'done'; title: string };\nfunction Table({ rows, renderCell, compare, onSort }: { rows: Item[]; renderCell: (row: Item, col: Col) => ReactNode; compare?: (a: Item, b: Item) => number; onSort?: (key: Col['key'], dir: 'asc' | 'desc') => void }) { return <table>{rows.map(r => <tr key={r.id}><td>{renderCell(r, { key: 'id', title: 'Id' })}</td></tr>)}</table>; }\nexport function CellFrag({ rows }: { rows: Item[] }) { return <Table rows={rows} renderCell={(r, c) => <b>{r.name}</b>} />; }\n", "<b>{r.name}</b>", "<><b>{r.name}</b></>", "CellFrag no_difference_seen"),
        ("CellNum", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Item = { id: number; name: string; done: boolean };\ntype Col = { key: 'id' | 'name' | 'done'; title: string };\nfunction Table({ rows, renderCell, compare, onSort }: { rows: Item[]; renderCell: (row: Item, col: Col) => ReactNode; compare?: (a: Item, b: Item) => number; onSort?: (key: Col['key'], dir: 'asc' | 'desc') => void }) { return <table>{rows.map(r => <tr key={r.id}><td>{renderCell(r, { key: 'id', title: 'Id' })}</td></tr>)}</table>; }\nexport function CellNum({ rows }: { rows: Item[] }) { return <Table rows={rows} renderCell={(r, c) => String(r.id)} />; }\n", "String(r.id)", "r.id", "CellNum no_difference_seen"),
        ("PushCtx", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nconst L = createContext<{ list: string[]; add: (s: string) => void } | null>(null);\nexport function PushCtx({ children }: { children: ReactNode }) { const [list, set] = useState<string[]>([]); return <L.Provider value={{ list, add: s => set(l => [...l, s]) }}>{children}</L.Provider>; }\n", "[...l, s]", "{ l.push(s); return l; }", "PushCtx different "),
        ("usePush", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nexport function usePush() { const [all, set] = useState<string[]>([]); return { all, add: (s: string) => set(l => [...l, s]) }; }\n", "[...l, s]", "{ l.push(s); return l; }", "usePush different "),
        ("SortInPlace", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nconst L = createContext<{ list: number[]; sort: () => void; add: (n: number) => void } | null>(null);\nexport function SortInPlace({ children }: { children: ReactNode }) { const [list, set] = useState<number[]>([3, 1, 2]); return <L.Provider value={{ list, add: n => set([...list, n]), sort: () => set(l => [...l].sort((a, b) => a - b)) }}>{children}</L.Provider>; }\n", "[...l].sort", "l.sort", "SortInPlace different "),
        ("Load", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Feed({ load, onSubmit, parse }: { load?: (page: number) => Promise<string[]>; onSubmit?: (v: string) => Promise<{ ok: boolean; error?: string }>; parse?: (s: string) => { ok: boolean; value: number } }) { return <button onClick={async () => { await load?.(1); }}>more</button>; }\nexport function Load({ get }: { get: (p: number) => string[] }) { return <Feed load={async p => get(p).slice(0, 2)} />; }\n", "slice(0, 2)", "slice(0, 1)", "Load different "),
        ("OnValObj", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Input({ validate, onValidate, onFormat, onItems }: { validate?: (v: string) => string | null; onValidate?: (v: string) => { ok: boolean } ; onFormat?: (v: string) => string; onItems?: (n: number) => number[] }) { return <input onBlur={e => { onValidate?.(e.target.value); }} />; }\nexport function OnValObj() { return <Input onValidate={v => ({ ok: v.length > 2 })} />; }\n", "v.length > 2", "v.length >= 2", "OnValObj different "),
        ("VoidNotOn", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Pick({ select }: { select: (n: number) => void }) { return <i onClick={() => select(1)} />; }\nexport function VoidNotOn() { const last = useRef(0); const [n, set] = useState(0); return <div>{n}<Pick select={x => last.current = x} /></div>; }\n", "x => last.current = x", "x => { last.current = x; }", "VoidNotOn no_difference_seen"),
        ("ArgMut", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Sorter({ list, onReorder, normalize, onEach }: { list: number[]; onReorder: (l: number[]) => void; normalize?: (l: number[]) => void; onEach?: (o: { n: number }) => void }) { return <i onClick={() => onReorder(list)} />; }\nexport function ArgMut() { const [l, set] = useState([3, 1]); return <Sorter list={l} onReorder={x => set([...x].sort())} />; }\n", "[...x].sort()", "x.sort()", "ArgMut different "),
        ("NoteEdit", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Note = { id: string; text: string };\nconst Notes = createContext<{ notes: Note[]; add: (text: string) => void; edit: (id: string, text: string) => void } | null>(null);\nexport function NoteEdit({ children }: { children: ReactNode }) { const [notes, set] = useState<Note[]>([]); return <Notes.Provider value={{ notes, add: text => set(n => [...n, { id: crypto.randomUUID(), text }]), edit: (id, text) => set(n => n.map(x => x.id === id ? { ...x, text } : x)) }}>{children}</Notes.Provider>; }\n", "{ ...x, text } : x", "{ ...x, text: x.text + text } : x", "NoteEdit different "),
        ("OnRender", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Form({ onSubmit, onRenderRow, onMount, onBeforeUpload, subscribe, getProps, onStep }: { onSubmit?: (v: string) => boolean | void; onRenderRow?: (n: number) => ReactNode; onMount?: (id: string) => void | (() => void); onBeforeUpload?: (size: number) => false | { name: string }; subscribe?: (cb: (n: number) => void) => () => void; getProps?: (id: number) => { onClick: () => void; title: string }; onStep?: (n: number) => { next: number } | null }) { return <form onSubmit={() => { onSubmit?.('a'); }}>{onRenderRow?.(1)}</form>; }\nexport function OnRender() { return <Form onRenderRow={n => <b>{n + 1}</b>} />; }\n", "n + 1", "n + 2", "OnRender different "),
        ("OnFalse", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction Form({ onSubmit, onRenderRow, onMount, onBeforeUpload, subscribe, getProps, onStep }: { onSubmit?: (v: string) => boolean | void; onRenderRow?: (n: number) => ReactNode; onMount?: (id: string) => void | (() => void); onBeforeUpload?: (size: number) => false | { name: string }; subscribe?: (cb: (n: number) => void) => () => void; getProps?: (id: number) => { onClick: () => void; title: string }; onStep?: (n: number) => { next: number } | null }) { return <form onSubmit={() => { onSubmit?.('a'); }}>{onRenderRow?.(1)}</form>; }\nexport function OnFalse({ send }: { send: (s: string) => void }) { return <Form onSubmit={v => { if (!v) return false; send(v); }} />; }\n", "return false", "return", "OnFalse different "),
        ("CtxTwice", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nconst L = createContext<{ list: string[]; add: (s: string) => void } | null>(null);\nexport function CtxTwice({ children }: { children: ReactNode }) { const [list, set] = useState<string[]>([]); return <L.Provider value={{ list, add: s => set(l => [...l, s]) }}>{children}</L.Provider>; }\n", "set(l => [...l, s])", "set([...list, s])", "CtxTwice different "),
        ("IdClosure", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Item = { id: number; name: string; done: boolean };\nfunction Row({ item, onToggle, onRename, onRemove }: { item: Item; onToggle: (id: number) => void; onRename?: (id: number, name: string) => void; onRemove?: (item: Item) => void }) { return <li><input type='checkbox' checked={item.done} onChange={() => onToggle(item.id)} />{item.name}<button onClick={() => onRemove?.(item)}>x</button></li>; }\nexport function IdClosure({ start }: { start: Item[] }) { const [items, set] = useState(start); const toggle = (id: number) => set(l => l.map(x => x.id === id ? { ...x, done: !x.done } : x)); return <ul>{items.map(it => <Row key={it.id} item={it} onToggle={id => toggle(id)} />)}</ul>; }\n", "onToggle={id => toggle(id)}", "onToggle={() => toggle(it.id)}", "IdClosure not_compared it differs only if"),
        ("LoadCtx", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nconst U = createContext<{ user: string; login: (n: string) => Promise<boolean> } | null>(null);\nexport function LoadCtx({ children, post }: { children: ReactNode; post: (n: string) => Promise<boolean> }) { const [user, set] = useState(''); return <U.Provider value={{ user, login: async n => { const ok = await post(n); if (ok) set(n); return ok; } }}>{children}</U.Provider>; }\n", "return ok;", "return true;", "LoadCtx different "),
        ("useLoad", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nexport function useLoad(post: (n: string) => Promise<boolean>) { const [user, set] = useState(''); return { user, login: async (n: string) => { const ok = await post(n); if (ok) set(n); return ok; } }; }\n", "return ok;", "return true;", "useLoad different "),
        ("UuidDrop", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Note = { id: string; text: string };\nconst Notes = createContext<{ notes: Note[]; add: (text: string) => void; edit: (id: string, text: string) => void } | null>(null);\nexport function UuidDrop({ children }: { children: ReactNode }) { const [notes, set] = useState<Note[]>([]); return <Notes.Provider value={{ notes, add: text => set(n => [...n, { id: `n${n.length + 1}`, text }]), edit: (id, text) => set(n => n.map(x => x.id === id ? { ...x, text } : x)) }}>{children}</Notes.Provider>; }\n", "{ ...x, text } : x", "x : x", "UuidDrop different "),
        ("RenderNull", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\ntype Item = { id: number; name: string; done: boolean };\ntype Col = { key: 'id' | 'name' | 'done'; title: string };\nfunction Table({ rows, renderCell, compare, onSort }: { rows: Item[]; renderCell: (row: Item, col: Col) => ReactNode; compare?: (a: Item, b: Item) => number; onSort?: (key: Col['key'], dir: 'asc' | 'desc') => void }) { return <table>{rows.map(r => <tr key={r.id}><td>{renderCell(r, { key: 'id', title: 'Id' })}</td></tr>)}</table>; }\nexport function RenderNull({ rows }: { rows: Item[] }) { return <Table rows={rows} renderCell={r => { if (!r.done) return; return <b>{r.name}</b>; }} />; }\n", "return;", "return null;", "RenderNull no_difference_seen"),
        ("NumRef", "import { useState, useCallback, useMemo, useEffect, useReducer, useRef, createContext, useContext, memo, forwardRef, type ReactNode, type FC, type Dispatch, type SetStateAction } from 'react';\nfunction G({ measure }: { measure: (n: number) => void }) { return <i onClick={() => measure(1)} />; }\nexport function NumRef() { const w = useRef(0); return <G measure={n => (w.current = n)} />; }\n", "n => (w.current = n)", "n => { w.current = n; }", "NumRef no_difference_seen"),
    ]);
}

/// A method may give functions, such as `off`, which are called between the other calls.
#[test]
fn functions_that_methods_give_are_called() {
    const BUS: &str = "export class Bus { private all = new Map<string, Set<(n: number) => void>>(); on(name: string, f: (n: number) => void): () => void { if (!this.all.has(name)) this.all.set(name, new Set()); this.all.get(name)!.add(f); return () => { this.all.get(name)?.delete(f); }; } emit(name: string, n: number): void { this.all.get(name)?.forEach(f => f(n)); } size(name: string): number { return this.all.get(name)?.size ?? 0; } }\n";
    const CACHE: &str = "export class Cache { private m = new Map<string, unknown>(); memoize<A extends unknown[], R>(fn: (...args: A) => R): (...args: A) => R { return (...args) => { const k = JSON.stringify(args); if (this.m.has(k)) return this.m.get(k) as R; const v = fn(...args); this.m.set(k, v); return v; }; } get size() { return this.m.size; } }\n";
    const RULES: &str = "export class Rules { operators(): Record<string, (a: number, b: number) => boolean> { return { '==': (a, b) => a === b, '>': (a, b) => a > b, in: (a, b) => a % 2 === b % 2 }; } }\n";
    const DB: &str = "export class Db { private d = new Map<string, number>(); multi(): { add: (k: string, n: number) => void; run: () => number } { const todo: [string, number][] = []; return { add: (k, n) => { todo.push([k, n]); }, run: () => { for (const [k, n] of todo) this.d.set(k, n); return todo.length; } }; } get(k: string) { return this.d.get(k); } }\n";
    const JOBS: &str = "export class Jobs { private log: string[] = []; lock(name: string): () => Promise<void> { this.log.push(name); return async () => { await Promise.resolve(); this.log = this.log.filter(x => x !== name); }; } held() { return this.log.length; } }\n";
    all_tried("given", &[
        ("off", BUS, "?.delete(f); };", "?.clear(); };", "Bus.on different "),
        ("off_nothing", BUS, "return () => { this.all.get(name)?.delete(f); };", "return () => {};", "Bus.on different "),
        ("off_same", BUS, "return () => { this.all.get(name)?.delete(f); };", "const s = this.all.get(name)!; return () => { s.delete(f); };", "Bus.on no_difference_seen"),
        ("splice_off", "export class Store { private l: ((v: string) => void)[] = []; private v = ''; subscribe(f: (v: string) => void) { this.l.push(f); return () => { const i = this.l.indexOf(f); if (i >= 0) this.l.splice(i, 1); }; } set(v: string) { this.v = v; for (const f of [...this.l]) f(v); } get() { return this.v; } }\n", "this.l.splice(i, 1)", "this.l.splice(i, 2)", "Store.subscribe different "),
        ("memo_key", CACHE, "JSON.stringify(args)", "String(args[0])", "Cache.memoize different "),
        ("memo_same", CACHE, "const v = fn(...args); this.m.set(k, v); return v;", "const r = fn(...args); this.m.set(k, r); return r;", "Cache.memoize no_difference_seen"),
        ("ops", RULES, "a > b", "a >= b", "Rules.operators different "),
        ("ops_same", RULES, "a > b", "b < a", "Rules.operators no_difference_seen"),
        ("multi", DB, "return todo.length;", "const n = todo.length; todo.length = 0; return n;", "Db.multi different "),
        ("multi_same", DB, "for (const [k, n] of todo) this.d.set(k, n);", "todo.forEach(([k, n]) => this.d.set(k, n));", "Db.multi no_difference_seen"),
        ("hook_same", "type Hooks = { before?: (n: number) => number; after?: (n: number) => string };\nexport class Plug { readonly name = 'p'; readonly hooks: Hooks = { before: n => n + 1, after: n => `${n}!` }; }\n", "n + 1", "1 + n", "Plug.hooks no_difference_seen"),
        ("getter", "type Hooks = { before?: (n: number) => number; after?: (n: number) => string };\nexport class Plug { readonly name = 'p'; get hooks(): Hooks { return { before: n => n + 1, after: n => `${n}!` }; } }\n", "`${n}!`", "`${n}?`", "Plug.hooks different "),
        ("lock", JOBS, "x !== name", "x === name", "Jobs.lock different "),
        ("lock_same", JOBS, "await Promise.resolve();", "await null;", "Jobs.lock no_difference_seen"),
        ("unknown", "export class A { private n = 0; f() { return (x) => { this.n += x; }; } get() { return this.n; } }\n", "+= x", "-= x", "A.f not_compared"),
        ("nested", "export class A { f(): () => () => number { return () => () => 1; } }\n", "() => 1", "() => 2", "A.f not_compared"),
        ("throws", "export class A { f(): (n: number) => number { return n => { throw new Error('x'); }; } }\n", "'x'", "'y'", "A.f not_compared"),
        ("state", "export class A { counter(): { n: number; up: () => void } { const o = { n: 0, up: () => { o.n++; } }; return o; } }\n", "o.n++", "o.n += 2", "A.counter different "),
        ("static", "export class A { static all: string[] = []; static use(s: string): () => void { A.all.push(s); return () => { A.all = A.all.filter(x => x !== s); }; } }\n", "x !== s", "x === s", "A.use different "),
        ("hoisted", "const none = () => {};\nexport class A { private k = new Set<string>(); on(s: string): () => void { if (this.k.has(s)) return () => {}; this.k.add(s); return () => { this.k.delete(s); }; } get size() { return this.k.size; } }\n", "return () => {};", "return none;", "A.on no_difference_seen"),
        ("other_off", "export class A { private n = 1; on(): () => void { this.n++; return () => { this.n--; }; } get() { return this.n > 0 ? 'a' : 'b'; } }\n", "this.n > 0", "this.n >= 0", "A.get different "),
        // What an independent review found.
        ("reset", "export class Ids { private n = 0; generator(): () => number { return () => ++this.n; } reset(): void { this.n = 0; } }\n", "this.n = 0; } }", "} }", "Ids.reset different "),
        ("later", "export class Jobs { private n = 0; task(): () => void { return () => { void this.work(1); }; } private async work(k: number) { await null; this.n += k; } get done() { return this.n; } }\n", "void this.work(1);", "", "Jobs.task different "),
        ("nobody", "export class Jobs { private n = 0; start(): void { void this.work(1); } private async work(k: number) { await null; this.n += k; } get done() { return this.n; } }\n", "void this.work(1);", "", "Jobs.start different "),
        ("void", "export class V { private s = new Set<string>(); add(t: string): VoidFunction { this.s.add(t); return () => this.s.delete(t); } get n() { return this.s.size; } }\n", "() => this.s.delete(t)", "() => { this.s.delete(t); }", "V.add no_difference_seen"),
        ("field", "export class F { private n = 0; go: () => void = () => ++this.n; get at() { return this.n; } }\n", "() => ++this.n", "() => { this.n++; }", "F.go no_difference_seen"),
        ("keys", "type State = { title: string; n: number };\nexport class Form { private v: State = { title: '', n: 0 }; setter<K extends keyof State>(k: K): (v: State[K]) => void { return v => { this.v[k] = v; }; } text() { return this.v.title.trim(); } }\n", "this.v.title.trim()", "String(this.v.title).trim()", "Form.text not_compared it may depend on a function that `setter` gives"),
        ("once", "export class Bus { private all = new Set<(n: number) => void>(); on(f: (n: number) => void): () => void { this.all.add(f); return () => { this.all.delete(f); }; } once(f: (n: number) => void): () => void { const off = this.on(n => { off(); f(n); }); return off; } emit(n: number) { for (const f of [...this.all]) f(n); } }\n", "this.all.add(f); return () => { this.all.delete(f); };", "const { all } = this; all.add(f); return () => { all.delete(f); };", "Bus.on no_difference_seen"),
        // And a second one.
        ("typed", "export class Ctx { private all: string[] = []; add: (s: string) => void = s => { this.all.push(s.trim()); }; get text() { return this.all.join(); } }\n", "s.trim()", "String(s).trim()", "Ctx.add no_difference_seen"),
        ("class", "type Fields = { name: string; size: number };\nexport class Field<K extends keyof Fields> { text = ''; constructor(private k: K) {} setter(): (v: Fields[K]) => void { return v => { this.text = `${this.k}=${v}`; }; } }\n", "=${v}`", "=${this.k === 'size' ? Number(v) : v}`", "Field.setter not_compared"),
        ("either", "type Arg<S> = S extends 'circle' ? { r: number } : { side: number };\nexport class Areas { of<S extends 'circle' | 'square'>(s: S): (a: Arg<S>) => number { return (a: any) => s === 'circle' ? a.r * 3 : a.side ** 2; } }\n", "s === 'circle'", "'r' in a", "Areas.of not_compared"),
        ("mapped", "type State = { title: string; count: number };\nexport class S { s: State = { title: '', count: 0 }; setters(): { [K in keyof State]: (v: State[K]) => void } { return { title: v => { this.s.title = v; }, count: v => { this.s.count = v; } }; } }\n", "this.s.count = v", "this.s.count = Number(v)", "S.setters no_difference_seen"),
        ("opens", "export class Link { private shut = false; private log: string[] = []; connect(ok: boolean): void { void this.open(ok); } private async open(ok: boolean) { await null; if (!this.shut) this.log.push(ok ? 'open' : 'closed'); } close(): void { this.shut = true; } get state() { return this.log.join(); } }\n", "void this.open(ok)", "void this.open(!ok)", "Link.connect different "),
    ]);
}

/// A computer that is busy gives code less of its time, which says nothing about the code.
/// If calls say nothing, those of the function itself are left out first, then those of what it gives.
#[test]
fn calls_are_given_up_one_kind_at_a_time() {
    let all = include_str!("../src/trial/outside.js");
    let i = all.find("async function compare(job)").unwrap();
    let compare = &all[i..i + all[i..].find("async function judged").unwrap()];
    let script = format!(
        r#"class Refused extends Error {{}}
        const PRIVATE = "", TOTAL = 4000, clock = () => 0;
        let last;
        const judged = async job => {{ const said = [...job.gives.map(g => g.own ?? g.path[0]), ...job.quiet ? ["quiet"] : []].join("+") || "none"; tried.push(said); if (said !== last) throw Object.assign(new Refused("no"), {{ seen: last === "seen" }}); return said; }};
        let tried;
        {compare}
        (async () => {{ for (const [object, gives, end] of [[1, ["m"], "quiet"], [1, ["m"], "m"], [1, ["m"], "m+f"], [0, ["g"], "g"], [0, [], "none"], [1, ["m"], "seen"]]) {{
            tried = []; last = end;
            try {{ await compare({{ repeat: "f", object: object ? {{ whole: true }} : null, gives: gives.map(g => ({{ path: [g] }})), parameters: [], literals: [] }}); }} catch {{ tried.push("refused"); }}
            console.log(tried.join(" "));
        }} }})();"#
    );
    let out = Command::new("node").args(["-e", &script]).output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    assert_eq!(said.lines().collect::<Vec<_>>(), ["m+f m quiet", "m+f m", "m+f", "g+f g", "f none", "m+f refused"], "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn only_time_with_a_processor_counts() {
    let all = include_str!("../src/trial/outside.js");
    let part = |from: &str, to: &str| { let i = all.find(from).unwrap(); &all[i..i + all[i..].find(to).unwrap()] };
    // Each call says how much was worked until it was cut off, or that it came to an end.
    let script = format!(
        r#"let cpu = 0, now = 0; process.cpuUsage = process.threadCpuUsage = () => ({{ user: cpu * 1000, system: 0 }}); performance.now = () => now;
        const types = require("node:util").types, PATIENCE = 1500, SURE = 5000;
        class Refused extends Error {{}}
        {}{}
        const cut = () => Object.assign(new Error(), {{ code: "ERR_SCRIPT_EXECUTION_TIMEOUT" }});
        const tries = (ms, needs, share) => {{
            const limits = [];
            for (;;) try {{
                const end = timed(ms, limit => {{ limits.push(limit); const done = needs <= limit * share; now += done ? needs / share : limit; cpu += done ? needs : limit * share; if (!done) throw cut(); return "done"; }}); return [...limits, end].join(" ");
            }} catch (e) {{ if (!(e instanceof Starved)) return [...limits, e instanceof Busy ? "busy" : late(e) ? "late" : e].join(" "); }}
        }};
        const show = (...of) => {{ slack = 1; seen = {{ passed: now, worked: cpu }}; console.log(tries(...of)); }};
        show(1500, 1000, 1); show(1500, 1e9, 1); show(1500, 1000, .5); show(5000, 4000, .3); show(5000, 1e9, .4); show(5000, 4000, .05); show(100, 50, .05);"#,
        part("const MOST = 4", "const input ="),
        part("const late = e", "const text = v"),
    );
    let out = Command::new("node").args(["-e", &script]).output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    let ends: Vec<_> = said.lines().map(|l| (l.split(' ').count() - 1, l.rsplit(' ').next().unwrap())).collect();
    // One that is only slow is never called endless: what has no end is `late`, the others are done or given up.
    assert_eq!(ends.iter().map(|e| e.1).collect::<Vec<_>>(), ["done", "late", "done", "done", "late", "busy", "done"], "{said}{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(ends[..2].iter().map(|e| e.0).collect::<Vec<_>>(), [1, 1], "a free computer needs no second try: {said}");
}
