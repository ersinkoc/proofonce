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
    assert_eq!(statuses(&all), ["src/price.ts shipping: same", "src/price.ts discount: different", "src/price.ts loud: not_compared"]);
    assert_eq!((all["exit_code"].as_i64(), users(&all).len()), (Some(1), 0));
    // From a folder inside, and against the commit by its id.
    let id = all["since"]["id"].as_str().unwrap();
    assert_eq!(statuses(&json(&dir.join("src"), &[&id[..12]])), statuses(&all));
    let (code, text) = run(&dir, &[]);
    assert_eq!(code, 1);
    for part in ["✓ shipping: the same for every input", "✗ discount: not the same", "- loud: not compared; ", "functions: 1 not the same, 1 the same, 1 not compared"] {
        assert!(text.contains(part), "{part}\n{text}");
    }
    assert!(!text.contains("still"), "{text}");
}

#[test]
fn functions_that_use_a_change_are_looked_at() {
    let dir = repository("users", &[
        ("a.ts", "const RATE = 3;\nexport function fee(n: number): number { return n * RATE; }\nexport function both(n: number): number { return fee(n) + 1; }\nexport function none(n: number): number { return n; }\n"),
        ("b.ts", "export { fee as cost } from \"./a\";\n"),
        ("c.ts", "import { cost } from \"./b\";\nimport { none } from \"./a.js\";\nexport async function pay(n: number) { return cost(n); }\nexport async function other(n: number) { return none(n); }\nexport const later = (n: number) => pay(n);\n"),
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
        ("view.tsx", "export function View(p: { n: number }) { return <i>{p.n}</i>; }\nexport function twice(n: number): number { return n * 3; }\n"),
        ("bad.ts", "export function f(): number { return\n"),
    ]);
    let all = json(&dir, &[]);
    assert_eq!(all["files"][0]["error"], "now it has a syntax error");
    assert_eq!(statuses(&all), ["view.tsx View: not_compared", "view.tsx twice: not_compared"]);
    assert_eq!((all["exit_code"].as_i64(), json(&dir, &["--strict"])["exit_code"].as_i64()), (Some(0), Some(1)));
    // Nothing that looks like an option gets to git.
    assert_eq!(run(&dir, &["--output=x"]).0, 2);
    let (code, text) = run(&dir, &["nothing-like-this"]);
    assert_eq!((code, text.trim()), (2, "! git knows no commit `nothing-like-this`"));
}
