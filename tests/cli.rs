//! The command as programs and coding agents see it.

use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::Command;

fn folder(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cli").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("proofonce.ts"), proofonce::front::RUNTIME).unwrap();
    dir
}

fn run(dir: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_proofonce")).args(args).current_dir(dir).output().unwrap();
    (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap())
}

/// Checks `code` with `--json` and returns the entry of the file.
fn check(name: &str, args: &[&str], code: &str) -> (Value, PathBuf) {
    let dir = folder(name);
    let imports = "type int, requires, ensures, draft, invariant, decreases, idiv";
    std::fs::write(dir.join("a.ts"), format!("import {{ {imports} }} from \"./proofonce.ts\";\n{code}")).unwrap();
    let args: Vec<&str> = args.iter().copied().chain(["--json", "--no-cache", "a.ts"]).collect();
    let (exit, text) = run(&dir, &args);
    let mut all: Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(all["schema"], 3);
    assert_eq!(all["exit_code"], exit);
    assert!(include_str!("../runtime/package.json").contains(all["npm_package"].as_str().unwrap()));
    let file = all["files"][0].take();
    if file["status"] == "no_contracts" {
        assert_eq!(exit, 2);
    } else {
        assert_eq!(file["status"], ["proved", "not_proved", "error"][exit as usize]);
    }
    (file, dir)
}

#[test]
fn a_counterexample_has_arguments_and_result() {
    let (file, _) = check("refuted", &[], "function f(n: int, up: boolean): int {
  requires(n >= 0 && n < 9);
  ensures(r => r >= n);
  return up ? n : n - 1;
}");
    let f = &file["functions"][0];
    assert_eq!((&f["name"], &f["line"], &f["status"]), (&json!("f"), &json!(2), &json!("refuted")));
    let p = &f["problems"][0];
    assert_eq!((&p["kind"], &p["line"], &p["column"]), (&json!("ensures"), &json!(5), &json!(10)));
    let e = &p["evidence"];
    assert_eq!(e["type"], "counterexample");
    assert_eq!(e["arguments"]["up"], false);
    assert_eq!(e["returned"].as_i64().unwrap(), e["arguments"]["n"].as_i64().unwrap() - 1);
    assert!(!f["fixes"]["body"].as_array().unwrap().is_empty());
}

#[test]
fn objects_are_shown_as_objects() {
    let code = "interface P { age: int; name: string } interface O { price: int; who: P; unread: int }
function f(o: O, ok: boolean): int {
  requires(o.price === 3 && o.who.age === 5 && ok);
  ensures(r => r === o.who.age);
  return o.price;
}";
    let (file, dir) = check("objects", &["--no-repair"], code);
    let evidence = &file["functions"][0]["problems"][0]["evidence"];
    assert_eq!(evidence["arguments"], json!({ "o": { "price": 3, "who": { "age": 5 } }, "ok": true }));
    let (_, text) = run(&dir, &["--no-repair", "--no-cache", "a.ts"]);
    assert!(text.contains("(executed): o = { price: 3, who: { age: 5 } }, ok = true  ->  returns 3"), "{text}");

    // Shown as the call has to be written, not with the names inside.
    let code = "function f(n: int, { price: p, who: { age } }: { price: int; other: int; who: { age: int } }): int {
  requires(n === 1 && p === 3 && age === 5);
  ensures(r => r === p + age);
  return n;
}";
    let (file, _) = check("objects_without_name", &["--no-repair"], code);
    let evidence = &file["functions"][0]["problems"][0]["evidence"];
    assert_eq!(evidence["arguments"], json!({ "n": 1, "argument 2": { "price": 3, "who": { "age": 5 } } }));
}

#[test]
fn a_missing_invariant_is_not_a_counterexample() {
    let code = "function f(n: int): int {
  requires(n >= 0);
  ensures(r => r <= n);
  let c = 0;
  for (let i = 0; i < n; i++) {
    if (i % 2 === 0) c++;
  }
  return c;
}";
    let (file, _) = check("suspect", &[], code);
    let f = &file["functions"][0];
    assert_eq!(f["status"], "not_proved");
    let e = &f["problems"][0]["evidence"];
    assert_eq!((&e["type"], &e["runs_fine_with_these_arguments"]), (&json!("not_ruled_out"), &json!(true)));
    assert!(e["loop_state"]["c"].is_i64());
    assert_eq!(f["missing_invariants"], json!([{ "line": 6, "column": 32, "insert": "invariant(() => c <= i);" }]));

    let (file, dir) = check("suspect-fix", &["--fix"], code);
    let f = &file["functions"][0];
    assert_eq!((&file["status"], &f["fix_applied"]), (&json!("proved"), &json!(true)));
    // The entry describes the file as it is now, hints included.
    assert_eq!((&f["status"], &f["problems"]), (&json!("proved"), &json!([])));
    assert_eq!(f["also_satisfied_by"], json!(["return 0", "return n"]));
    assert!(std::fs::read_to_string(dir.join("a.ts")).unwrap().contains("invariant(() => c <= i);"));
}

#[test]
fn hints_on_proved_functions() {
    let (file, _) = check("hints", &[], "function f(a: int): int { requires(a > 0); ensures(r => r >= 0); draft(r => r > 0); if (a < 0) { return 1; } return a; }
function g(a: int): int { requires(a > 0); return a; }
function h(a: int): int { return a; }");
    let (f, g) = (&file["functions"][0], &file["functions"][1]);
    assert_eq!(f["status"], "proved");
    assert_eq!(f["unconfirmed_drafts"], json!(["r > 0"]));
    assert_eq!(f["also_satisfied_by"], json!(["return 0"]));
    assert_eq!(f["unreachable_lines"], json!([2]));
    assert_eq!(g["says_nothing_about_result"], true);
    assert_eq!(file["not_checked"], json!(["h"]));
}

/// A proof of a contract that nobody confirmed, or that says nothing, is no
/// reason for CI to be green.
#[test]
fn strict_rejects_contracts_that_say_too_little() {
    let head = "import { type int, requires, ensures, draft, idiv } from \"./proofonce.ts\";\n";
    let half = "function half(n: int): int { requires(n >= 0); ensures(r => 2 * r <= n && n < 2 * r + 2); return idiv(n, 2); }\n";
    let silent = "function silent(n: int): int { requires(n >= 0); return n; }\n";
    let trivial = "function trivial(n: int): int { requires(n > 5); ensures(r => r >= 0); return n - 1; }\n";
    let drafted = "function drafted(n: int): int { requires(n >= 0); ensures(r => 2 * r <= n && n < 2 * r + 2); draft(r => r <= n); return idiv(n, 2); }\n";
    let wrong = "function wrong(n: int): int { requires(n >= 0); ensures(r => r === n + 1); draft(r => r >= 0); return idiv(n, 2); }\n";
    let dir = folder("strict");
    let run_on = |code: &[&str], args: &[&str]| {
        std::fs::write(dir.join("a.ts"), format!("{head}{}", code.concat())).unwrap();
        run(&dir, &[args, &["--no-cache", "a.ts"]].concat())
    };
    let json_of = |code: &[&str]| {
        let (exit, text) = run_on(code, &["--strict", "--json"]);
        let mut all: Value = serde_json::from_str(&text).unwrap();
        (exit, all["files"][0].take())
    };

    assert_eq!(run_on(&[half, silent, trivial, drafted], &[]).0, 0);
    assert_eq!(run_on(&[half], &["--strict"]).0, 0);
    let (exit, file) = json_of(&[half]);
    assert_eq!((exit, &file["status"], &file["functions"][0]["too_weak"]), (0, &json!("proved"), &json!([])));

    for (code, why) in [
        (silent, "says_nothing_about_result"),
        (trivial, "also_satisfied_by"),
        (drafted, "unconfirmed_drafts"),
    ] {
        let (exit, text) = run_on(&[half, code], &["--strict"]);
        let name = code["function ".len()..].split('(').next().unwrap();
        assert_eq!(exit, 1, "{text}");
        assert!(text.contains(&format!("too weak for --strict: {name}\n")), "{text}");
        assert!(!text.contains("warning"), "{text}");
        let (exit, file) = json_of(&[half, code]);
        assert_eq!((exit, &file["status"]), (1, &json!("too_weak")));
        assert_eq!(file["functions"][1]["status"], "proved");
        assert_eq!(file["functions"][1]["too_weak"], json!([why]));
    }

    // A failure is the more important news.
    let (exit, file) = json_of(&[silent, wrong]);
    assert_eq!((exit, &file["status"]), (1, &json!("not_proved")));
    assert_eq!(file["functions"][1]["too_weak"], json!([]));
    assert_eq!(run_on(&[half], &["--strict", "--int"]).0, 2);
    assert_eq!(run(&dir, &["add", "--strict", "a.ts"]).0, 2);
}

/// After a fix, the new code is what counts.
#[test]
fn strict_looks_at_the_fixed_code() {
    let code = "import { type int, requires, ensures, draft } from \"./proofonce.ts\";
function next(n: int): int { requires(n >= 0 && n < 9); ensures(r => r === n + 1); DRAFT return n - 1; }\n";
    for (draft, exit) in [("", 0), ("draft(r => r > 0);", 1)] {
        for json in [&["--json"][..], &[]] {
            let dir = folder("strict_fix");
            std::fs::write(dir.join("a.ts"), code.replace("DRAFT", draft)).unwrap();
            let args = [&["--strict", "--fix", "--no-cache", "a.ts"], json].concat();
            let (got, text) = run(&dir, &args);
            assert_eq!(got, exit, "{text}");
            assert!(std::fs::read_to_string(dir.join("a.ts")).unwrap().contains("return n + 1"), "{text}");
        }
    }
}

#[test]
fn other_statuses() {
    let (file, _) = check("contradiction", &[], "function f(a: int): int { requires(a > 0 && a < 0); return a; }");
    assert_eq!(file["functions"][0]["status"], "contradictory_requires");
    assert_eq!(file["functions"][0]["requires_can_be_met"], false);
    let (file, _) = check("relies", &[], "function g(a: int): int { ensures(r => r > a); return a; }
function f(a: int): int { ensures(r => r > a); return g(a); }");
    assert_eq!(file["functions"][1]["status"], "proved");
    assert_eq!(file["functions"][1]["only_holds_once_proved"], json!(["g"]));
}

#[test]
fn errors_have_a_place_unless_they_concern_the_file() {
    let (file, _) = check("subset", &[], "function f(a: number): int { requires(true); return 1; }");
    assert_eq!((&file["errors"][0]["line"], &file["errors"][0]["column"]), (&json!(2), &json!(15)));
    let (exit, text) = run(&folder("missing"), &["--json", "nothing.ts"]);
    assert_eq!(exit, 2);
    let all: Value = serde_json::from_str(&text).unwrap();
    let e = &all["files"][0]["errors"][0];
    assert!(e["message"].as_str().unwrap().contains("cannot read") && e["line"].is_null());
}

#[test]
fn files_without_contracts_do_not_hide_the_others() {
    let (file, dir) = check("no-contracts", &[], "function g(a: int): int { return a; }");
    assert_eq!((&file["status"], &file["not_checked"]), (&json!("no_contracts"), &json!(["g"])));
    let import = "import { type int, requires } from \"./proofonce.ts\";\n";
    std::fs::write(dir.join("b.ts"), format!("{import}function f(a: int): int {{ requires(a > 0); return a; }}")).unwrap();
    assert_eq!(run(&dir, &["--no-cache", "a.ts", "b.ts"]).0, 0);
    let (exit, text) = run(&dir, &["--no-cache", "a.ts"]);
    assert!(exit == 2 && text.contains("nothing was verified"));
}

#[test]
fn add_reports_what_it_wrote() {
    let (file, dir) = check("add", &["add"], "function f(a: int): int { return a % a; }\nfunction g(a: number): int { return 1; }");
    assert_eq!(file["status"], "proved");
    assert_eq!(file["added"]["functions"][0]["lines"][0], "requires(a !== 0);");
    assert_eq!(file["added"]["left_alone"][0]["name"], "g");
    assert!(std::fs::read_to_string(dir.join("a.ts")).unwrap().contains("requires(a !== 0);"));
}

#[test]
fn whole_numbers_have_to_be_claimed() {
    let code = "export function f(a: number, b: number): number { return a % b; }";
    let (file, dir) = check("int-unclear", &["add"], code);
    assert_eq!(file["added"]["whole_numbers_unclear"], json!(["f"]));
    assert!(std::fs::read_to_string(dir.join("a.ts")).unwrap().contains(code));
    let (file, _) = check("int", &["add", "--int"], code);
    assert_eq!(file["status"], "proved");
    assert_eq!(file["added"]["functions"][0]["lines"][0], "requires(isInt(a, b));");
    assert_eq!(run(&dir, &["--int", "a.ts"]).0, 2, "it only makes sense with add");
}

#[test]
fn agents_installs_and_updates_without_touching_the_rest() {
    let dir = folder("agents");
    let (skill, notes) = (dir.join(".claude/skills/proofonce/SKILL.md"), dir.join("AGENTS.md"));
    let read = |p: &Path| std::fs::read_to_string(p).unwrap();
    std::fs::write(&notes, "# Mine\n\nKeep this.\n").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert!(read(&skill).starts_with("---\nname: proofonce\ndescription: "));
    let first = read(&notes);
    assert!(first.starts_with("# Mine\n\nKeep this.\n\n<!-- proofonce:start -->"));

    // An older section is replaced where it is.
    let old = first.replace("## Contracts and proofs (proofonce)", "## Old") + "\nAfter.\n";
    std::fs::write(&notes, old).unwrap();
    assert_eq!(run(&dir, &["agents", "."]).0, 0);
    assert_eq!(read(&notes), first + "\nAfter.\n");

    // Somebody else's files are not overwritten.
    std::fs::write(&skill, "my own skill").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 2);
    assert_eq!(read(&skill), "my own skill");
}

/// Claude Code reads `AGENTS.md` only if there is no `CLAUDE.md`.
#[test]
fn agents_writes_to_a_claude_md_that_is_there() {
    let dir = folder("agents-claude");
    let claude = dir.join("CLAUDE.md");
    let read = |p: &Path| std::fs::read_to_string(p).unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert!(!claude.exists(), "it is not made");
    let section = read(&dir.join("AGENTS.md"));

    std::fs::write(&claude, "# Mine\n").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert_eq!(read(&claude), format!("# Mine\n\n{section}"));
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert_eq!(read(&claude), format!("# Mine\n\n{section}"), "only once");

    // With an import it is read already.
    for text in ["@AGENTS.md\n", "# Mine\n\nSee @./AGENTS.md.\n"] {
        std::fs::write(&claude, text).unwrap();
        assert_eq!(run(&dir, &["agents"]).0, 0);
        assert_eq!(read(&claude), text);
    }

    // Damaged markers are left for the user.
    std::fs::write(&claude, "<!-- proofonce:start -->\nhalf").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 2);
    assert_eq!(read(&claude), "<!-- proofonce:start -->\nhalf");

    // The other place for it, alone and together with the first.
    let inner = dir.join(".claude/CLAUDE.md");
    std::fs::remove_file(&claude).unwrap();
    for (text, new) in [("# In\n", format!("# In\n\n{section}")), ("@../AGENTS.md\n", "@../AGENTS.md\n".into()), ("@AGENTS.md\n", format!("@AGENTS.md\n\n{section}"))] {
        std::fs::write(&inner, text).unwrap();
        assert_eq!(run(&dir, &["agents"]).0, 0);
        assert_eq!(read(&inner), new);
    }
    std::fs::write(&claude, "# Mine\n").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert_eq!(read(&claude), "# Mine\n", "the other one has it");
    std::fs::write(&inner, "# In\n").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert_eq!(read(&claude), format!("# Mine\n\n{section}"));
    assert_eq!(read(&inner), "# In\n", "once is enough");
}

/// Whatever is in there and was not written by proofonce stays.
#[test]
fn agents_keeps_what_others_wrote() {
    let dir = folder("agents-keep");
    let (notes, claude) = (dir.join("AGENTS.md"), dir.join("CLAUDE.md"));
    let read = |p: &Path| std::fs::read_to_string(p).unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    let section = read(&notes);
    let (start, end) = ("<!-- proofonce:start -->", "<!-- proofonce:end -->");

    // Not clear what belongs to whom.
    for text in [format!("{start}\nold\n\nkeep me\n\n{section}"), format!("{section}\n{section}"), format!("{end}\n{start}\n")] {
        std::fs::write(&claude, &text).unwrap();
        assert_eq!(run(&dir, &["agents"]).0, 2);
        assert_eq!(read(&claude), text);
    }
    // A text about the markers, and an import that is only an example.
    for text in [format!("What is between `{start}` and `{end}` is generated.\n"), "```\n@AGENTS.md\n```\n".to_string()] {
        std::fs::write(&claude, &text).unwrap();
        assert_eq!(run(&dir, &["agents"]).0, 0);
        assert_eq!(read(&claude), format!("{text}\n{section}"));
    }
    // The other line endings.
    std::fs::write(&claude, "# Mine\r\n").unwrap();
    for _ in 0..2 {
        assert_eq!(run(&dir, &["agents"]).0, 0);
        assert_eq!(read(&claude), format!("# Mine\r\n\r\n{}", section.replace('\n', "\r\n")));
    }
    // A link that git has written as text, in both directions.
    std::fs::write(&claude, "AGENTS.md").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert_eq!(read(&claude), "AGENTS.md");
    std::fs::write(&notes, "CLAUDE.md").unwrap();
    std::fs::write(&claude, "# Mine\n").unwrap();
    assert_eq!(run(&dir, &["agents"]).0, 0);
    assert_eq!(read(&notes), "CLAUDE.md");
    assert_eq!(read(&claude), format!("# Mine\n\n{section}"));
}

/// The instructions name fields and values; all of them must exist.
#[test]
fn instructions_match_the_output() {
    let code = [include_str!("../src/json.rs"), include_str!("../src/main.rs"), include_str!("../src/same_command.rs"), include_str!("../src/diff_command.rs"), include_str!("../src/split_command.rs")].concat();
    let skill = include_str!("../agents/SKILL.md");
    let words = skill.split('`').skip(1).step_by(2).filter(|w| {
        w.contains('_') && w.chars().all(|c| c.is_ascii_lowercase() || matches!(c, '_' | '.'))
    });
    let mut seen = 0;
    for word in words {
        let field = word.rsplit('.').next().unwrap();
        assert!(code.contains(&format!("\"{field}\"")), "{word}");
        seen += 1;
    }
    assert!(seen > 8);
}

#[test]
fn the_examples_in_the_instructions_are_proved() {
    let dir = folder("instruction-examples");
    let example = |text: &str| text.split("```ts\n").nth(1).unwrap().split("```").next().unwrap().replace("\"proofonce\"", "\"./proofonce.ts\"");
    std::fs::write(dir.join("skill.ts"), example(include_str!("../agents/SKILL.md"))).unwrap();
    assert_eq!(run(&dir, &["--no-cache", "skill.ts"]).0, 0);
    // It is the model for new functions, so its contract has to say enough.
    std::fs::write(dir.join("notes.ts"), example(include_str!("../agents/AGENTS.md"))).unwrap();
    assert_eq!(run(&dir, &["--no-cache", "--strict", "notes.ts"]).0, 0);
}

/// `proofonce agents --help` once made a folder with that name.
#[test]
fn options_are_not_taken_for_folders() {
    let dir = folder("no-folders");
    for command in ["init", "agents"] {
        for option in ["--help", "-h", "--strict"] {
            let (exit, _) = run(&dir, &[command, option]);
            assert_eq!(exit, 2, "{command} {option}");
            assert!(!dir.join(option).exists(), "{command} {option}");
        }
    }
}

#[test]
fn a_contract_next_to_jsx_is_explained() {
    let dir = folder("jsx-hint");
    let rule = "import { ensures } from \"./proofonce.ts\";\nexport function yes(): boolean { ensures(r => r); return true; }\n";
    std::fs::write(dir.join("a.tsx"), format!("{rule}export const A = () => <b>x</b>;\n")).unwrap();
    let (exit, text) = run(&dir, &["a.tsx"]);
    assert_eq!(exit, 2);
    assert!(text.contains("belong in a `.ts` file"), "{text}");
    std::fs::write(dir.join("b.tsx"), rule).unwrap();
    assert_eq!(run(&dir, &["b.tsx"]).0, 0);
}

/// A description is not taken for the text itself.
#[test]
fn values_that_are_only_described_are_marked() {
    let dir = folder("described");
    std::fs::write(dir.join("a.ts"), "import { ensures } from \"proofonce\";\nexport function f(xs: string[]): boolean { ensures(r => !r); return xs.some(x => x.length < 2); }\n").unwrap();
    let (_, out) = run(&dir, &["--no-cache", "--no-repair", "--json", "a.ts"]);
    let text = out.replace(char::is_whitespace, "");
    assert!(!text.contains("[\"atextwith"), "{out}");
}

#[test]
fn rules_in_large_functions_are_shown() {
    let dir = folder("split");
    let code = "export async function pay(used: number, limit: number) {\n  await go();\n  return Math.max(0, limit - used);\n}\n";
    std::fs::write(dir.join("a.ts"), code).unwrap();
    let (exit, text) = run(&dir, &["split", "--no-cache", "a.ts"]);
    assert_eq!(exit, 0);
    for part in ["3  in `pay`", "Math.max(0, limit - used)", "could be  computePay(limit, used)", "draft(r => r >= 0);", "1 suggestion; nothing was changed", "taken for whole numbers"] {
        assert!(text.contains(part), "{part}\n{text}");
    }
    let (_, out) = run(&dir, &["split", "--no-cache", "--json", "a.ts"]);
    let out: Value = serde_json::from_str(&out).unwrap();
    let part = &out["files"][0]["parts"][0];
    assert_eq!((&part["line"], &part["in"], &part["call"]), (&json!(3), &json!("pay"), &json!("computePay(limit, used)")));
    assert_eq!(std::fs::read_to_string(dir.join("a.ts")).unwrap(), code);
    assert_eq!(run(&dir, &["split", "none.ts"]).0, 2);
    assert_eq!(run(&dir, &["split"]).0, 2);
    assert_eq!(run(&dir, &["split", "--fix", "a.ts"]).0, 2);
}

#[test]
fn two_versions_are_compared() {
    let dir = folder("same");
    let write = |name: &str, code: &str| std::fs::write(dir.join(name), code).unwrap();
    let load = "export async function load(n: number): Promise<number> { return n; }\n";
    write("a.ts", &format!("export function f(n: number): number {{ return n > 1 ? 5 : 0; }}\nexport function g(n: number): number {{ return n; }}\n{load}"));
    write("b.ts", &format!("export function f(m: number): number {{ return m >= 1 ? 5 : 0; }}\nexport function g(n: number): number {{ return 0 + n; }}\n{load}"));
    write("c.ts", load);
    let (code, text) = run(&dir, &["same", "--no-cache", "a.ts", "b.ts"]);
    assert_eq!(code, 1);
    for part in ["✗ f: not the same", "m = 1  ->  before: 0, now: 5", "✓ g: the same for every input", "- load: not compared", "taken for whole numbers"] {
        assert!(text.contains(part), "{part}\n{text}");
    }
    let (_, out) = run(&dir, &["same", "--no-cache", "--json", "a.ts", "b.ts"]);
    let out: Value = serde_json::from_str(&out).unwrap();
    let f = &out["functions"][0];
    assert_eq!((&f["status"], &f["arguments"], &f["before"]["returns"], &f["now"]["returns"]), (&json!("different"), &json!({ "m": 1 }), &json!(0), &json!(5)));
    assert_eq!(out["functions"][2]["status"], "not_compared");
    // A field that only one of them reads is shown as well.
    write("d.ts", "export function f(o: { p: number; q: number }): number { return o.p + o.q; }");
    write("e.ts", "export function f(o: { p: number; q: number }): number { return o.p; }");
    assert!(run(&dir, &["same", "--no-cache", "d.ts", "e.ts"]).1.contains("o = { p: 0, q: 1 }  ->  before: 1, now: 0"));
    assert_eq!(run(&dir, &["same", "a.ts", "a.ts"]).0, 0);
    // Nothing could be compared, or not even read.
    assert_eq!(run(&dir, &["same", "c.ts", "c.ts"]).0, 2);
    assert_eq!(run(&dir, &["same", "a.ts", "none.ts"]).0, 2);
    assert_eq!(run(&dir, &["same", "a.ts"]).0, 2);
    // The files stay as they are.
    assert_eq!(std::fs::read_to_string(dir.join("c.ts")).unwrap(), load);
}

/// Fields can be called `size` and `length` themselves, and a `Map` is written out whole.
#[test]
fn maps_and_sets_are_shown_as_code() {
    for (takes, body, want) in [
        ("(o: { size: int[]; n: int }): int", "ensures(r => r < 1); return o.size.length + o.n;", json!({ "o": { "size": [], "n": 1 } })),
        ("(o: { length: int[]; n: int }): int", "ensures(r => r < 1); return o.length.length + o.n;", json!({ "o": { "length": [], "n": 1 } })),
        ("(o: { size: Set<int>; n: int }): int", "ensures(r => r < 1); return o.size.size + o.n;", json!({ "o": { "size": { "code": "new Set([])" }, "n": 1 } })),
    ] {
        let (file, _) = check("sizes", &["--no-repair"], &format!("function f{takes} {{ {body} }}"));
        let all = file["functions"][0]["problems"].as_array().unwrap();
        assert!(all.iter().any(|p| p["evidence"]["arguments"] == want), "{all:?}");
    }
    let (file, _) = check("maps", &["--no-repair"], "function f(m: Map<string, {}>, k: string): int { ensures(r => r === 0); return m.get(k) === undefined ? 0 : 1; }
function g(m: Map<string, int>): int { ensures(r => r <= 1); return m.size; }");
    for i in 0..2 {
        let map = &file["functions"][i]["problems"][0]["evidence"]["arguments"]["m"]["code"];
        let map = map.as_str().unwrap_or_else(|| panic!("{file}"));
        assert!(map.starts_with("new Map([[") && !map.contains("undefined"), "{map}");
    }
}
