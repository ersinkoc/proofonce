//! Installs instructions for AI coding tools into a project.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

const SKILL: &str = include_str!("../agents/SKILL.md");
const SECTION: &str = include_str!("../agents/AGENTS.md");
/// In every file or section written here, so that updating never touches
/// anything else.
const START: &str = "<!-- proofonce:start -->";
const END: &str = "<!-- proofonce:end -->";

pub fn install(dir: &str) -> ExitCode {
    let dir = Path::new(dir);
    let skill = dir.join(".claude/skills/proofonce/SKILL.md");
    let done = write_skill(&skill).and_then(|()| write_notes(dir));
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}

/// A `CLAUDE.md` or `AGENTS.md` as it was found.
struct Notes {
    path: PathBuf,
    /// The section is in there.
    ours: bool,
    /// It hands on to the other file.
    leads_on: bool,
}

fn notes(path: PathBuf, others: &[&str]) -> Result<Option<Notes>, String> {
    Ok(read(&path)?.map(|text| {
        let ours = text.lines().any(|l| l.trim() == START || l.trim() == END);
        let leads_on = others.iter().any(|o| leads_to(&text, o));
        Notes { path, ours, leads_on }
    }))
}

/// Whether the text imports the file as `@AGENTS.md`, not in a code block, or
/// is a link to it that git has checked out as text.
fn leads_to(text: &str, other: &str) -> bool {
    let mut code = false;
    text.trim() == other
        || text.lines().any(|l| {
            let fence = l.trim_start().starts_with("```") || l.trim_start().starts_with("~~~");
            code ^= fence;
            !code && !fence && l.split_whitespace().any(|w| w.strip_prefix('@').is_some_and(|w| w.trim_end_matches(['.', ',', ')', ';']) == other))
        })
}

/// `AGENTS.md` is for all tools. Claude Code does not read it in a project with
/// a `CLAUDE.md`, so one that is there gets the section as well, unless it
/// leads to `AGENTS.md`.
fn write_notes(dir: &Path) -> Result<(), String> {
    let agents = dir.join("AGENTS.md");
    let of_claude = [
        notes(dir.join("CLAUDE.md"), &["AGENTS.md", "./AGENTS.md"])?,
        notes(dir.join(".claude/CLAUDE.md"), &["../AGENTS.md"])?,
    ];
    let of_claude: Vec<Notes> = of_claude.into_iter().flatten().collect();
    // The other way round: `AGENTS.md` is only a link to `CLAUDE.md`.
    let is_link = read(&agents)?.is_some_and(|t| matches!(t.trim(), "CLAUDE.md" | "./CLAUDE.md" | ".claude/CLAUDE.md"));
    if !is_link {
        write_section(&agents)?;
    }
    if of_claude.iter().any(|n| n.ours) {
        return of_claude.iter().filter(|n| n.ours).try_for_each(|n| write_section(&n.path));
    }
    if let Some(n) = of_claude.iter().find(|n| n.leads_on) {
        println!("{} leads to AGENTS.md, left alone", n.path.display());
    } else if let Some(n) = of_claude.first() {
        write_section(&n.path)?;
    } else if dir.join("CLAUDE.local.md").exists() {
        println!("Claude Code does not read AGENTS.md next to a CLAUDE.local.md; a CLAUDE.md with the line @AGENTS.md helps");
    }
    Ok(())
}

fn read(path: &Path) -> Result<Option<String>, String> {
    match std::fs::read_to_string(path) {
        Ok(s) => Ok(Some(s)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: cannot read: {e}", path.display())),
    }
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    let folder = path.parent().filter(|p| !p.as_os_str().is_empty());
    folder
        .map_or(Ok(()), std::fs::create_dir_all)
        .and_then(|()| std::fs::write(path, text))
        .map_err(|e| format!("{}: cannot write: {e}", path.display()))?;
    println!("wrote {}", path.display());
    Ok(())
}

fn write_skill(path: &Path) -> Result<(), String> {
    match read(path)? {
        Some(old) if !old.contains(START) => {
            Err(format!("{}: not written by proofonce, left alone", path.display()))
        }
        _ => write(path, SKILL),
    }
}

fn write_section(path: &Path) -> Result<(), String> {
    let old = read(path)?.unwrap_or_default();
    // The markers count only on lines of their own: a text may talk about them.
    let mut at = 0;
    let (mut starts, mut ends) = (Vec::new(), Vec::new());
    for line in old.split_inclusive('\n') {
        let text = line.trim_start_matches('\u{feff}').trim();
        let from = at + line.find(text).unwrap_or(0);
        match text {
            START => starts.push(from),
            END => ends.push(from + END.len()),
            _ => {}
        }
        at += line.len();
    }
    let section = SECTION.trim_end().replace("\r\n", "\n");
    let mark = if old.contains("\r\n") { "\r\n" } else { "\n" };
    let section = section.replace('\n', mark);
    let new = match (&starts[..], &ends[..]) {
        ([], []) if old.trim().is_empty() => format!("{section}{mark}"),
        ([], []) => format!("{}{mark}{mark}{section}{mark}", old.trim_end()),
        (&[a], &[b]) if a < b => format!("{}{section}{}", &old[..a], &old[b..]),
        _ => return Err(format!("{}: the proofonce markers are damaged, left alone", path.display())),
    };
    write(path, &new)
}
