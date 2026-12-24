//! Installs instructions for AI coding tools into a project.

use std::path::Path;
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
    let done = write_skill(&skill).and_then(|()| write_section(&dir.join("AGENTS.md")));
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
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
    let section = SECTION.trim_end();
    let new = match read(path)? {
        None => format!("{section}\n"),
        Some(old) => match (old.find(START), old.find(END)) {
            (None, None) if old.trim().is_empty() => format!("{section}\n"),
            (None, None) => format!("{}\n\n{section}\n", old.trim_end()),
            (Some(a), Some(b)) if a < b => format!("{}{section}{}", &old[..a], &old[b + END.len()..]),
            _ => return Err(format!("{}: the proofonce markers are damaged, left alone", path.display())),
        },
    };
    write(path, &new)
}
