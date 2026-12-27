//! Writes contracts for functions that have none.
//!
//! `requires` follows from the code: without it some step can fail. It is
//! written as is. What a function returns is another matter. The code only says
//! what it does, not what it should do, so facts about the result are written
//! as `draft` for somebody to confirm.

use crate::ast::*;
use crate::fractions::{Facts, Trace, Traces};
use crate::front::{self, Diag};
use crate::interp::{self, QUICK, Stop, Value};
use crate::needs::{Need, needs, presence, show};
use crate::smt::{self, Answer, Smt};
use crate::suggest;
use crate::types::{self, Files};
use crate::vc;
use crate::verify;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// Stands in for a contract while a function is being worked on.
const PLACEHOLDER: &str = "/*proofonce*/ensures(r => true);";
/// `int` in place of a `number` that may have to come back.
const CONVERTED: &str = "int/*proofonce*/";
/// The same in an object type or type alias, which functions share.
const CONVERTED_TYPE: &str = "int/*proofonce:type*/";
/// Names a contract can need, as they are imported.
const NAMES: [(&str, &str); 7] = [
    ("throws", "throws"),
    ("int", "type int"),
    ("requires", "requires"),
    ("ensures", "ensures"),
    ("draft", "draft"),
    ("invariant", "invariant"),
    ("isInt", "isInt"),
];
const MAX_DRAFTS: usize = 4;
/// For one function. Running out of it only means that nothing is written.
const BUDGET: Duration = Duration::from_secs(15);

#[derive(Debug, Default)]
pub struct Added {
    pub source: String,
    /// Function name and the lines written into it.
    pub done: Vec<(String, Vec<String>)>,
    /// Function name and why it was left alone.
    pub skipped: Vec<(String, String)>,
    /// Those of them that `--int` would handle, if their numbers are whole.
    pub unclear: Vec<String>,
    /// Files with types that would have to be named for that as well.
    pub unclear_in: Vec<PathBuf>,
    /// Other named files whose types were converted, with their new text.
    pub others: Vec<(PathBuf, String)>,
}

#[derive(Clone, Copy)]
pub struct Options<'a> {
    /// The user says that the numbers in the named files are whole.
    pub int: bool,
    /// Where to import from if the file does not import the library yet.
    pub library: &'a str,
    /// Where the file is, to find the ones it takes types from.
    pub path: Option<&'a Path>,
    /// The files the user named, which are the only ones that may be changed.
    pub named: &'a [PathBuf],
}

impl Default for Options<'_> {
    fn default() -> Self {
        Options { int: false, library: "proofonce", path: None, named: &[] }
    }
}

/// How this file can import the library.
pub fn library_for(path: &Path) -> &'static str {
    if path.with_file_name("proofonce.ts").is_file() { "./proofonce.ts" } else { "proofonce" }
}

/// Another file that types are taken from.
struct Other {
    path: PathBuf,
    real: PathBuf,
    named: bool,
    /// Its text with every `number` in a type converted, and the original.
    converted: String,
    before: String,
}

impl Other {
    fn text(&self) -> (PathBuf, String) {
        (self.real.clone(), self.converted.clone())
    }
}

/// The files with types that could be converted, and traces of fractions in
/// them and in all files that were named.
fn others(options: &Options, files: &Files) -> Result<(Vec<Other>, Traces), Vec<Diag>> {
    let mut facts = vec![];
    let this = options.path.map(types::real);
    let named: Vec<PathBuf> = options.named.iter().map(|p| types::real(p)).collect();
    let used = files.used();
    // Each file once, with the first spelling of its path.
    let mut all: BTreeMap<PathBuf, &PathBuf> = BTreeMap::new();
    for (path, given) in named.iter().cloned().zip(options.named) {
        all.entry(path).or_insert(given);
    }
    for given in &used {
        all.entry(types::real(given)).or_insert(given);
    }
    for (path, given) in &all {
        let found = std::fs::read_to_string(path)
            .map_err(|e| e.to_string())
            .and_then(|text| Facts::of_file(path, &text));
        match found {
            Ok(found) => facts.push((types::shown(given), found)),
            // The user relies on it: a fraction in there would go unnoticed.
            Err(why) if options.int && named.contains(path) && this.as_ref() != Some(path) => {
                let msg = format!("{} cannot be searched for fractions: {why}", types::shown(given));
                return Err(vec![Diag { span: Span::default(), msg }]);
            }
            Err(_) => {}
        }
    }
    let mut out: Vec<Other> = vec![];
    for path in &used {
        let real = types::real(path);
        if !out.iter().any(|o| o.real == real)
            && let Ok(before) = std::fs::read_to_string(path)
        {
            let named = named.contains(&real);
            out.push(Other { path: path.clone(), real, named, converted: String::new(), before });
        }
    }
    let mut traces = Traces::of_project(&facts);
    traces.at = this.clone();
    if let Some(given) = this.and_then(|p| all.get(&p).copied()) {
        traces = traces.seen_from(&types::shown(given));
    }
    Ok((out, traces))
}

impl Other {
    /// Returns whether there is anything to convert. `library` is how the file at
    /// `main` imports the library.
    fn convert(&mut self, traces: &Traces, main: Option<&Path>, library: &str) -> bool {
        let Ok(o) = front::outline_with(&self.before, traces) else { return false };
        let mut edits: Vec<(Span, String)> =
            o.type_numbers.iter().map(|n| (*n, CONVERTED_TYPE.to_string())).collect();
        if edits.is_empty() {
            return false;
        }
        if !o.names.iter().any(|n| n == "int") {
            let (at, before, after) = match &o.runtime {
                Some((_, end)) => {
                    let line = self.before[*end as usize..].find('\n').map_or(self.before.len() as u32, |i| end + i as u32);
                    (line, "\n", "")
                }
                None => (o.top.0, "", if o.top.1 { "\n" } else { "\n\n" }),
            };
            let copy = main
                .filter(|_| library.starts_with('.') && library_for(&self.path) == "proofonce")
                .and_then(|main| types::import_path(&self.path, &main.with_file_name("").join(library)));
            let near = copy.as_deref().unwrap_or(library_for(&self.path));
            let from = o.runtime.as_ref().map_or(near, |r| &r.0);
            edits.push((Span::new(at, at), format!("{before}import type {{ int }} from \"{from}\";{after}")));
        }
        self.converted = edited(&self.before, edits);
        true
    }
}

fn edited(text: &str, mut edits: Vec<(Span, String)>) -> String {
    edits.sort_by_key(|e| std::cmp::Reverse(e.0.start));
    let mut out = text.to_string();
    for (span, text) in edits {
        out.replace_range(span.start as usize..span.end as usize, &text);
    }
    out
}

/// Fails only if the file cannot be verified for reasons that have nothing to
/// do with missing contracts.
pub fn add(src: &str, options: Options, smt: &mut Smt) -> Result<Added, Vec<Diag>> {
    let mut outline = front::outline(src)?;
    let mut out = Added { source: src.to_string(), ..Added::default() };
    let disk = options.path.map(Files::around).unwrap_or_default();
    let everything = |_: &front::Shape| true;
    // The functions that work without touching any type.
    let own = prepare(src, &outline, options.library, &everything, false, &disk)?.1;
    let (mut others, more) = others(&options, &disk)?;
    outline = front::outline_with(src, &more)?;
    let library = outline.runtime.as_ref().map_or(options.library, |r| &r.0).to_string();
    // The library that is there may be older.
    let throws = options.path.is_none_or(|p| front::check_library(p, &library, true).is_ok())
        // Another thing with that name may be in the file.
        && (outline.names.iter().any(|n| n == "throws") || !src.contains("throws"));
    // These include the text that was given, which can be newer than the disk.
    others.retain_mut(|o| o.convert(&outline.traces, options.path, &library));

    // See what would happen if all numbers were whole, but do not act on it.
    let with = |keep: &dyn Fn(&Other) -> bool| disk.replacing(others.iter().filter(|o| keep(o)).map(Other::text));
    let (_, all, skipped) = prepare(src, &outline, options.library, &everything, true, &with(&|_| true))?;
    // Some functions do not say `number` themselves, but read such a field.
    let via_types: Vec<String> = all.iter().filter(|n| !own.contains(n)).cloned().collect();
    let numeric = |name: &str| {
        via_types.iter().any(|n| n == name)
            || outline.functions.iter().any(|f| f.name == name && !f.numbers.is_empty())
    };
    if !options.int {
        out.skipped.extend(skipped.into_iter().filter(|s| numeric(&s.0)));
        for name in all.iter().filter(|n| numeric(n)) {
            let why = "it uses `number`, with no trace of fractions";
            out.skipped.push((name.clone(), why.into()));
            out.unclear.push(name.clone());
        }
    }
    let wanted = |f: &front::Shape| options.int || !numeric(&f.name);
    let mut files = if options.int { with(&|o| o.named) } else { disk.clone() };
    let (mut work, mut open, skipped) = prepare(src, &outline, options.library, &wanted, options.int, &files)?;
    if options.int {
        out.unclear = all.iter().filter(|n| !open.contains(n)).cloned().collect();
    }
    if !out.unclear.is_empty() {
        for o in &others {
            let rest = prepare(src, &outline, options.library, &everything, true, &with(&|p| p.real != o.real))?.1;
            if out.unclear.iter().any(|n| !rest.contains(n)) {
                out.unclear_in.push(o.path.clone());
            }
        }
    }
    out.skipped.extend(skipped);
    let import = import_text(src, &outline, options.library, &|_| true);

    while let Some(prog) = settle(&mut work, &mut open, &mut out.skipped, &files)? {
        // Callees first, because callers need their `requires`.
        let index = |name: &String| prog.funcs.iter().position(|f| f.name == *name).expect("is open");
        let next = open
            .iter()
            .position(|n| !prog.funcs[index(n)].callees().iter().any(|&c| c < prog.own && open.contains(&prog.funcs[c].name)))
            .expect("recursion was rejected");
        let name = open.remove(next);
        let i = index(&name);
        // Nothing follows fractions into lists, and the guard cannot stop them there.
        let f = &prog.funcs[i];
        let numbers = f.lists.iter().flat_map(|l| &l.columns).any(|&c| f.vars[c].ty == Ty::Column(Item::Int));
        let keyed = f.lists.iter().all(|l| l.keyed.is_some());
        if numeric(&name) && numbers {
            work = give_up(&work, &name);
            out.skipped.push((name, format!("it takes a {} with numbers, for which types are not converted yet; write `int` there yourself", if keyed { "`Map` or `Set`" } else { "list" })));
            continue;
        }
        // A field that is only known with its default value has no name to be guarded by.
        let relevant = prog.relevant_params(i);
        let unnamed = f.params.iter().zip(relevant).any(|(&p, read)| read && f.vars[p].ty == Ty::Int && f.vars[p].name.contains(' '));
        if numeric(&name) && unnamed {
            work = give_up(&work, &name);
            out.skipped.push((name, "it takes apart a parameter with default values, for which types are not converted yet; write `int` there yourself".into()));
            continue;
        }
        let result = contract(&work, &prog, i, throws, smt).or_else(|e| match (e, guard(&prog, i)) {
            // The guard is a contract too, and callers need one.
            (Failure::NothingToSay, Some(g)) if numeric(&name) => {
                Ok((replace_placeholder(&work, &name, &format!("\n  {g}\n")), vec![g]))
            }
            (e, _) => Err(e),
        });
        match result {
            Ok((new, lines)) => {
                work = in_function(&new, &name, |f| f.replace(CONVERTED, "int"));
                out.done.push((name, lines));
            }
            Err(why) => {
                work = give_up(&work, &name);
                out.skipped.push((name, why.text().into()));
            }
        }
    }

    // What is left are the fields of object types. Those that no contract needs
    // stay as they were.
    let int_field;
    (work, int_field) = restore(&work, &|text| front::parse_at(text, &files).is_ok());
    for o in others.iter().filter(|o| options.int && o.named) {
        let with = |text: &str| files.replacing([(o.real.clone(), text.to_string())]);
        let (text, any) = restore(&o.converted, &|text| front::parse_at(&work, &with(text)).is_ok());
        // Without such a field the import is not needed either.
        files = with(if any { &text } else { &o.before });
        if any {
            out.others.push((o.path.clone(), text));
        }
    }

    // Only now is it known which callers are verified. A stronger condition on
    // the parameters cannot make a proof fail, and verified callers meet it.
    let (mut now, prog) = (front::outline(&work)?, front::parse_at(&work, &files)?);
    for (name, lines) in out.done.iter_mut().filter(|d| numeric(&d.0)) {
        let i = prog.funcs.iter().position(|f| f.name == *name).expect("was just written");
        let Some(g) = guard(&prog, i).filter(|g| !lines.contains(g)) else { continue };
        if now.open_to_unverified_code(name) {
            let shape = now.functions.iter().find(|f| f.name == *name).expect("was just written");
            work.insert_str(shape.body_start as usize, &format!("\n  {g}"));
            lines.insert(0, g);
            now = front::outline(&work)?;
        }
    }

    let used = |n: &str| match n {
        "int" => int_field || out.done.iter().any(|d| numeric(&d.0)),
        n => out.done.iter().flat_map(|d| &d.1).any(|l| l.contains(&format!("{n}("))),
    };
    out.source = match import {
        Some(all) => {
            let needed = import_text(src, &outline, options.library, &used).unwrap_or_default();
            work.replacen(&all, &needed, 1)
        }
        None => work,
    };
    let prog = front::parse_at(&out.source, &files)?;
    for (name, _) in &out.done {
        let i = prog.funcs.iter().position(|f| f.name == *name).expect("was just written");
        assert!(verify::holds(&prog, i, smt), "the contract of {name} was proved a moment ago");
    }
    Ok(out)
}

/// Turns every converted type back into `number` where `works` allows it, and
/// says whether any had to stay. Most can go back, so they are tried together.
fn restore(text: &str, works: &dyn Fn(&str) -> bool) -> (String, bool) {
    let parts: Vec<&str> = text.split(CONVERTED_TYPE).collect();
    let mut stay = vec![true; parts.len() - 1];
    let build = |stay: &[bool]| {
        let types = stay.iter().map(|s| if *s { "int" } else { "number" }).chain([""]);
        parts.iter().zip(types).flat_map(|(part, ty)| [*part, ty]).collect::<String>()
    };
    let mut todo = vec![(0, stay.len())];
    while let Some((from, to)) = todo.pop() {
        if from == to {
            continue;
        }
        stay[from..to].fill(false);
        if works(&build(&stay)) {
            continue;
        }
        stay[from..to].fill(true);
        if to - from > 1 {
            let middle = from + (to - from) / 2;
            todo.extend([(from, middle), (middle, to)]);
        }
    }
    (build(&stay), stay.contains(&true))
}

/// Stops a value that is not a whole number at the border.
fn guard(prog: &Program, index: usize) -> Option<String> {
    let f = &prog.funcs[index];
    // The length of a list is whole anyway.
    let length = |name: &str| f.lists.iter().any(|l| crate::ast::in_source(&f.vars[l.length].name) == name);
    let ints: Vec<_> = prog.int_params(index).into_iter().filter(|n| !length(n)).collect();
    let mut all: Vec<String> = vec![];
    if !ints.is_empty() {
        all.push(format!("isInt({})", ints.join(", ")));
    }
    let relevant = prog.relevant_params(index);
    for (&p, _) in f.params.iter().zip(relevant).filter(|&(&p, relevant)| relevant && f.vars[p].ty == Ty::Int) {
        // The outermost comes last there, and first in the condition.
        let around: Vec<_> = f.maybes.iter().rev().filter(|m| m.values.contains(&p)).collect();
        if !around.is_empty() {
            let missing: Vec<_> = around.iter().map(|m| presence(f, m, "===")).collect();
            all.push(format!("{} || isInt({})", missing.join(" || "), crate::ast::in_source(&f.vars[p].name).replace('!', "")));
        }
    }
    (!all.is_empty()).then(|| format!("requires({});", all.join(", ")))
}

type Skipped = Vec<(String, String)>;

/// The source with every name imported and a placeholder in the functions to
/// work on, those functions, and the ones that cannot be handled. With `types`,
/// fields of object types are converted as well.
fn prepare(
    src: &str,
    outline: &front::Outline,
    library: &str,
    wanted: &dyn Fn(&front::Shape) -> bool,
    types: bool,
    files: &Files,
) -> Result<(String, Vec<String>, Skipped), Vec<Diag>> {
    let (mut open, mut skipped) = (vec![], vec![]);
    let import = import_text(src, outline, library, &|_| true);
    let mut edits: Vec<(Span, String)> = vec![];
    if let Some(text) = &import {
        let at = import_place(src, outline).0;
        edits.push((Span::new(at, at), text.clone()));
    }
    for f in outline.functions.iter().filter(|f| !f.contracted && wanted(f)) {
        let fraction = outline.traces.of_call(&f.name).filter(|_| !f.numbers.is_empty());
        if let Some(t @ Trace { file, value }) = fraction {
            skipped.push((f.name.clone(), format!("{file} calls it with {value}, {}", t.certainty())));
            continue;
        }
        open.push(f.name.clone());
        edits.push((Span::new(f.body_start, f.body_start), PLACEHOLDER.into()));
        edits.extend(f.numbers.iter().map(|n| (*n, CONVERTED.into())));
    }
    if types {
        edits.extend(outline.type_numbers.iter().map(|n| (*n, CONVERTED_TYPE.into())));
    }
    let mut work = edited(src, edits);
    settle(&mut work, &mut open, &mut skipped, files)?;
    for (name, why) in skipped.iter_mut().filter(|s| s.1.starts_with("`number` may be fractional")) {
        if let Some(Trace { file, value }) = outline.traces.of_call(name) {
            why.push_str(&format!("; {file} calls it with {value}"));
        } else if let Some(field) = why.split("the field `").nth(1).and_then(|w| w.split('`').next())
            && let Some(Trace { file, value }) = outline.traces.of_field(field)
        {
            let text = format!("; {file} sets `{field}` to {value}");
            why.push_str(&text);
        }
    }
    Ok((work, open, skipped))
}

/// A file where functions without a contract can be looked at as well.
pub(crate) struct Opened {
    pub source: String,
    /// All functions with a name, in their order.
    pub names: Vec<String>,
    /// Those where `number` was taken for a whole number.
    pub converted: Vec<String>,
    pub skipped: Vec<(String, String)>,
}

pub(crate) fn opened(src: &str, path: &Path) -> Result<Opened, Vec<Diag>> {
    opened_in(src, path, &Files::around(path))
}

/// The same, where other files may have other texts than on the disk.
pub(crate) fn opened_in(src: &str, path: &Path, files: &Files) -> Result<Opened, Vec<Diag>> {
    let outline = front::outline(src)?;
    let library = outline.runtime.as_ref().map_or(library_for(path), |r| &r.0).to_string();
    let (mut open, mut skipped) = (vec![], vec![]);
    let mut edits: Vec<(Span, String)> = vec![];
    if let Some(text) = import_text(src, &outline, &library, &|_| true) {
        let at = import_place(src, &outline).0;
        edits.push((Span::new(at, at), text));
    }
    let numbers = front::numbers(src);
    // `n => n + 1` gets braces, where a contract would go.
    let fraction = |name: &str| {
        let Trace { file, value } = outline.traces.of_call(name)?;
        Some((name.to_string(), format!("{file} calls it with {value}, and fractions are not supported")))
    };
    for (name, span, value) in &outline.values {
        if let Some(why) = fraction(name).filter(|_| numbers.iter().any(|n| span.contains_inclusive(*n))) {
            skipped.push(why);
            continue;
        }
        open.push(name.clone());
        edits.push((Span::new(value.start, value.start), format!("{{{PLACEHOLDER}return (")));
        edits.push((Span::new(value.end, value.end), ");}".into()));
    }
    for f in &outline.functions {
        if let Some(why) = fraction(&f.name).filter(|_| !f.numbers.is_empty()) {
            skipped.push(why);
        } else if !f.contracted {
            open.push(f.name.clone());
            edits.push((Span::new(f.body_start, f.body_start), PLACEHOLDER.into()));
        }
    }
    edits.extend(numbers.iter().map(|n| (*n, CONVERTED.into())));
    let mut source = edited(src, edits);
    settle(&mut source, &mut open, &mut skipped, files)?;
    // In the function itself, or in a type that it may use.
    let mut all: Vec<(String, Span)> = outline.functions.iter().map(|f| (f.name.clone(), f.span)).collect();
    all.extend(outline.values.iter().map(|v| (v.0.clone(), v.1)));
    all.sort_by_key(|f| f.1.start);
    let whole = |f: Span| numbers.iter().any(|n| f.contains_inclusive(*n) || !all.iter().any(|g| g.1.contains_inclusive(*n)));
    Ok(Opened {
        source,
        converted: all.iter().filter(|f| whole(f.1)).map(|f| f.0.clone()).collect(),
        names: all.into_iter().map(|f| f.0).collect(),
        skipped,
    })
}

/// Where missing names are imported, and the text around them.
fn import_place(src: &str, o: &front::Outline) -> (u32, &'static str, &'static str) {
    if let Some(start) = o.import
        && let Some(brace) = src[start as usize..].find('{')
    {
        return (start + brace as u32 + 1, " ", ",");
    }
    if let Some((_, end)) = o.runtime {
        // Only types are imported so far, and functions cannot join those.
        let line = src[end as usize..].find('\n').map_or(src.len() as u32, |i| end + i as u32);
        return (line, "\nimport { ", "");
    }
    (o.top.0, "import { ", if o.top.1 { "\n" } else { "\n\n" })
}

/// The text that imports the names that are used and missing, if any.
fn import_text(
    src: &str,
    o: &front::Outline,
    library: &str,
    used: &dyn Fn(&str) -> bool,
) -> Option<String> {
    let names: Vec<&str> = NAMES
        .into_iter()
        .filter(|(n, _)| !o.names.iter().any(|m| m == n) && used(n))
        .map(|(_, text)| text)
        .collect();
    if names.is_empty() {
        return None;
    }
    let (_, before, after) = import_place(src, o);
    let from = if o.import.is_some() {
        String::new()
    } else {
        format!(" }} from \"{}\";", o.runtime.as_ref().map_or(library, |r| &r.0))
    };
    Some(format!("{before}{}{from}{after}", names.join(", ")))
}

/// Gives up on functions that cannot be verified until the rest can.
fn settle(
    work: &mut String,
    open: &mut Vec<String>,
    skipped: &mut Skipped,
    files: &Files,
) -> Result<Option<Program>, Vec<Diag>> {
    loop {
        let diags = match front::parse_at(work, files) {
            Ok(p) => return Ok((!open.is_empty()).then_some(p)),
            Err(d) => d,
        };
        let outline = front::outline(work)?;
        let hit = diags.iter().find_map(|d| {
            let f = outline.functions.iter().find(|f| {
                f.span.contains_inclusive(d.span) || f.name_span == d.span
            })?;
            open.contains(&f.name).then(|| (f.name.clone(), d.msg.clone()))
        });
        let Some((name, why)) = hit else { return Err(diags) };
        *work = give_up(work, &name);
        open.retain(|n| *n != name);
        skipped.push((name, why));
    }
}

/// Puts a function back as it was.
fn give_up(work: &str, name: &str) -> String {
    in_function(work, name, |f| f.replacen(PLACEHOLDER, "", 1).replace(CONVERTED, "number"))
}

fn in_function(work: &str, name: &str, change: impl Fn(&str) -> String) -> String {
    let outline = front::outline(work).expect("only contracts were added");
    let f = outline.functions.iter().find(|f| f.name == name).expect("is in the file");
    let (a, b) = (f.span.start as usize, f.span.end as usize);
    format!("{}{}{}", &work[..a], change(&work[a..b]), &work[b..])
}

fn replace_placeholder(work: &str, name: &str, text: &str) -> String {
    in_function(work, name, |f| f.replacen(PLACEHOLDER, text, 1))
}

enum Failure {
    /// It cannot fail, and there is no simple fact about its result.
    NothingToSay,
    Other(&'static str),
}

impl Failure {
    fn text(&self) -> &'static str {
        match self {
            Failure::NothingToSay => "it cannot fail, and nothing simple can be said about its result",
            Failure::Other(why) => why,
        }
    }
}

/// The source with a proved contract for one function, and the lines of it.
/// `throws` says whether it may say when it throws.
fn contract(work: &str, prog: &Program, index: usize, throws: bool, smt: &mut Smt) -> Result<(String, Vec<String>), Failure> {
    // One that is there for what cannot happen needs nothing.
    let throws = throws
        && vc::generate(prog, index)
            .obligations
            .iter()
            .any(|o| o.fail == Fail::Throw && smt.check(&o.query, smt::QUICK) != Answer::Unsat);
    for conditions in if throws { thrown(prog, index) } else { vec![] } {
        let mut p = prog.clone();
        p.funcs[index].throws = conditions;
        if let Ok(done) = contract_for(work, &p, index, smt) {
            return Ok(done);
        }
    }
    contract_for(work, prog, index, smt)
}

/// What could be the condition for its `throw`s, the shorter form first. It is
/// only written if it is proved to be the exact one.
fn thrown(prog: &Program, index: usize) -> Vec<Vec<Expr>> {
    let f = &prog.funcs[index];
    let paths: Vec<Vec<Expr>> = needs(prog, index).into_iter().filter(|n| n.fail == Fail::Throw).map(|n| n.guard).collect();
    if paths.is_empty() || paths.iter().any(Vec::is_empty) {
        return vec![];
    }
    let all = |of: &dyn Fn(&Vec<Expr>) -> Expr| {
        let mut out: Vec<Expr> = vec![];
        for e in paths.iter().map(of) {
            if !out.iter().any(|o| show(f, o) == show(f, &e)) {
                out.push(e);
            }
        }
        out
    };
    let and = |a: Expr, b: Expr| Expr { span: a.span, kind: Kind::And(Box::new(a), Box::new(b)), ty: Ty::Bool };
    let last = all(&|p| p.last().expect("not empty").clone());
    let whole = all(&|p| p.iter().cloned().reduce(and).expect("not empty"));
    vec![last, whole]
}

fn contract_for(work: &str, prog: &Program, index: usize, smt: &mut Smt) -> Result<(String, Vec<String>), Failure> {
    let name = &prog.funcs[index].name;
    let deadline = Instant::now() + BUDGET;
    let requires = requires(prog, index, deadline, smt)?;
    let mut trial = prog.clone();
    // What the types of the parameters say stays true.
    trial.funcs[index].requires.extend(requires.iter().cloned());

    let f = &prog.funcs[index];
    let mut lines: Vec<String> =
        requires.iter().map(|r| format!("requires({});", show(f, r))).collect();
    if !f.throws.is_empty() {
        lines.push(format!("throws({});", f.throws.iter().map(|t| show(f, t)).collect::<Vec<_>>().join(", ")));
    }
    let before = lines.len();
    // Facts about the result may need invariants, which are found again below.
    let strong = suggest::with_strongest(&trial, index, smt);
    let drafts = drafts(&strong, index, deadline, smt);
    for keep in [drafts.len(), 0] {
        lines.truncate(before);
        lines.extend(drafts[..keep].iter().cloned());
        if lines.is_empty() {
            break;
        }
        let text: String = lines.iter().map(|l| format!("\n  {l}")).collect();
        let new = replace_placeholder(work, name, &format!("{text}\n"));
        let p = match prog.parse_again(&new) {
            Ok(p) => p,
            // Not every `throw` can be one that is meant to run.
            Err(_) if !f.throws.is_empty() => return Err(Failure::NothingToSay),
            Err(d) => panic!("the contract uses parameters only: {d:?}"),
        };
        if verify::holds(&p, index, smt) {
            return Ok((new, lines));
        }
        let edits = suggest::suggest(&new, &p, index, smt);
        if !edits.is_empty() {
            lines.extend(edits.iter().map(|e| e.text.trim().to_string()));
            return Ok((suggest::apply(&new, &edits), lines));
        }
    }
    Err(if requires.is_empty() && verify::holds(prog, index, smt) {
        Failure::NothingToSay
    } else {
        Failure::Other("a loop needs an invariant that was not found")
    })
}

/// Conditions on the parameters without which the function can fail.
fn requires(
    prog: &Program,
    index: usize,
    deadline: Instant,
    smt: &mut Smt,
) -> Result<Vec<Expr>, Failure> {
    let with = |requires: &[Expr]| {
        let mut p = prog.clone();
        p.funcs[index].requires.extend(requires.iter().cloned());
        p
    };
    let samples = interp::samples(prog, index, 300);
    // Seeing a step fail is much cheaper than having the solver find out.
    let needs = needs(prog, index);
    let place = |fail: Fail, span: Span| needs.iter().position(|n| n.fail == fail && n.span == span);
    // The first step that fails: conditions for later ones may build on it.
    let failing = |p: &Program| {
        samples
            .iter()
            .filter_map(|a| match interp::run(p, index, a, QUICK) {
                Err(Stop::Fail(fail, span)) => Some((fail, span)),
                _ => None,
            })
            .min_by_key(|&(fail, span)| place(fail, span).unwrap_or(usize::MAX))
    };
    let fine = |requires: &[Expr], smt: &mut Smt| {
        let p = with(requires);
        // Loops may be fine as they are and only lack invariants.
        failing(&p).is_none()
            && Instant::now() < deadline
            && verify::holds(&suggest::with_strongest(&p, index, smt), index, smt)
    };
    if fine(&[], smt) {
        return Ok(vec![]);
    }
    let working: Vec<Vec<Value>> = interp::samples(prog, index, 1000)
        .into_iter()
        .filter(|a| matches!(interp::run(prog, index, a, QUICK), Ok(_) | Err(Stop::Thrown)))
        .collect();
    let mut found: Vec<Expr> = vec![];
    // Where each condition comes from, to keep them in the order of the steps.
    let mut order: Vec<usize> = vec![];
    // A condition can make a later step safe, so look again after each one.
    let mut unknown = None;
    'search: loop {
        let p = with(&found);
        let seen = failing(&p);
        let p = if seen.is_some() { p } else { suggest::with_strongest(&p, index, smt) };
        for o in vc::generate(&p, index).obligations {
            if Instant::now() > deadline {
                return Err(Failure::Other("finding its conditions takes too long"));
            }
            let fails = match seen {
                Some(s) => s == (o.fail, o.span),
                None => smt.check(&o.query, smt::CANDIDATE) != Answer::Unsat,
            };
            if !fails {
                continue;
            }
            let at_step = |n: &Need| n.fail == o.fail && n.span == o.span;
            for (at, need) in needs.iter().enumerate().filter(|(_, n)| at_step(n)) {
                let Some(c) = choose(prog, need, &working, |c| with(std::slice::from_ref(c)), index) else {
                    continue;
                };
                let text = show(&prog.funcs[index], &c);
                if !found.iter().any(|f| show(&prog.funcs[index], f) == text) {
                    let i = order.partition_point(|&o| o <= at);
                    order.insert(i, at);
                    found.insert(i, c);
                    continue 'search;
                }
            }
            unknown.get_or_insert(o.fail);
        }
        break;
    }
    if !fine(&found, smt) {
        return Err(Failure::Other(match unknown {
            Some(Fail::MissingReturn) => "a path ends without returning a value",
            Some(Fail::Overflow) => "a computed value can leave the safe range, and no condition on the parameters was found that prevents it",
            _ => "it can fail, and no condition on the parameters was found that prevents it",
        }));
    }
    let mut i = 0;
    while i < found.len() {
        let removed = found.remove(i);
        if !fine(&found, smt) {
            found.insert(i, removed);
            i += 1;
        }
    }
    Ok(found)
}

/// The shorter form, unless it would forbid calls that work today. The longer
/// one can do that too, when a step is only reached under unknown conditions.
fn choose(
    prog: &Program,
    need: &Need,
    working: &[Vec<Value>],
    with: impl Fn(&Expr) -> Program,
    index: usize,
) -> Option<Expr> {
    // With no working call to look at, nothing speaks for the shorter form.
    let f = &prog.funcs[index];
    // A field that only some types of a union have cannot be read without asking.
    let reads_union = |e: &Expr| {
        let mut found = false;
        e.walk(&mut |e| found |= matches!(e.kind, Kind::Var(v) if f.maybe(v).is_some_and(|m| m.kinds.is_some())));
        found
    };
    let plain = need.plain().filter(|e| !working.is_empty() && !reads_union(e));
    [plain, need.guarded()].into_iter().flatten().find(|c| {
        let p = with(c);
        let forbidden = |a: &Vec<Value>| interp::run(&p, index, a, QUICK) == Err(Stop::Precondition);
        // The same calls with extreme values where the condition looks at them.
        let mut places = vec![];
        c.walk(&mut |e| {
            if let Kind::Var(v) = e.kind
                && f.vars[v].ty == Ty::Int
                && !f.lists.iter().any(|l| l.length == v)
            {
                places.extend(f.params.iter().position(|p| *p == v));
            }
        });
        let max = MAX_SAFE as Value;
        let extreme = working.iter().take(60).flat_map(|a| [0, max, -max].map(|x| {
            let mut a = a.clone();
            places.iter().for_each(|&i| a[i] = x);
            a
        }));
        let works = |a: &Vec<Value>| matches!(interp::run(prog, index, a, QUICK), Ok(_) | Err(Stop::Thrown));
        !working.iter().any(forbidden) && !extreme.into_iter().any(|a| forbidden(&a) && works(&a))
    })
}

#[derive(Clone, Copy)]
enum Operand {
    Const(i64),
    Param(usize),
}

/// Simple facts about the result that hold for every allowed call, strongest
/// first and without those that follow from the others.
fn drafts(prog: &Program, index: usize, deadline: Instant, smt: &mut Smt) -> Vec<String> {
    let f = &prog.funcs[index];
    let seen: Vec<(Vec<Value>, Value)> = interp::samples(prog, index, 500)
        .into_iter()
        .filter_map(|a| interp::run(prog, index, &a, QUICK).ok().map(|r| (a, r[0])))
        .collect();
    if f.plain_result() != Some(Ty::Int) || seen.is_empty() {
        return vec![];
    }
    let relevant = prog.relevant_params(index);
    let mut operands: Vec<Operand> = (0..f.params.len())
        .filter(|&i| relevant[i] && f.vars[f.params[i]].ty == Ty::Int)
        .map(Operand::Param)
        .collect();
    operands.push(Operand::Const(0));
    let mut constants = vec![];
    walk_stmts(&f.body, &mut |e| {
        if let Kind::Int(n) = e.kind
            && n != 0
            && !constants.contains(&n)
        {
            constants.push(n);
        }
    });
    operands.extend(constants.into_iter().take(6).map(Operand::Const));

    // The result as an extra parameter, to see what follows from what.
    let mut about = f.clone();
    about.throws.clear();
    let result = about.vars.len();
    about.vars.push(Var { name: String::new(), ty: Ty::Int });
    let fact = |op: Cmp, x: Operand| {
        let span = Span::default();
        let int = |kind| Box::new(Expr { kind, ty: Ty::Int, span });
        let x = int(match x {
            Operand::Const(n) => Kind::Int(n),
            Operand::Param(i) => Kind::Var(f.params[i]),
        });
        Expr { kind: Kind::Cmp(op, int(Kind::Var(result)), x), ty: Ty::Bool, span }
    };
    let mut expects = f.expects.clone();
    expects.values.extend(expects.result.clone().map(|r| (result, r.0)));
    let mut kept: Vec<(Cmp, Operand)> = vec![];
    for op in [Cmp::Eq, Cmp::Gt, Cmp::Lt, Cmp::Ge, Cmp::Le] {
        for &x in &operands {
            let ok = seen.iter().all(|(args, r)| {
                let x = match x {
                    Operand::Const(n) => n as Value,
                    Operand::Param(i) => args[i],
                };
                op.holds(*r, x)
            });
            let refused = matches!(&fact(op, x).kind, Kind::Cmp(Cmp::Eq, a, b) if expects.apart(a, b));
            if !ok || refused || Instant::now() > deadline {
                continue;
            }
            let mut p = prog.clone();
            p.funcs[index].vars = about.vars.clone();
            p.funcs[index].ensures = vec![Ensures { draft: true, result: vec![result], pred: fact(op, x) }];
            let proved = vc::generate(&p, index)
                .obligations
                .iter()
                .filter(|o| o.fail == Fail::Ensures(0))
                .all(|o| smt.check(&o.query, smt::QUICK) == Answer::Unsat);
            if proved && !follows(prog, &about, result, &kept, (op, x), &fact, smt) {
                kept.push((op, x));
            }
        }
    }
    // A weaker fact may have come before the one it follows from.
    let mut i = 0;
    while i < kept.len() {
        let fact_i = kept.remove(i);
        if !follows(prog, &about, result, &kept, fact_i, &fact, smt) {
            kept.insert(i, fact_i);
            i += 1;
        }
    }
    kept.truncate(MAX_DRAFTS);
    let taken = |n: &str| f.objects.iter().any(|o| o == n) || f.params.iter().any(|&p| f.vars[p].name == n);
    let names = ["r", "result", "returned"].map(String::from).into_iter();
    let r = names.chain((1..).map(|i| format!("r{i}"))).find(|n| !taken(n)).expect("there is no end of names");
    kept.iter()
        .map(|(op, x)| {
            let x = match x {
                Operand::Const(n) => n.to_string(),
                Operand::Param(i) => crate::ast::in_source(&f.vars[f.params[*i]].name),
            };
            format!("draft({r} => {r} {} {x});", op.text())
        })
        .collect()
}

fn follows(
    prog: &Program,
    about: &Func,
    result: VarId,
    kept: &[(Cmp, Operand)],
    new: (Cmp, Operand),
    fact: &dyn Fn(Cmp, Operand) -> Expr,
    smt: &mut Smt,
) -> bool {
    let mut f = about.clone();
    f.params.push(result);
    f.requires.extend(kept.iter().map(|&(op, x)| fact(op, x)));
    let span = Span::default();
    f.body = vec![Stmt::Return(vec![Expr { kind: Kind::Var(result), ty: Ty::Int, span }], span)];
    // The fact is about the parameter, so the result needs a variable of its own.
    f.vars.push(Var { name: String::new(), ty: Ty::Int });
    let unused = f.vars.len() - 1;
    f.ensures = vec![Ensures { draft: false, result: vec![unused], pred: fact(new.0, new.1) }];
    let p = Program { funcs: vec![f], texts: prog.texts.clone(), ..Program::default() };
    verify::holds(&p, 0, smt)
}
