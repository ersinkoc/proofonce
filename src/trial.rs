//! Runs two versions of a function that cannot be proved, with many arguments. The
//! modules of the user are never loaded: only the function and what it needs is cut out,
//! and only if that cannot reach anything outside of the language.

use crate::changed::{Before, Name, Outline, Piece, Pieces, Project, Stems, Taken, Wrapped, follow, those};
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{ContentEq, GetSpan, SourceType, Span};
use oxc_syntax::scope::ScopeFlags;
use serde_json::{Value, json};
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant};

mod examples;
mod jsx;
mod sessions;

/// What came out of the runs.
#[derive(Clone, Debug)]
pub enum Trial {
    /// One input, and what both versions do with it.
    /// `outside` is what was not called, but only written down.
    Different { input: String, before: String, now: String, differ: u64, runs: u64, outside: Vec<String> },
    /// No difference, which is no proof. `threw` of the runs only threw.
    /// `draws` are the components of the project that it uses, which were not run, and
    /// the classes of which it gives objects.
    /// `shared` if there was one, but none that comes from this part of a class alone.
    /// `from` are the parts of the class that explain that one.
    /// `left` are other parts of the class that could not be run.
    /// `example` shows the shared one.
    Alike { runs: u64, threw: u64, constant: bool, draws: Vec<Drawn>, outside: Vec<String>, shared: bool, from: Vec<String>, left: Vec<String>, example: Option<Example> },
    /// The class does something else now, but it is not known which part of it makes that.
    Unclaimed { why: String, example: Example },
    Not(String),
}

/// What is called, and what comes of that before and now.
#[derive(Clone, Debug)]
pub struct Example {
    pub input: String,
    pub before: String,
    pub now: String,
}

const TOGETHER: &str = "something is different, but only together with others that have changed as well";

/// Whether this says that a difference was seen, but not which part of a class makes it.
pub fn is_seen(why: &str) -> bool {
    ["something is different, but only together with", "it differs only after calls of"].iter().any(|s| why.starts_with(s))
}

/// The language itself, without anything that can reach out of it.
const KNOWN: [&str; 54] = [
    "Array", "ArrayBuffer", "BigInt", "Boolean", "DataView", "Date", "Error", "EvalError", "Float32Array", "Float64Array", "Infinity", "Int16Array", "Int32Array", "Int8Array", "Intl", "JSON", "Map",
    "Math", "NaN", "Number", "Object", "Promise", "Proxy", "RangeError", "ReferenceError", "Reflect", "RegExp", "Set", "String", "Symbol", "SyntaxError", "TypeError", "URIError", "Uint16Array", "Uint32Array",
    "Uint8Array", "Uint8ClampedArray", "WeakMap", "WeakSet", "arguments", "console", "decodeURI", "decodeURIComponent", "encodeURI", "encodeURIComponent", "isFinite", "isNaN", "parseFloat", "parseInt", "undefined",
    "AggregateError", "BigInt64Array", "BigUint64Array", "Iterator",
];
/// Hooks of React, and what stands for them.
const HOOKS: [(&str, &str); 12] = [
    ("createContext", "react.createContext"), ("useContext", "react.useContext"), ("useImperativeHandle", "react.useImperativeHandle"),
    ("useState", "react.useState"), ("useReducer", "react.useReducer"), ("useRef", "react.useRef"), ("useMemo", "react.useMemo"), ("useCallback", "react.useCallback"),
    ("useId", "react.useId"), ("useEffect", "react.useEffect"), ("useLayoutEffect", "react.useLayoutEffect"), ("useDebugValue", "react.useDebugValue"),
];
/// Names of the browser and of Node that are asked for something. They are never called:
/// what they are asked is written down.
const PLATFORM: [&str; 10] = [
    "fetch", "requestIdleCallback", "cancelIdleCallback",
    "document", "window", "history", "location", "navigator", "alert", "indexedDB",
];
/// Something stands for these that does what they do, as far as it is known.
const BROWSER: [(&str, &str); 5] = [
    ("localStorage", "browser.localStorage"), ("sessionStorage", "browser.sessionStorage"), ("performance", "browser.performance"), ("crypto", "browser.crypto"),
    ("URLSearchParams", "browser.URLSearchParams"),
];
/// What says where a page is and goes somewhere else, by package. It is written again in
/// `inside.js`, with an address of its own for each run.
const ROUTERS: [(&[&str], &[(&str, &str)]); 2] = [
    (&["react-router-dom", "react-router"], &[
        ("useLocation", "router.useLocation"), ("useNavigate", "router.useNavigate"), ("useParams", "router.useParams"), ("useSearchParams", "router.useSearchParams"),
        ("createSearchParams", "browser.createSearchParams"),
    ]),
    (&["next/navigation"], &[("usePathname", "router.usePathname"), ("useRouter", "router.useRouter"), ("useParams", "router.useEncodedParams"), ("useSearchParams", "router.useReadonlySearchParams")]),
];
/// Files that are no code, and give the address where they are.
const ASSETS: [&str; 16] = ["png", "jpg", "jpeg", "gif", "webp", "avif", "svg", "ico", "bmp", "mp4", "webm", "mp3", "wav", "ogg", "woff2", "pdf"];
const STYLES: [&str; 4] = [".module.css", ".module.scss", ".module.sass", ".module.less"];
/// These are run with a clock of their own.
const TIMERS: [&str; 9] = ["requestAnimationFrame", "cancelAnimationFrame", "setTimeout", "clearTimeout", "setInterval", "clearInterval", "setImmediate", "clearImmediate", "queueMicrotask"];
/// How much of a type is looked at.
const STEPS: u32 = 4000;
/// How many parts the description of a type may have.
const PARTS: usize = 5_000;
const COMFORT: usize = 1_500;
/// How long the name of a type may be with all that is given to it.
const NAME: usize = 2_000;
/// How often a type may be inside of itself, and how deep objects are: less if it is too large then.
const NESTED: [(usize, u32); 6] = [(2, 30), (1, 30), (1, 12), (1, 7), (1, 4), (1, 2)];
const LARGE: &str = "the type of a parameter is too large";
const PATIENCE: Duration = Duration::from_secs(120);

type Why = String;

/// All files at one time.
struct View<'a> {
    files: Vec<File<'a>>,
    stems: Rc<Stems>,
    alloc: &'a Allocator,
    /// Constants that code of another file does something with when that is loaded.
    shared: Rc<OnceCell<HashSet<Name>>>,
    /// The same for what gets a new field there.
    set: Rc<OnceCell<HashSet<Name>>>,
}

#[derive(Clone)]
struct File<'a> {
    path: PathBuf,
    /// `None` if there was no such file.
    text: Option<&'a str>,
    test: bool,
    parsed: Rc<OnceCell<Option<Parsed<'a>>>>,
    /// What it has if it is a test.
    examples: Rc<OnceCell<Vec<examples::Group>>>,
}

struct Parsed<'a> {
    pieces: Pieces<'a, 'a>,
    /// Names that get another value somewhere.
    assigned: HashSet<String>,
}

/// What is needed from one file, and what it takes from others under which name.
#[derive(Default, Clone)]
struct Needed {
    names: BTreeSet<String>,
    links: BTreeMap<String, Name>,
    /// Names from packages, and what stands for them.
    models: BTreeMap<String, &'static str>,
    /// Names from outside that are only called: the package, the name there, and whether
    /// nothing uses what they give.
    outside: BTreeMap<String, (String, String, bool)>,
    /// Whether the function that is compared is also used by itself or by its helpers.
    again: bool,
    /// Components from packages that are not drawn here but handed on, as in `{ icon: Zap }`.
    values: BTreeMap<String, BTreeSet<String>>,
    /// Values of packages that are only handed to components, as in `style={dark}`.
    things: BTreeSet<String>,
    /// Files that are no code: where they are, and which classes are read from them by name.
    files: BTreeMap<String, (String, BTreeSet<String>)>,
    /// Names that nothing can stand for, and why. A run that comes to one of them ends there.
    far: BTreeMap<String, Why>,
    /// Whether it sets timers.
    timers: bool,
}

/// Small functions of packages that put the names of classes together. What they do is
/// written again in `inside.js`; the packages themselves are never loaded.
const MODELS: [(&str, &str, &str); 9] = [
    ("clsx", "clsx", "clsx"),
    ("clsx", "default", "clsx"),
    ("clsx/lite", "clsx", "lite"),
    ("clsx/lite", "default", "lite"),
    ("classnames", "default", "clsx"),
    ("tailwind-merge", "twMerge", "merge"),
    ("tailwind-merge", "twJoin", "join"),
    ("class-variance-authority", "cva", "cva"),
    ("class-variance-authority", "cx", "clsx"),
];

struct Cut {
    code: String,
    literals: Vec<Value>,
    large: Vec<Value>,
    fields: Vec<String>,
    tags: Tags,
    /// The classes of the project that it uses.
    classes: BTreeSet<Name>,
    /// What it asks from outside, by name.
    outside: BTreeSet<String>,
    /// Whether timers go off in it.
    timers: bool,
    /// Whether something stays from one call to the next, as a counter of the file does.
    stays: bool,
    /// The contexts of React that it makes, by the name of their variable.
    contexts: BTreeSet<Name>,
    /// The CSS modules that it takes classes from, and which of them it reads by name.
    styles: BTreeMap<String, BTreeSet<String>>,
    /// Where its pictures are, with `?` before those that some configuration has to find.
    pictures: BTreeSet<String>,
    /// Its regular expressions.
    patterns: BTreeSet<String>,
}

/// A component in some code.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Component {
    called: String,
    /// Where it comes from.
    from: String,
    /// What it is in the project, and whether only a part of that is used.
    own: Option<Drawn>,
}

type Tags = BTreeSet<Component>;

/// A component of the project that was not run. `true` if a part of it is used, as in
/// `Menu.Row`.
pub type Drawn = (Name, bool);

impl<'a> View<'a> {
    fn new(p: &'a Project, old: bool, alloc: &'a Allocator) -> View<'a> {
        let files: Vec<_> = p
            .files
            .iter()
            .map(|f| {
                let (path, text) = match &f.before {
                    Before::Was(path, text) if old => (path, Some(text.as_str())),
                    Before::New if old => (&f.path, None),
                    _ => (&f.path, Some(f.text.as_str())),
                };
                File { path: path.clone(), text, test: f.test, parsed: Rc::default(), examples: Rc::default() }
            })
            .collect();
        let stems = Stems::new(files.iter().enumerate().filter(|f| f.1.text.is_some()).map(|(i, f)| (i, f.path.as_path())));
        View { files, stems: Rc::new(stems), alloc, shared: Rc::default(), set: Rc::default() }
    }

    fn at(&self, i: usize) -> Option<&Parsed<'a>> {
        self.files[i].parsed.get_or_init(|| {
            let kind = SourceType::from_path(&self.files[i].path).unwrap_or(SourceType::ts());
            let ret = Parser::new(self.alloc, self.files[i].text?, kind).parse();
            if ret.panicked || !ret.errors.is_empty() {
                return None;
            }
            let program: &'a Program<'a> = self.alloc.alloc(ret.program);
            let mut assigned = Assigned(HashSet::new());
            assigned.visit_program(program);
            Some(Parsed { pieces: Pieces::of(program), assigned: assigned.0 })
        }).as_ref()
    }

    /// Texts and numbers that tests use together with this function, or else with
    /// something else of its file.
    fn examples(&self, at: usize, name: &str, member: Option<&str>) -> Vec<Value> {
        let about = |names: &[&str]| {
            let tests = self.files.iter().filter(|f| f.test).filter_map(|f| Some((f, f.text.filter(|t| names.iter().any(|n| t.contains(n)))?)));
            // Tests call both by one name.
            let member = member.map(|m| m.strip_prefix("static ").unwrap_or(m));
            examples::about(names, member, tests.flat_map(|(f, text)| f.examples.get_or_init(|| examples::of(&f.path, text))))
        };
        let own = about(&[name]);
        match (own.is_empty(), self.at(at)) {
            (true, Some(p)) => about(&p.pieces.named.iter().map(|n| n.0.as_ref()).collect::<Vec<&str>>()),
            _ => own,
        }
    }

    fn outline(&self, i: usize) -> Option<&Outline> {
        self.at(i).map(|p| &p.pieces.outline)
    }

    fn named(&self, at: usize, name: &str) -> Option<&Vec<Piece<'a, 'a>>> {
        self.at(at)?.pieces.named.iter().find(|n| n.0 == name).map(|n| &n.1)
    }

    /// What it throws, if nothing is in its body but one `throw` of an error of the language with
    /// a text that is written there, as for what a class leaves to those below it.
    fn only_throws(&self, at: usize, name: &str, member: Option<&str>) -> Option<&Expression<'a>> {
        let bodies: Vec<&FunctionBody<'a>> = match member {
            Some(m) => those(self.class(at, name)?, m).into_iter().map(|e| if let ClassElement::MethodDefinition(m) = e { Some(&m.value.body) } else { None }).collect::<Option<Vec<_>>>()?,
            None => self.named(at, name)?.iter().map(|p| if let Piece::Function(f) = p { Some(&f.body) } else { None }).collect::<Option<Vec<_>>>()?,
        }.into_iter().filter_map(|b| b.as_deref()).collect();
        let [FunctionBody { statements, .. }] = bodies[..] else { return None };
        let [Statement::ThrowStatement(t)] = &statements[..] else { return None };
        let plain = matches!(&t.argument, Expression::NewExpression(n)
            if matches!(&n.callee, Expression::Identifier(id) if id.name.ends_with("Error") && KNOWN.contains(&id.name.as_str()) && self.named(at, &id.name).is_none() && self.outline(at).is_some_and(|o| !o.imports.contains_key(id.name.as_str())))
                && n.arguments.iter().all(|a| a.as_expression().is_some_and(|a| a.is_literal())));
        plain.then_some(&t.argument)
    }

    /// Where a name is declared that a file imports.
    fn import(&self, by: usize, name: &str) -> Result<Name, Why> {
        let (from, taken) = self.outline(by).and_then(|o| o.imports.get(name)).ok_or_else(|| format!("it uses `{name}`"))?;
        let place = |by: usize, from: &str| self.stems.find(&self.files[by].path, from);
        let at = place(by, from).ok_or_else(|| format!("it uses `{name}` from `{from}`"))?;
        if *taken == Taken::All {
            return Err(format!("it imports all of `{from}`"));
        }
        let found = follow(at, taken, &|i| self.outline(i), &place, &mut HashSet::new());
        match &found[..] {
            [one] => Ok(one.clone()),
            _ => Err(format!("`{name}` was not found in `{from}`")),
        }
    }

    /// The package that a name is taken from, and what it is called there.
    fn package(&self, by: usize, name: &str) -> Option<(&str, &str)> {
        match self.outline(by)?.imports.get(name)? {
            (from, Taken::Name(name)) if self.stems.find(&self.files[by].path, from).is_none() && !self.perhaps_ours(from) => Some((from, name)),
            _ => None,
        }
    }

    /// The package that a name is taken from, however it is imported, and what it is called.
    fn from_outside(&self, by: usize, name: &str) -> Option<(String, String)> {
        let (from, taken) = self.outline(by)?.imports.get(name)?;
        let own = match taken {
            Taken::Name(own) => own.as_str(),
            Taken::All => "*",
        };
        (self.stems.find(&self.files[by].path, from).is_none() && !self.perhaps_ours(from)).then(|| (from.clone(), own.to_string()))
    }

    /// What stands for something of a package.
    fn model(&self, by: usize, name: &str) -> Option<&'static str> {
        let (from, own) = self.package(by, name)?;
        let routers = ROUTERS.iter().filter(|r| r.0.contains(&from)).flat_map(|r| r.1).find(|m| m.0 == own).map(|m| m.1);
        routers.or_else(|| MODELS.iter().find(|m| (m.0, m.1) == (from, own)).map(|m| m.2))
    }

    /// The file that a name stands for if that is no code, as in `import logo from "./logo.svg"`,
    /// and whether it is a CSS module.
    fn file(&self, by: usize, name: &str) -> Option<(String, bool)> {
        let (from, taken) = self.outline(by)?.imports.get(name)?;
        let styles = STYLES.iter().any(|end| from.ends_with(end));
        if !(styles || from.rsplit_once('.').is_some_and(|(_, end)| ASSETS.contains(&end))) || !(*taken == Taken::Name("default".into()) || styles && *taken == Taken::All) {
            return None;
        }
        let mut path: Vec<String> = vec![];
        if from.starts_with('.') {
            let folder = self.files[by].path.parent()?.to_string_lossy().replace('\\', "/");
            for part in folder.split('/').chain(from.split('/')) {
                match part {
                    "." | "" => {}
                    ".." => _ = path.pop(),
                    part => path.push(part.into()),
                }
            }
        }
        if path.is_empty() {
            return Some((from.clone(), styles));
        }
        // What all files have in common says nothing.
        let mut folders = self.files.iter().filter_map(|f| f.path.parent()).map(|f| f.to_string_lossy().replace('\\', "/").split('/').filter(|p| !p.is_empty() && *p != ".").map(String::from).collect::<Vec<_>>());
        let mut common = folders.next().unwrap_or_default();
        folders.for_each(|f| common.truncate(common.iter().zip(&f).take_while(|(a, b)| a == b).count()));
        Some((path[if path.starts_with(&common) { common.len() } else { 0 }..].join("/"), styles))
    }

    /// Whether a name is one of React, and which.
    fn react(&self, by: usize, name: &str) -> Option<&str> {
        match self.outline(by)?.imports.get(name)? {
            (from, Taken::Name(name)) if from == "react" => Some(name),
            _ => None,
        }
    }

    /// Whether all of React has this name, as in `import * as React` and `import React`.
    fn all_react(&self, by: usize, name: &str) -> bool {
        self.outline(by).and_then(|o| o.imports.get(name)).is_some_and(|(from, taken)| from == "react" && (*taken == Taken::All || *taken == Taken::Name("default".into())))
    }

    /// The call in `const Theme = createContext<T>(…)`.
    fn context<'x>(&self, at: usize, v: &'x VariableDeclarator<'a>) -> Option<&'x CallExpression<'a>> {
        let Expression::CallExpression(c) = v.init.as_ref()?.get_inner_expression() else { return None };
        let own = match &c.callee {
            Expression::Identifier(id) => self.react(at, &id.name) == Some("createContext"),
            Expression::StaticMemberExpression(m) => m.property.name == "createContext" && matches!(&m.object, Expression::Identifier(id) if self.all_react(at, &id.name)),
            _ => false,
        };
        own.then_some(c)
    }

    /// Whether an import that leads nowhere may still lead to a file of the project, as it
    /// does with `paths` or `baseUrl` in `tsconfig.json`.
    fn perhaps_ours(&self, from: &str) -> bool {
        if from.starts_with(['.', '/']) || from.starts_with("@/") || from.starts_with("~/") {
            return true;
        }
        let bare = from.strip_prefix(['@', '#', '~', '$']);
        let ends: Vec<String> = [Some(from), bare, bare.and_then(|f| f.split_once('/')).map(|f| f.1)].into_iter().flatten().map(|f| format!("/{}", f.trim_end_matches(".js"))).collect();
        self.files.iter().enumerate().filter(|f| f.1.text.is_some()).any(|(i, f)| {
            let path = f.path.with_extension("").to_string_lossy().replace('\\', "/");
            let path = path.strip_suffix("/index").unwrap_or(&path);
            let path = path.strip_suffix("/src").unwrap_or(path);
            // `ui/sonner.tsx` that imports `sonner` itself is made around a package.
            ends.iter().any(|e| path.ends_with(e.as_str())) && !self.outline(i).is_some_and(|o| o.imports.values().any(|(f, _)| f == from))
        })
    }

    /// What a tag is, with the names after the dots. Components are not followed, so
    /// that they need not be able to run.
    fn tag(&self, at: usize, name: &str, rest: &[&str], bound: &HashSet<String>, old: &Tags, found: &RefCell<Tags>) -> Result<jsx::Tag, Why> {
        let part = rest.first().copied();
        if bound.contains(name) {
            return Ok(jsx::Tag::Value);
        }
        if self.react(at, name) == Some("Fragment") || part == Some("Fragment") && self.all_react(at, name) {
            return Ok(jsx::Tag::Fragment);
        }
        // `Icons.Star` is `Star` if all of a file is imported.
        let (mut spent, mut local) = (false, name);
        let (called, from, own) = if self.named(at, name).is_some() {
            (name.to_string(), format!("{at} {name}"), Some((at, name.to_string())))
        } else {
            let (from, taken) = self.outline(at).and_then(|o| o.imports.get(name)).ok_or_else(|| format!("it uses `{name}`"))?;
            let taken = match part {
                Some(part) if *taken == Taken::All || self.all_react(at, name) => {
                    (spent, local) = (true, part);
                    Taken::Name(part.into())
                }
                _ => taken.clone(),
            };
            let place = |by: usize, from: &str| self.stems.find(&self.files[by].path, from);
            match (place(at, from), &taken) {
                (Some(file), _) => match &follow(file, &taken, &|i| self.outline(i), &place, &mut HashSet::new())[..] {
                    [(i, own)] => (if own == "default" { local.into() } else { own.clone() }, format!("{i} {own}"), Some((*i, own.clone()))),
                    _ => return Err(format!("`{local}` was not found in `{from}`")),
                },
                (None, _) if self.perhaps_ours(from) => return Err(format!("it uses `{local}` from `{from}`")),
                (None, Taken::Name(own)) if own != "default" => (own.clone(), format!("{from} {own}"), None),
                (None, _) => (local.into(), format!("{from} default"), None),
            }
        };
        // Whatever it is called here, it keeps the name that it had.
        let taken = |called: &str| found.borrow().iter().any(|t| t.called == called && t.from != from);
        let called = match old.iter().chain(found.borrow().iter()).find(|t| t.from == from) {
            Some(t) => t.called.clone(),
            None if !taken(&called) => called,
            // Two of the same name are told apart by what they are called here.
            None => {
                let here = if spent { format!("{name}.{local}") } else { name.to_string() };
                std::iter::successors(Some(here), |c| Some(format!("{c}_"))).find(|c| !taken(c)).unwrap_or(called)
            }
        };
        // `Menu.Row` may be anything that is put there.
        let own = own.map(|own| (own, rest.len() > spent as usize));
        found.borrow_mut().insert(Component { called: called.clone(), from, own });
        Ok(jsx::Tag::Named(called, spent))
    }

    fn shared(&self) -> &HashSet<Name> {
        self.shared.get_or_init(|| {
            let mut out = HashSet::new();
            // No program loads its tests.
            for i in (0..self.files.len()).filter(|i| !self.files[*i].test) {
                let Some(o) = self.outline(i) else { continue };
                out.extend(o.imports.keys().filter(|n| o.loose.contains(*n)).filter_map(|n| self.import(i, n).ok()));
            }
            out
        })
    }

    fn set(&self) -> &HashSet<Name> {
        self.set.get_or_init(|| {
            let all = (0..self.files.len()).filter(|i| !self.files[*i].test).filter_map(|i| Some((i, self.outline(i)?)));
            let mut out: HashSet<Name> = all.clone().flat_map(|(i, o)| o.imports.keys().filter(|n| o.set.contains(*n)).filter_map(move |n| self.import(i, n).ok())).collect();
            // Functions of other files that are called there.
            for (j, name) in all.flat_map(|(i, o)| o.imports.keys().filter(|n| o.called.contains(*n)).filter_map(move |n| self.import(i, n).ok())) {
                let Some(o) = self.outline(j) else { continue };
                out.extend(o.effects.get(&name).into_iter().flatten().filter_map(|n| if o.imports.contains_key(n) { self.import(j, n).ok() } else { Some((j, n.clone())) }));
            }
            out
        })
    }

    /// What the code of a function gives a new value while it runs, or puts something into.
    fn changed(&self, all: &BTreeMap<usize, Needed>) -> HashSet<Name> {
        let mut out = HashSet::new();
        // Whether any function here changes what it is given.
        let given = all.iter().any(|(i, needed)| needed.names.iter().filter_map(|n| self.named(*i, n)).flatten().any(|p| p.touches().given_is_changed()));
        for (i, needed) in all {
            for piece in needed.names.iter().filter_map(|n| self.named(*i, n)).flatten() {
                let (touches, used) = (piece.touches(), piece.used().names);
                // Whether there is something in it that can be changed, or in a part of it.
                let object = |(i, n): &Name, part: bool| self.named(*i, n).into_iter().flatten().any(|p| match p {
                    Piece::Variable(v) if !p.function() => v.init.as_ref().is_none_or(|e| if part { !of_literals(e) } else { !e.is_literal() && !is_format(e) }),
                    _ => false,
                });
                // What a function gives can be changed without harm, unless it is something that
                // stays, as in `store().count = 1`.
                let state = |(i, n): &Name| -> Vec<Name> {
                    let all = self.named(*i, n).into_iter().flatten().filter(|p| p.function()).flat_map(|p| p.used().names);
                    all.filter_map(|u| if self.named(*i, &u).is_some() { Some((*i, u)) } else { self.import(*i, &u).ok() }).filter(|to| object(to, false)).collect()
                };
                let gives_own = |to: &Name| {
                    let all = || self.named(to.0, &to.1).into_iter().flatten();
                    !all().any(|p| p.function()) || all().any(|p| matches!(p, Piece::Loose(_))) || !state(to).is_empty()
                };
                // What functions that are written in an object do is seen there, unless they use `this`.
                let own_functions = |(i, n): &Name| {
                    let text = |p: &Piece| self.files[*i].text.is_some_and(|t| t[p.span().start as usize..p.span().end as usize].contains("this"));
                    self.named(*i, n).is_some_and(|all| all.iter().all(|p| matches!(p, Piece::Variable(v) if matches!(v.init.as_ref().map(|e| e.get_inner_expression()), Some(Expression::ObjectExpression(_))) && !text(p))))
                };
                let own = || needed.names.iter().map(|n| (n, (*i, n.clone()))).chain(needed.links.iter().map(|(n, to)| (n, to.clone())));
                out.extend(own().filter(|(n, _)| used.contains(*n) && touches.sure.contains(*n)).flat_map(|(_, to)| state(&to)));
                out.extend(own().filter(|(n, to)| used.contains(*n) && (touches.sure.contains(*n) && gives_own(to) || given && touches.maybe.contains(*n) && object(to, false) || touches.asked.contains(*n) && object(to, false) && !own_functions(to) || given && touches.parts.contains(*n) && object(to, true))).map(|n| n.1));
            }
        }
        out
    }

    /// Whether objects of a class do the same whenever their fields are the same: their
    /// methods use nothing that is `changed`.
    fn steady(&self, at: usize, class: &str, changed: &HashSet<Name>) -> bool {
        let mut all = BTreeMap::new();
        self.need((at, class), at, class, &mut all).is_ok() && !all.iter().any(|(i, needed)| !needed.far.is_empty() || needed.names.iter().any(|n| changed.contains(&(*i, n.clone()))))
    }

    /// Collects everything that a name needs to run.
    fn need(&self, top: (usize, &str), at: usize, name: &str, all: &mut BTreeMap<usize, Needed>) -> Result<(), Why> {
        if !all.entry(at).or_default().names.insert(name.into()) {
            all.entry(at).or_default().again |= top == (at, name);
            return Ok(());
        }
        let parsed = self.at(at).ok_or("a file has a syntax error")?;
        let pieces = self.named(at, name).ok_or_else(|| format!("it uses `{name}`"))?;
        for piece in pieces {
            let mut look = Look::default();
            look.piece(piece);
            if let Some(why) = look.why {
                return Err(why.into());
            }
            let mut uses = piece.used().names;
            // What is only the name of a tag need not run.
            uses.retain(|n| !look.tags.contains(n) || look.values.contains(n));
            let mut uses: Vec<_> = uses.into_iter().collect();
            uses.sort();
            let asked = OnceCell::new();
            // `true` if nothing uses the answer, `false` if it is only passed on.
            let outside: HashSet<&str> = uses
                .iter()
                .map(String::as_str)
                .filter(|&n| !self.named(at, n).is_some_and(|p| !p.iter().all(|p| p.erased())))
                .filter(|&n| match parsed.pieces.outline.imports.contains_key(n) {
                    true => self.from_outside(at, n).is_some_and(|f| f.0 != "react" && !MODELS.iter().any(|m| m.0 == f.0) && self.model(at, n).is_none()),
                    false => PLATFORM.contains(&n),
                })
                .collect();
            let only_asked = |used: &str| asked.get_or_init(|| Asked::of(piece, top == (at, name) && !matches!(piece, Piece::Class(_)), &outside)).all(used);
            // What is needed as soon as the file is loaded has to be there.
            let mut early = Early::default();
            early.piece(piece);
            let at_once = |used: &str| match piece {
                Piece::Function(_) | Piece::Component(..) => false,
                Piece::Variable(_) | Piece::Class(_) | Piece::Loose(_) => early.names.contains(used),
                Piece::Other(_) | Piece::Value(_) => true,
            };
            for used in uses.iter().cloned() {
                let kept = (!KNOWN.contains(&used.as_str()) && !at_once(&used)).then(|| all.clone());
                let mut one = || -> Result<(), Why> {
                    let declared = self.named(at, &used).is_some_and(|p| !p.iter().all(|p| p.erased()));
                    if declared {
                        if self.set().contains(&(at, used.clone())) {
                            return Err(format!("another file may change `{used}` when it is loaded"));
                        }
                        self.need(top, at, &used, all)?;
                    } else if parsed.pieces.outline.imports.contains_key(&used) {
                        if let Some(hook) = self.react(at, &used).and_then(|n| HOOKS.iter().find(|h| h.0 == n)) {
                            all.entry(at).or_default().models.insert(used.clone(), hook.1);
                            return Ok(());
                        }
                        if self.all_react(at, &used) && look.members.get(&used).is_some_and(|m| look.seen.get(&used) == Some(&m.1) && m.0.iter().all(|n| ["forwardRef", "memo"].contains(&n.as_str()) || HOOKS.iter().any(|h| h.0 == n))) {
                            all.entry(at).or_default().models.insert(used.clone(), "react");
                            return Ok(());
                        }
                        // `forwardRef` and `memo` around a component only pass it on.
                        let members = look.members.get(&used);
                        let around = |name: &str| ["forwardRef", "memo"].contains(&name);
                        if matches!(piece, Piece::Component(..)) {
                            let model = match self.react(at, &used) {
                                Some("forwardRef" | "memo") => Some("react.memo"),
                                _ if self.all_react(at, &used) && members.is_some_and(|m| look.seen.get(&used) == Some(&m.1) && m.0.iter().all(|n| around(n))) => Some("react"),
                                _ => None,
                            };
                            if let Some(model) = model {
                                all.entry(at).or_default().models.insert(used.clone(), model);
                                return Ok(());
                            }
                        }
                        if let Some((from, own)) = self.from_outside(at, &used)
                            && from != "react"
                            && !MODELS.iter().any(|m| m.0 == from)
                            && self.model(at, &used).is_none()
                            && let Some(alone) = only_asked(&used)
                        {
                            all.entry(at).or_default().outside.insert(used.clone(), (from, own, alone));
                            return Ok(());
                        }
                        // Say what it is of all that `React` has.
                        if let (true, Some(member)) = (self.all_react(at, &used), members.and_then(|m| m.0.iter().find(|n| !around(n)))) {
                            return Err(format!("it uses `{member}` from `react`"));
                        }
                        if let Some(package) = self.package(at, &used) {
                            if let Some(model) = self.model(at, &used) {
                                all.entry(at).or_default().models.insert(used.clone(), model);
                                return Ok(());
                            }
                            let parts = look.parts.get(&used);
                            // Either all of it is handed on, or parts of it.
                            if is_component(&used) && package.0 != "react" && !look.acted.contains(&used) && parts.is_none_or(|p| look.seen.get(&used) == Some(&p.1)) {
                                all.entry(at).or_default().values.entry(used.clone()).or_default().extend(parts.into_iter().flat_map(|p| &p.0).cloned());
                                return Ok(());
                            }
                            if package.0 != "react" && look.handed.get(&used).is_some_and(|n| look.seen.get(&used) == Some(n)) {
                                all.entry(at).or_default().things.insert(used.clone());
                                return Ok(());
                            }
                        }
                        if let Some((file, styles)) = self.file(at, &used)
                            && (styles || !look.acted.contains(&used))
                            && !look.tags.contains(&used)
                        {
                            let read = members.into_iter().flat_map(|m| &m.0).filter(|_| styles).cloned();
                            all.entry(at).or_default().files.entry(used.clone()).or_insert((file, BTreeSet::new())).1.extend(read);
                            return Ok(());
                        }
                        let target = self.import(at, &used)?;
                        if self.at(target.0).is_some_and(|p| p.assigned.contains(&target.1)) {
                            return Err(format!("`{used}` gets another value while the program runs"));
                        }
                        let object = |p: &Piece| matches!(p, Piece::Variable(v) if !p.function() && !v.init.as_ref().is_some_and(|e| e.is_literal()));
                        if self.named(target.0, &target.1).is_some_and(|p| p.iter().any(object)) && self.shared().contains(&target) || self.set().contains(&target) {
                            return Err(format!("another file may change `{used}` when it is loaded"));
                        }
                        self.need(top, target.0, &target.1, all)?;
                        all.entry(at).or_default().links.insert(used.clone(), target);
                    } else if PLATFORM.contains(&used.as_str()) && only_asked(&used).is_some() {
                        let alone = only_asked(&used) == Some(true);
                        all.entry(at).or_default().outside.insert(used.clone(), (String::new(), used.clone(), alone));
                    } else if let Some(model) = BROWSER.iter().find(|b| b.0 == used) {
                        all.entry(at).or_default().models.insert(used.clone(), model.1);
                    } else if TIMERS.contains(&used.as_str()) {
                        all.entry(at).or_default().timers = true;
                    } else if !KNOWN.contains(&used.as_str()) {
                        return Err(format!("it uses `{used}`"));
                    }
                    Ok(())
                };
                if let Err(why) = one() {
                    // What was found on the way is not needed any more.
                    *all = kept.ok_or_else(|| why.clone())?;
                    all.entry(at).or_default().far.insert(used, why);
                }
            }
        }
        Ok(())
    }

    /// Pieces of files that import each other, so that what is used while loading comes
    /// before its use. Otherwise they stay as they are.
    fn in_order<'p>(&'p self, all: &BTreeMap<usize, Needed>, pieces: Vec<(usize, &'p Piece<'a, 'a>)>) -> Vec<(usize, &'p Piece<'a, 'a>)> {
        let place = |i: usize, name: &str| match all[&i].names.contains(name) {
            true => Some((i, name.to_string())),
            false => all[&i].links.get(name).cloned(),
        };
        // What a piece uses when it is loaded, also in the functions that it calls then.
        let early = |i: usize, piece: &Piece| {
            let mut early = Early::default();
            early.piece(piece);
            let mut next: Vec<Name> = early.names.iter().filter_map(|n| place(i, n)).collect();
            let mut found: Vec<Name> = vec![];
            while let Some(n) = next.pop() {
                if found.contains(&n) {
                    continue;
                }
                for p in self.named(n.0, &n.1).into_iter().flatten().filter(|p| p.function()) {
                    let mut uses: Vec<_> = p.used().names.iter().filter_map(|u| place(n.0, u)).collect();
                    uses.sort();
                    next.extend(uses);
                }
                found.push(n);
            }
            found
        };
        fn visit<'x, 'a>(at: usize, view: &View<'a>, pieces: &[(usize, &'x Piece<'a, 'a>)], early: &dyn Fn(usize, &Piece) -> Vec<Name>, seen: &mut HashSet<usize>, out: &mut Vec<(usize, &'x Piece<'a, 'a>)>) {
            if !seen.insert(at) {
                return;
            }
            let (i, piece) = pieces[at];
            for (from, name) in early(i, piece) {
                let wanted: Vec<u32> = view.named(from, &name).into_iter().flatten().map(|p| p.span().start).collect();
                for n in (0..pieces.len()).filter(|n| pieces[*n].0 == from && wanted.contains(&pieces[*n].1.span().start)) {
                    visit(n, view, pieces, early, seen, out);
                }
            }
            out.push(pieces[at]);
        }
        let (mut seen, mut out) = (HashSet::new(), vec![]);
        for at in 0..pieces.len() {
            visit(at, self, &pieces, &early, &mut seen, &mut out);
        }
        out
    }

    /// The function with all that it needs, as one script. `member` is
    /// the part of a class that is noted when it runs. `old` are the components of the
    /// version before.
    fn cut(&self, at: usize, name: &str, member: Option<&str>, old: &Tags) -> Result<Cut, Why> {
        let mut all = BTreeMap::new();
        self.need((at, name), at, name, &mut all)?;
        let timers = all.values().any(|n| n.timers);
        // One part of a file may only call it, but another wants to know what it is.
        for n in all.values_mut() {
            let far = std::mem::take(&mut n.far);
            n.models.retain(|name, _| !far.contains_key(name));
            n.outside.retain(|name, _| !far.contains_key(name));
            n.values.retain(|name, _| !far.contains_key(name));
            n.things.retain(|name| !far.contains_key(name));
            n.files.retain(|name, _| !far.contains_key(name));
            n.far = far;
        }
        // They may look at what it passes on.
        if all.values().any(|n| n.again)
            && let Some(o) = all.values().flat_map(|n| n.outside.values()).find(|o| !o.2)
        {
            return Err(format!("it uses `{}`, and calls itself", called(o)));
        }
        let mut order = vec![];
        let circle = !sorted(at, &all, &mut vec![], &mut order);
        // Files that import each other share one scope, where every name means one thing.
        let seen: HashSet<&String> = all.values().flat_map(|n| &n.names).collect();
        let global = |i: usize, name: &str| match circle && (KNOWN.contains(&name) || all.values().filter(|n| n.names.contains(name)).count() > 1) {
            true => std::iter::successors(Some(format!("{name}_{i}")), |n| Some(format!("{n}_"))).find(|n| !seen.contains(n)).unwrap_or_default(),
            false => name.to_string(),
        };
        // The names in a file that are called something else there.
        let others = |i: usize| -> HashMap<String, String> {
            let (own, links) = (all[&i].names.iter().map(|n| (n, global(i, n))), all[&i].links.iter().map(|(local, to)| (local, global(to.0, &to.1))));
            own.chain(links).filter(|(local, new)| circle && *local != new).map(|(local, new)| (local.clone(), new)).collect()
        };
        let tags = RefCell::default();
        // What stands for packages, which has to mean the same in all files if they share one scope.
        let stands = |i: usize| -> Result<Vec<(String, String)>, Why> {
            let mut out: Vec<_> = all[&i].models.iter().map(|(local, model)| (local.clone(), format!("__classes.{model}"))).collect();
            let component = |local: &str, rest: &[&str]| match self.tag(i, local, rest, &HashSet::new(), old, &tags)? {
                jsx::Tag::Named(called, spent) => Ok(format!("__component({})", Value::from([&[called.as_str()], &rest[spent as usize..]].concat().join(".")))),
                _ => Err(format!("it uses `{local}`")),
            };
            for (local, (from, own, _)) in &all[&i].outside {
                out.push((local.clone(), format!("__outside({})", json!([from, own]))));
            }
            for (local, parts) in &all[&i].values {
                let stand = match parts.is_empty() {
                    true => component(local, &[])?,
                    false => format!("__holder({{ {} }})", parts.iter().map(|p| Ok(format!("{p}: {}", component(local, &[p])?))).collect::<Result<Vec<_>, Why>>()?.join(", ")),
                };
                out.push((local.clone(), stand));
            }
            for local in &all[&i].things {
                out.push((local.clone(), component(local, &[])?.replacen("__component", "__thing", 1)));
            }
            for (local, (file, _)) in &all[&i].files {
                let styles = STYLES.iter().find_map(|end| file.strip_suffix(end));
                let stand = match styles {
                    Some(path) => format!("__styles({})", Value::from(path.rsplit('/').next().unwrap_or(path))),
                    None => format!("__thing({})", Value::from(file.as_str())),
                };
                out.push((local.clone(), stand));
            }
            Ok(out)
        };
        let (mut code, mut literals) = (String::new(), Literals::default());
        let mut far: BTreeMap<&str, &str> = BTreeMap::new();
        for (name, why) in all.values().flat_map(|n| &n.far) {
            far.entry(name).or_insert(why);
        }
        if circle && all.values().any(|n| far.keys().any(|f| n.names.contains(*f) || n.links.contains_key(*f) || n.outside.contains_key(*f) || n.models.contains_key(*f) || n.values.contains_key(*f) || n.things.contains(*f) || n.files.contains_key(*f))) {
            return Err("it uses files that import each other".into());
        }
        if !far.is_empty() {
            code += &format!("__far({});\n", json!(far));
        }
        if circle {
            let mut together: BTreeMap<String, String> = BTreeMap::new();
            for (local, stand) in order.iter().map(|i| stands(*i)).collect::<Result<Vec<_>, _>>()?.into_iter().flatten() {
                if seen.contains(&local) || together.insert(local, stand.clone()).is_some_and(|s| s != stand) {
                    return Err("it uses files that import each other".into());
                }
            }
            together.iter().for_each(|(local, stand)| code += &format!("const {local} = {stand};\n"));
        }
        let (mut styles, mut pictures) = (BTreeMap::new(), BTreeSet::new());
        for (i, local, file, read) in all.iter().flat_map(|(i, n)| n.files.iter().map(move |(local, (file, read))| (*i, local, file, read))) {
            let near = self.outline(i).and_then(|o| o.imports.get(local)).is_some_and(|(from, _)| from.starts_with('.'));
            match STYLES.iter().any(|end| file.ends_with(end)) {
                true => styles.entry(file.clone()).or_insert_with(BTreeSet::new).extend(read.iter().cloned()),
                false => _ = pictures.insert(if near { file.clone() } else { format!("?{file}") }),
            }
        }
        let unknown = !pictures.is_empty() || all.values().any(|n| !n.things.is_empty());
        let changed = self.changed(&all);
        // `/a/g` knows where it was.
        let goes_on = |p: &Piece| matches!(p, Piece::Variable(v) if matches!(v.init.as_ref().map(|e| e.get_inner_expression()), Some(Expression::RegExpLiteral(r)) if r.regex.flags.intersects(RegExpFlags::G | RegExpFlags::Y)));
        let stays = !changed.is_empty() || all.iter().any(|(i, needed)| needed.names.iter().filter_map(|n| self.named(*i, n)).flatten().any(goes_on));
        let outside = all.values().flat_map(|n| n.outside.values().map(called)).collect();
        let mut contexts = BTreeSet::new();
        let mut write = |i: usize, piece: &Piece<'_, 'a>, code: &mut String| -> Result<(), Why> {
            let (text, names) = (self.files[i].text.expect("it was parsed"), others(i));
            literals.piece(piece);
            let mut look = Look::default();
            look.piece(piece);
            // Something inside may be called what it gets.
            if names.values().any(|new| look.bound.contains(new)) {
                return Err("it uses files that import each other".into());
            }
            let marks = match (piece, member) {
                (Piece::Class(c), Some(member)) if i == at && c.id.as_ref().is_some_and(|id| id.name == name) => sessions::marks(c, member),
                _ => vec![],
            };
            let written = jsx::rewritten(text, piece.span(), &|r| piece.visit(r), (&names, &piece.used().at), &|name, rest| self.tag(i, name, rest, &look.bound, old, &tags), marks)?;
            match piece {
                // The first value counts for what is changed while the program runs.
                Piece::Variable(_) | Piece::Component(..) => {
                    *code += &format!("let {written};\n");
                    if let Piece::Variable(v) = piece
                        && let Some(id) = v.id.get_binding_identifier()
                        && self.context(i, v).is_some()
                    {
                        *code += &format!("__context({}, {});\n", global(i, &id.name), Value::from(format!("{i} {}", id.name)));
                        contexts.insert((i, id.name.to_string()));
                    }
                }
                Piece::Class(c) => {
                    *code += &format!("{written};\n");
                    if let Some(id) = &c.id {
                        let (own, new) = (Value::from(id.name.as_str()), global(i, &id.name));
                        if new != id.name.as_str() {
                            *code += &format!("__named({new}, {own});\n");
                        }
                        // Of some it is not known what they do, whatever their fields are.
                        let sure = !look.hidden && self.steady(i, &id.name, &changed);
                        *code += &format!("__class({new}, [{i}, {own}], {own}, {}, {sure});\n", Value::from(self.private_fields(i, &id.name)));
                    }
                }
                Piece::Function(_) | Piece::Loose(_) => *code += &format!("{written};\n"),
                Piece::Other(Declaration::TSEnumDeclaration(e)) => *code += &format!("const {} = {};\n", global(i, &e.id.name), object(e)?),
                Piece::Other(d) if matches!(d, Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_)) => {}
                Piece::Other(_) | Piece::Value(_) => return Err("it is written in a way that is not supported here".into()),
            }
            Ok(())
        };
        let pieces = |i: usize| -> Vec<&Piece<'a, 'a>> {
            let found: BTreeMap<u32, &Piece> = all[&i].names.iter().filter_map(|n| self.named(i, n)).flatten().map(|p| (p.span().start, p)).collect();
            found.into_values().collect()
        };
        if circle {
            for (i, piece) in self.in_order(&all, order.iter().flat_map(|i| pieces(*i).into_iter().map(|p| (*i, p))).collect()) {
                write(i, piece, &mut code)?;
            }
        } else {
            for i in &order {
                let needed = &all[i];
                code += &format!("const __m{i} = (() => {{\n");
                for (local, stand) in stands(*i)? {
                    code += &format!("const {local} = {stand};\n");
                }
                for (local, (from, name)) in &needed.links {
                    code += &format!("const {local} = __m{from}.{name};\n");
                }
                for piece in pieces(*i) {
                    write(*i, piece, &mut code)?;
                }
                code += &format!("return {{ {} }};\n}})();\n", needed.names.iter().cloned().collect::<Vec<_>>().join(", "));
            }
        }
        // A picture is a text or an object, depending on what builds the page.
        if unknown && code.split("typeof").skip(1).any(|t| !t.starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '$')) {
            return Err("it asks for the type of something, and that may be a picture or a value of a package".into());
        }
        let class = |n: &Name| self.named(n.0, &n.1).is_some_and(|p| p.iter().any(|p| matches!(p, Piece::Class(_))));
        let classes = all.iter().flat_map(|(i, n)| n.names.iter().map(|n| (*i, n.clone()))).filter(class).collect();
        code += &match circle {
            true => format!("return {};\n", global(at, name)),
            false => format!("return __m{at}.{name};\n"),
        };
        Ok(Cut { code, literals: literals.values, large: literals.large, fields: literals.fields, tags: tags.into_inner(), classes, outside, timers, stays, contexts, styles, pictures, patterns: literals.patterns })
    }

    /// The component in `forwardRef(...)` or `memo(...)`, if this is one.
    fn wrapped(&self, at: usize, name: &str) -> Option<Wrapped<'a, 'a>> {
        self.named(at, name)?.iter().find_map(|p| match p {
            Piece::Component(_, w) => Some(*w),
            _ => None,
        })
    }

    /// What is put on a function, as it is written.
    fn put_on(&self, at: usize, name: &str) -> Vec<&str> {
        let text = self.files[at].text.unwrap_or_default();
        self.named(at, name).into_iter().flatten().filter(|p| matches!(p, Piece::Loose(_))).map(|p| &text[p.span().start as usize..p.span().end as usize]).collect()
    }

    /// Whether a component asks if its `ref` is a function.
    fn asks_for_ref(&self, at: usize, name: &str) -> bool {
        struct Asks<'n>(&'n str, bool);
        impl<'a> Visit<'a> for Asks<'_> {
            fn visit_unary_expression(&mut self, u: &UnaryExpression<'a>) {
                self.1 |= u.operator == UnaryOperator::Typeof && matches!(u.argument.get_inner_expression(), Expression::Identifier(id) if id.name == self.0);
                walk::walk_unary_expression(self, u);
            }
        }
        let Some(w) = self.wrapped(at, name).filter(|w| w.forwards) else { return false };
        let parameters = match w.function {
            Expression::ArrowFunctionExpression(f) => &f.params,
            Expression::FunctionExpression(f) => &f.params,
            _ => return false,
        };
        let Some(id) = parameters.items.get(1).and_then(|p| p.pattern.get_binding_identifier()) else { return false };
        let mut asks = Asks(&id.name, false);
        asks.visit_expression(w.function);
        asks.1
    }

    /// The functions that the components in it are given, and what they take: what the type of
    /// their props or of their context says. Nothing is guessed.
    fn hands(&self, tags: &Tags) -> (BTreeMap<String, Vec<Hand>>, serde_json::Map<String, Value>) {
        let kinds = Kinds { view: self, nested: NESTED[2], open: RefCell::default(), wanted: RefCell::default(), steps: Cell::new(0), copied: Cell::new(0), signed: Cell::new(true), looks: Cell::default(), tied: Cell::default(), vague: Cell::default(), called: Cell::default(), said: RefCell::default() };
        let mut out = BTreeMap::new();
        for t in tags {
            let Some(((i, name), part)) = &t.own else { continue };
            let Some(pieces) = self.named(*i, name) else { continue };
            kinds.steps.set(0);
            kinds.copied.set(0);
            let context = pieces.iter().find_map(|p| if let Piece::Variable(v) = p { self.context(*i, v) } else { None });
            let (mut found, mut whole, mut skip) = (vec![], Value::Null, 0);
            match context {
                Some(call) => {
                    let kind = call.type_arguments.as_ref().and_then(|t| t.params.first()).and_then(|t| kinds.of(*i, t, &Env::new(), 0).ok());
                    if let Some(v) = kind.and_then(|v| kinds.whole(v, 0).ok()) {
                        Kinds::callable(&v, &["value".to_string()], &mut found);
                        (whole, skip) = (v, 1);
                    }
                }
                None if !part => if let Some(v) = self.props(&kinds, *i, name) {
                    Kinds::callable(&v, &[], &mut found);
                    whole = v;
                },
                None => {}
            }
            with_one(&mut found);
            // An object of a class may be compared with one that the class itself has.
            found.retain(|g| !g.0.is_empty() && !g.1.contains(&Value::Null) && g.1.iter().map(|p| parts(p, PARTS)).sum::<usize>() < COMFORT && !Value::from(g.1.clone()).to_string().contains("\"class\":"));
            let found: Vec<Hand> = found.into_iter().map(|(path, params): Given| {
                let mut all = vec![];
                given_back(&whole, &path[skip..], &mut all);
                let back = all.first().copied().filter(|a| all.iter().all(|b| a == b)).unwrap_or("unknown");
                (path, params, back)
            }).collect();
            if context.is_some() {
                out.insert(format!("{}.Provider", t.called), found.clone());
            }
            out.insert(t.called.clone(), found);
        }
        match kinds.types() {
            Ok(Value::Object(types)) if !Value::Object(types.clone()).to_string().contains("\"class\":") => (out, types),
            _ => (BTreeMap::new(), serde_json::Map::new()),
        }
    }

    /// What a component is given, if its type is written there.
    fn props(&self, kinds: &Kinds<'_, 'a>, at: usize, name: &str) -> Option<Value> {
        let function = |e: &'_ Expression<'a>| match e.get_inner_expression() {
            Expression::ArrowFunctionExpression(f) if f.type_parameters.is_none() => f.params.items.first().map(|p| p.type_annotation.as_ref().and_then(|t| kinds.of(at, &t.type_annotation, &Env::new(), 0).ok())),
            Expression::FunctionExpression(f) if f.type_parameters.is_none() => f.params.items.first().map(|p| p.type_annotation.as_ref().and_then(|t| kinds.of(at, &t.type_annotation, &Env::new(), 0).ok())),
            _ => None,
        };
        let (own, whole) = self.named(at, name)?.iter().find_map(|p| match p {
            Piece::Function(f) if f.body.is_some() && f.type_parameters.is_none() => Some((f.params.items.first().and_then(|p| kinds.of(at, &p.type_annotation.as_ref()?.type_annotation, &Env::new(), 0).ok()), None)),
            Piece::Component(v, w) => Some((function(w.function)?, v.type_annotation.as_ref())),
            Piece::Variable(v) => Some((function(v.init.as_ref()?)?, v.type_annotation.as_ref())),
            _ => None,
        })?;
        let around = || self.wrapped(at, name).and_then(|w| w.props).and_then(|t| kinds.of(at, t, &Env::new(), 0).ok());
        let of_type = || whole.filter(|t| kinds.component(at, &t.type_annotation)).and_then(|t| given(&t.type_annotation).first().copied()).and_then(|t| kinds.of(at, t, &Env::new(), 0).ok());
        kinds.whole(own.or_else(around).or_else(of_type)?, 0).ok()
    }

    /// What the parameters are.
    fn parameters(&self, at: usize, name: &str, contexts: &BTreeSet<Name>, nested: (usize, u32)) -> Result<Signature, Why> {
        fn peeled<'x, 'a>(e: &'x Expression<'a>) -> &'x Expression<'a> {
            match e {
                Expression::ParenthesizedExpression(e) => peeled(&e.expression),
                Expression::TSAsExpression(e) => peeled(&e.expression),
                Expression::TSSatisfiesExpression(e) => peeled(&e.expression),
                e => e,
            }
        }
        let pieces = self.named(at, name).ok_or("it was not found")?;
        let wrapped = self.wrapped(at, name);
        // Of several signatures the one with a body.
        let (parameters, types, whole, gives, body, short) = pieces
            .iter()
            .find_map(|p| match p {
                Piece::Component(v, w) => match w.function {
                    Expression::ArrowFunctionExpression(f) => Some((&f.params, &f.type_parameters, v.type_annotation.as_ref(), &f.return_type, &f.body.statements, f.expression)),
                    Expression::FunctionExpression(f) => Some((&f.params, &f.type_parameters, v.type_annotation.as_ref(), &f.return_type, &f.body.as_ref()?.statements, false)),
                    _ => None,
                },
                Piece::Function(f) if f.body.is_some() => Some((&f.params, &f.type_parameters, None, &f.return_type, &f.body.as_ref()?.statements, false)),
                Piece::Variable(v) => match peeled(v.init.as_ref()?) {
                    Expression::ArrowFunctionExpression(f) => Some((&f.params, &f.type_parameters, v.type_annotation.as_ref(), &f.return_type, &f.body.statements, f.expression)),
                    Expression::FunctionExpression(f) => Some((&f.params, &f.type_parameters, v.type_annotation.as_ref(), &f.return_type, &f.body.as_ref()?.statements, false)),
                    _ => None,
                },
                _ => None,
            })
            .ok_or("it is not a plain function")?;
        let kinds = Kinds { view: self, nested, open: RefCell::default(), wanted: RefCell::default(), steps: Cell::new(0), copied: Cell::new(0), signed: Cell::new(false), looks: Cell::default(), tied: Cell::default(), vague: Cell::default(), called: Cell::default(), said: RefCell::default() };
        let env = kinds.generic(at, types.as_deref(), &Env::new(), 0);
        // What is known about a component, where its parameters say nothing.
        let known = |n: usize, p: &FormalParameter<'a>| -> Option<Result<Value, Why>> {
            let props = wrapped.and_then(|w| w.props).filter(|_| n == 0);
            match &p.type_annotation {
                _ if n == 1 && wrapped.is_some_and(|w| w.forwards) => Some(Ok(json!({ "k": "ref" }))),
                Some(_) => None,
                None if n == 0 && whole.is_some_and(|t| kinds.component(at, &t.type_annotation)) => {
                    let props = whole.and_then(|t| given(&t.type_annotation).first().copied());
                    let props = props.map_or_else(|| Ok(with_fields([])), |t| kinds.of(at, t, &env, 0));
                    Some(props.and_then(|p| kinds.whole(p, 0)).and_then(|p| kinds.with_children(p)))
                }
                None => props.map(|t| kinds.of(at, t, &env, 0)),
            }
        };
        let out = kinds.list(at, parameters, &env, &known)?;
        // A type such as `Record<string, unknown>` says less than what is written there.
        let mut all = Returned { found: vec![] };
        match body.first() {
            Some(Statement::ExpressionStatement(e)) if short => all.found.push(&e.expression),
            _ => all.statements(body),
        }
        let gives = gives.as_ref().map(|t| &t.type_annotation);
        let (mut given, mut backs) = kinds.gives(at, types.as_deref(), gives, &all.found, body, &Env::new());
        // What is around it, where that has a type. Of the others it gets what they begin with.
        let around = contexts.iter().filter_map(|(i, name)| {
            let call = self.named(*i, name)?.iter().find_map(|p| if let Piece::Variable(v) = p { self.context(*i, v) } else { None })?;
            let kind = match call.type_arguments.as_ref().and_then(|t| t.params.first()) {
                Some(t) => kinds.of(*i, t, &Env::new(), 0).ok(),
                None => call.arguments.first().and_then(|a| kinds.begins(*i, a.as_expression()?)),
            };
            Some((format!("{i} {name}"), kind.unwrap_or(Value::Null)))
        }).collect();
        let mut known = kinds.types()?;
        if !given.is_empty() {
            let (then, more) = kinds.gives_then(at, types.as_deref(), gives, &all.found, body, &Env::new());
            // What they take must not be what makes all of this too large.
            let size = |v: &Value| parts(v, COMFORT);
            if let Ok(Value::Object(all)) = kinds.types()
                && size(&known) + all.values().map(size).sum::<usize>() + then.iter().flat_map(|g| &g.1).map(size).sum::<usize>() < COMFORT
                && let Some(known) = known.as_object_mut()
            {
                known.extend(all);
                given.extend(then);
                backs.extend(more.into_iter().filter(|(path, _)| path.contains(CALL)));
            }
        }
        // The methods of an object of a class are called as well.
        let mut object = None;
        if given.is_empty()
            && let Some((class, of)) = self.instance(at, gives, &all.found, body)
        {
            kinds.steps.set(0);
            let of: Option<Vec<Value>> = of.iter().map(|t| kinds.of(at, t, &env, 0).ok()).collect();
            let (methods, more, mut getters, mut whole) = of.and_then(|of| self.methods(&kinds, &class, &of)).unwrap_or_default();
            let size = |v: &Value| parts(v, COMFORT);
            if let Ok(Value::Object(all)) = kinds.types()
                && !all.values().any(has_class)
                && size(&known) + all.values().map(size).sum::<usize>() + methods.iter().flat_map(|g| &g.1).map(size).sum::<usize>() < COMFORT
                && let Some(known) = known.as_object_mut()
            {
                known.extend(all);
                given = methods;
                backs = more;
            } else {
                whole = false;
            }
            getters.retain(|g| given.iter().any(|m| m.0[0] == *g));
            object = (!given.is_empty()).then_some(Object { class, getters, whole });
        }
        Ok((out, known, given, around, backs, object))
    }
}

/// What a function gives with its own `return`s, not with those of the functions in it.
struct Returned<'x, 'a> {
    found: Vec<&'x Expression<'a>>,
}

impl<'x, 'a> Returned<'x, 'a> {
    fn statements(&mut self, all: &'x [Statement<'a>]) {
        all.iter().for_each(|s| self.statement(s));
    }

    fn statement(&mut self, s: &'x Statement<'a>) {
        match s {
            Statement::ReturnStatement(r) => self.found.extend(r.argument.as_ref()),
            Statement::BlockStatement(b) => self.statements(&b.body),
            Statement::IfStatement(i) => {
                self.statement(&i.consequent);
                i.alternate.iter().for_each(|s| self.statement(s));
            }
            Statement::TryStatement(t) => {
                self.statements(&t.block.body);
                t.handler.iter().for_each(|h| self.statements(&h.body.body));
            }
            _ => {}
        }
    }
}

/// Files after those that they take something from. `false` if some import each other.
fn sorted(at: usize, all: &BTreeMap<usize, Needed>, open: &mut Vec<usize>, out: &mut Vec<usize>) -> bool {
    if out.contains(&at) || open.contains(&at) {
        return out.contains(&at);
    }
    open.push(at);
    let mut good = true;
    for (to, _) in all[&at].links.values().filter(|l| l.0 != at) {
        good &= sorted(*to, all, open, out);
    }
    open.pop();
    out.push(at);
    good
}

/// An enum the way TypeScript writes it.
fn object(e: &TSEnumDeclaration) -> Result<String, Why> {
    let fields = members(e)?;
    Ok(format!("{{ {} }}", fields.iter().map(|(name, v)| format!("[{}]: {v}", Value::from(name.as_str()))).collect::<Vec<_>>().join(", ")))
}

/// Its fields in their order, with those that lead back from a number to its name.
fn members(e: &TSEnumDeclaration) -> Result<Vec<(String, Value)>, Why> {
    let odd = || format!("the enum `{}` has a value that is calculated", e.id.name);
    let (mut next, mut out) = (Some(0.0), vec![]);
    for m in &e.body.members {
        let name = match &m.id {
            TSEnumMemberName::Identifier(id) => id.name.to_string(),
            TSEnumMemberName::String(s) => s.value.to_string(),
            _ => return Err(odd()),
        };
        let number = match &m.initializer {
            None => next.ok_or_else(odd)?,
            Some(Expression::NumericLiteral(n)) => n.value,
            Some(Expression::StringLiteral(s)) => {
                out.push((name, s.value.as_str().into()));
                next = None;
                continue;
            }
            Some(Expression::UnaryExpression(u)) if u.operator == UnaryOperator::UnaryNegation => match &u.argument {
                Expression::NumericLiteral(n) => -n.value,
                _ => return Err(odd()),
            },
            Some(_) => return Err(odd()),
        };
        out.push((name.clone(), plain(number)));
        out.push((plain(number).to_string(), name.into()));
        next = Some(number + 1.0);
    }
    Ok(out)
}

/// `3` rather than `3.0`.
fn plain(n: f64) -> Value {
    match n.fract() == 0.0 && n.abs() < 9e15 {
        true => (n as i64).into(),
        false => n.into(),
    }
}

/// Names that get another value.
struct Assigned(HashSet<String>);

impl<'a> Visit<'a> for Assigned {
    fn visit_simple_assignment_target(&mut self, it: &SimpleAssignmentTarget<'a>) {
        if let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = it {
            self.0.insert(id.name.to_string());
        }
        walk::walk_simple_assignment_target(self, it);
    }

    fn visit_assignment_target_property_identifier(&mut self, it: &AssignmentTargetPropertyIdentifier<'a>) {
        self.0.insert(it.binding.name.to_string());
        walk::walk_assignment_target_property_identifier(self, it);
    }
}

/// Calls of names from outside whose answer nobody looks at: what they would give is not
/// known, so nothing may depend on it.
#[derive(Default)]
struct Asked {
    /// Where a name stands, and whether its answer is not used at all.
    fine: HashMap<u32, bool>,
    refs: HashMap<String, Vec<u32>>,
    /// `const x = ask()`: where `ask` stands, and how often `x` is only passed on.
    variables: HashMap<String, (u32, usize)>,
    /// Functions that are given: what they do with something is up to them.
    given: HashSet<String>,
    /// What comes from outside, and not from here.
    outside: HashSet<String>,
    /// Parameters that may be something else: with a default, or given another value.
    not_given: HashSet<String>,
    /// How many functions are around, and whether the outermost one is compared itself.
    deep: u32,
    top: bool,
}

/// What something from outside is called.
fn called((from, own, _): &(String, String, bool)) -> String {
    if own == "default" || own == "*" { from.clone() } else { own.clone() }
}

fn visit_piece<'a, V: Visit<'a>>(v: &mut V, piece: &Piece<'a, '_>) {
    match piece {
        Piece::Function(f) => v.visit_function(f, ScopeFlags::Function),
        Piece::Variable(d) => v.visit_variable_declarator(d),
        Piece::Component(_, w) => v.visit_expression(w.function),
        Piece::Class(c) => v.visit_class(c),
        Piece::Loose(s) => v.visit_statement(s),
        _ => {}
    }
}

/// Which names are declared, how often, and which may get another value or have a default.
#[derive(Default)]
struct Declared {
    times: HashMap<String, usize>,
    changed: HashSet<String>,
    left: bool,
}

impl<'a> Visit<'a> for Declared {
    fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
        *self.times.entry(id.name.to_string()).or_default() += 1;
    }

    fn visit_assignment_pattern(&mut self, p: &AssignmentPattern<'a>) {
        self.changed.extend(p.left.get_binding_identifiers().iter().map(|id| id.name.to_string()));
        walk::walk_assignment_pattern(self, p);
    }

    fn visit_assignment_target(&mut self, t: &AssignmentTarget<'a>) {
        let left = std::mem::replace(&mut self.left, true);
        walk::walk_assignment_target(self, t);
        self.left = left;
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if self.left {
            self.changed.insert(id.name.to_string());
        }
    }

    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
}

/// Without `await`, `as` and the like.
fn bare<'e, 'a>(e: &'e Expression<'a>) -> &'e Expression<'a> {
    match e.get_inner_expression() {
        Expression::AwaitExpression(a) => bare(&a.argument),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => bare(&u.argument),
        e => e,
    }
}

/// The first name of `prisma.user.find`.
fn first<'e, 'a>(e: &'e Expression<'a>) -> Option<&'e IdentifierReference<'a>> {
    match e.get_inner_expression() {
        Expression::Identifier(id) => Some(id),
        Expression::StaticMemberExpression(m) if !m.optional => first(&m.object),
        _ => None,
    }
}

impl Asked {
    fn of(piece: &Piece, top: bool, outside: &HashSet<&str>) -> Asked {
        let mut own = Declared::default();
        visit_piece(&mut own, piece);
        // The same name may be something else in there.
        let outside = outside.iter().filter(|n| !own.times.contains_key(**n)).map(|n| n.to_string()).collect();
        let mut a = Asked { top, outside, ..Asked::default() };
        a.not_given = own.changed.into_iter().chain(own.times.into_iter().filter(|t| t.1 > 1).map(|t| t.0)).collect();
        visit_piece(&mut a, piece);
        // Every use of a variable has to be one that only passes it on.
        for (name, (at, passed)) in std::mem::take(&mut a.variables) {
            if a.refs.get(&name).map_or(0, |r| r.len()) == passed {
                a.fine.insert(at, passed == 0);
            }
        }
        a
    }

    fn all(&self, name: &str) -> Option<bool> {
        let all: Option<Vec<bool>> = self.refs.get(name)?.iter().map(|at| self.fine.get(at).copied()).collect();
        Some(all?.into_iter().all(|alone| alone))
    }

    /// Something whose value is passed on as it is.
    fn pass(&mut self, e: &Expression, alone: bool) {
        match bare(e) {
            // `Promise.all([..])` gives them as they are.
            Expression::CallExpression(c) if matches!(&c.callee, Expression::StaticMemberExpression(m) if m.property.name == "all" && m.object.is_specific_id("Promise")) => {
                c.arguments.iter().filter_map(|a| a.as_expression()).for_each(|e| self.pass(e, false));
            }
            Expression::CallExpression(c) if !c.optional => {
                // What a function that is written there does would not be seen.
                let written = c.arguments.iter().any(|a| matches!(a.as_expression().map(bare), None | Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))));
                if let Some(id) = first(&c.callee).filter(|_| !written) {
                    self.fine.insert(id.span.start, alone);
                }
            }
            Expression::Identifier(id) if !alone => {
                if let Some(v) = self.variables.get_mut(id.name.as_str()) {
                    v.1 += 1;
                }
            }
            Expression::ObjectExpression(o) if !alone => o.properties.iter().for_each(|p| {
                if let ObjectPropertyKind::ObjectProperty(p) = p {
                    self.pass(&p.value, false);
                }
            }),
            Expression::ArrayExpression(a) if !alone => a.elements.iter().filter_map(|e| e.as_expression()).for_each(|e| self.pass(e, false)),
            Expression::ConditionalExpression(c) => {
                self.pass(&c.consequent, alone);
                self.pass(&c.alternate, alone);
            }
            _ => {}
        }
    }
}

impl<'a> Visit<'a> for Asked {
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.refs.entry(id.name.to_string()).or_default().push(id.span.start);
    }

    fn visit_expression_statement(&mut self, s: &ExpressionStatement<'a>) {
        self.pass(&s.expression, true);
        walk::walk_expression_statement(self, s);
    }

    fn visit_return_statement(&mut self, r: &ReturnStatement<'a>) {
        // A function inside may be called by something that looks at what it gives.
        if let (true, 1, Some(e)) = (self.top, self.deep, &r.argument) {
            self.pass(e, false);
        }
        walk::walk_return_statement(self, r);
    }

    fn visit_variable_declaration(&mut self, d: &VariableDeclaration<'a>) {
        for v in &d.declarations {
            if let (true, true, Some(id), Some(Expression::CallExpression(c))) = (d.kind.is_const(), self.deep > 0, v.id.get_binding_identifier(), v.init.as_ref().map(bare))
                && let Some(from) = first(&c.callee)
                // Two of the same name are not told apart.
                && self.variables.insert(id.name.to_string(), (from.span.start, 0)).is_some()
            {
                self.variables.insert(id.name.to_string(), (from.span.start, usize::MAX / 2));
            }
        }
        walk::walk_variable_declaration(self, d);
    }

    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        if let Some(id) = first(&c.callee) {
            // A function that was given, or something else from outside.
            let given = self.given.contains(id.name.as_str()) && matches!(c.callee.get_inner_expression(), Expression::Identifier(_));
            if given || self.outside.contains(id.name.as_str()) && self.fine.contains_key(&id.span.start) {
                c.arguments.iter().filter_map(|a| a.as_expression()).for_each(|e| self.pass(e, false));
            }
            // A timer does not look at what its function gives, as in `setTimeout(() => save(), 100)`.
            if TIMERS.contains(&id.name.as_str())
                && matches!(c.callee.get_inner_expression(), Expression::Identifier(_))
                && let Some(Expression::ArrowFunctionExpression(f)) = c.arguments.first().and_then(|a| a.as_expression()).map(bare)
                && let Some(e) = f.get_expression()
            {
                self.pass(e, true);
            }
        }
        walk::walk_call_expression(self, c);
    }

    fn visit_function(&mut self, f: &Function<'a>, flags: ScopeFlags) {
        self.deep += 1;
        walk::walk_function(self, f, flags);
        self.deep -= 1;
    }

    fn visit_arrow_function_expression(&mut self, f: &ArrowFunctionExpression<'a>) {
        self.deep += 1;
        match f.get_expression() {
            // This is what it gives, and no statement.
            Some(e) => {
                self.visit_formal_parameters(&f.params);
                if self.top && self.deep == 1 {
                    self.pass(e, false);
                }
                self.visit_expression(e);
            }
            None => walk::walk_arrow_function_expression(self, f),
        }
        self.deep -= 1;
    }

    fn visit_formal_parameters(&mut self, p: &FormalParameters<'a>) {
        if self.top && self.deep == 1 {
            let all = p.items.iter().filter(|p| p.initializer.is_none()).flat_map(|p| p.pattern.get_binding_identifiers()).map(|id| id.name.to_string());
            self.given = all.filter(|n| !self.not_given.contains(n)).collect();
        }
        walk::walk_formal_parameters(self, p);
    }

    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
}

/// Names that are used when a piece is loaded, and not only when something calls it.
#[derive(Default)]
struct Early {
    names: BTreeSet<String>,
    /// How many calls are around: what is given to them may be called at once.
    calls: u32,
}

impl Early {
    fn piece(&mut self, piece: &Piece) {
        match piece {
            Piece::Variable(v) => self.visit_variable_declarator(v),
            Piece::Class(c) => self.visit_class(c),
            Piece::Loose(s) => self.visit_statement(s),
            _ => {}
        }
    }
}

impl<'a> Visit<'a> for Early {
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.names.insert(id.name.to_string());
    }

    fn visit_function(&mut self, f: &Function<'a>, flags: ScopeFlags) {
        if self.calls > 0 {
            walk::walk_function(self, f, flags);
        }
    }

    fn visit_arrow_function_expression(&mut self, f: &ArrowFunctionExpression<'a>) {
        if self.calls > 0 {
            walk::walk_arrow_function_expression(self, f);
        }
    }

    fn visit_property_definition(&mut self, p: &PropertyDefinition<'a>) {
        if p.r#static || self.calls > 0 {
            walk::walk_property_definition(self, p);
        }
    }

    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        self.calls += 1;
        walk::walk_call_expression(self, c);
        self.calls -= 1;
    }

    fn visit_new_expression(&mut self, n: &NewExpression<'a>) {
        self.calls += 1;
        walk::walk_new_expression(self, n);
        self.calls -= 1;
    }

    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
}

/// Whether a name of a package says that it is a component, which is never missing.
fn is_component(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase()) && (name.len() == 1 || name.contains(|c: char| c.is_ascii_lowercase()))
}

/// What a piece declares itself, and whether it does something that cannot be run alone.
#[derive(Default)]
struct Look {
    bound: HashSet<String>,
    /// Those that are declared more than once.
    again: HashSet<String>,
    /// First names of tags, and names that are used in any other way.
    tags: HashSet<String>,
    values: HashSet<String>,
    /// Names that are called or read from.
    acted: HashSet<String>,
    /// How often they are used.
    seen: HashMap<String, usize>,
    /// How often they are only given to a component, as in `<Code style={dark} />`.
    handed: HashMap<String, usize>,
    /// What is read from them, as in `Slot.Root`, and how often.
    parts: BTreeMap<String, (BTreeSet<String>, usize)>,
    /// The same for everything that is read, as in `React.memo`.
    members: BTreeMap<String, (BTreeSet<String>, usize)>,
    why: Option<&'static str>,
    /// Whether something in it cannot be seen from outside, as `#count`.
    hidden: bool,
    /// How many functions and classes with a `this` of their own are around.
    own: u32,
}

impl Look {
    fn piece(&mut self, piece: &Piece) {
        match piece {
            // `this` of the function itself is whatever calls it.
            Piece::Function(f) => self.function(f),
            Piece::Variable(v) | Piece::Component(v, _) => {
                self.visit_binding_pattern(&v.id);
                match &v.init {
                    Some(Expression::FunctionExpression(f)) => self.function(f),
                    Some(e) => self.visit_expression(e),
                    None => {}
                }
            }
            Piece::Class(c) => self.visit_class(c),
            Piece::Other(d) => self.visit_declaration(d),
            Piece::Value(d) => self.visit_export_default_declaration_kind(d),
            Piece::Loose(s) => self.visit_statement(s),
        }
        // Its own name means the whole, unless something inside is called the same.
        let own = match piece {
            Piece::Function(f) => f.id.as_ref().map(|id| id.name.as_str()),
            Piece::Variable(v) | Piece::Component(v, _) => v.id.get_identifier_name().map(|n| n.as_str()),
            Piece::Class(c) => c.id.as_ref().map(|id| id.name.as_str()),
            _ => None,
        };
        if let Some(own) = own.filter(|own| !self.again.contains(*own)) {
            self.bound.remove(own);
        }
    }

    fn function(&mut self, f: &Function) {
        self.generator(f);
        walk::walk_function(self, f, ScopeFlags::Function);
    }

    /// Something is done with this that needs to know what it is.
    fn act(&mut self, e: &Expression) {
        match e.get_inner_expression() {
            Expression::Identifier(id) => _ = self.acted.insert(id.name.to_string()),
            Expression::StaticMemberExpression(m) => self.act(&m.object),
            _ => {}
        }
    }

    fn generator(&mut self, f: &Function) {
        if f.generator {
            self.why = Some("it is a generator, or uses one");
        }
    }
}

impl<'a> Visit<'a> for Look {
    fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
        if !self.bound.insert(id.name.to_string()) {
            self.again.insert(id.name.to_string());
        }
    }

    fn visit_function(&mut self, f: &Function<'a>, flags: ScopeFlags) {
        self.generator(f);
        self.own += 1;
        walk::walk_function(self, f, flags);
        self.own -= 1;
    }

    fn visit_class(&mut self, c: &Class<'a>) {
        self.own += 1;
        walk::walk_class(self, c);
        self.own -= 1;
    }

    fn visit_private_identifier(&mut self, _: &PrivateIdentifier<'a>) {
        self.hidden = true;
    }

    fn visit_this_expression(&mut self, _: &ThisExpression) {
        if self.own == 0 {
            self.why = Some("it uses `this`");
        }
    }

    fn visit_variable_declarator(&mut self, v: &VariableDeclarator<'a>) {
        // `const { box } = styles` reads one, too, but it is not counted as such.
        if let (BindingPattern::ObjectPattern(o), Some(Expression::Identifier(id))) = (&v.id, &v.init) {
            let names = o.properties.iter().filter_map(|p| p.key.static_name()).map(|n| n.to_string());
            self.members.entry(id.name.to_string()).or_default().0.extend(names);
        }
        walk::walk_variable_declarator(self, v);
    }

    fn visit_jsx_opening_element(&mut self, e: &JSXOpeningElement<'a>) {
        if matches!(e.name, JSXElementName::IdentifierReference(_) | JSXElementName::MemberExpression(_)) {
            for a in &e.attributes {
                if let JSXAttributeItem::Attribute(a) = a
                    && let Some(JSXAttributeValue::ExpressionContainer(c)) = &a.value
                    && let Some(Expression::Identifier(id)) = c.expression.as_expression().map(|e| e.get_inner_expression())
                {
                    *self.handed.entry(id.name.to_string()).or_default() += 1;
                }
            }
        }
        walk::walk_jsx_opening_element(self, e);
    }

    fn visit_jsx_element_name(&mut self, n: &JSXElementName<'a>) {
        match n {
            JSXElementName::IdentifierReference(id) => {
                self.tags.insert(id.name.to_string());
            }
            JSXElementName::MemberExpression(m) => match jsx::root(m) {
                Some(id) => {
                    self.tags.insert(id.name.to_string());
                }
                None => self.why = Some("it uses `this`"),
            },
            JSXElementName::ThisExpression(_) => self.why = Some("it uses `this`"),
            JSXElementName::Identifier(_) | JSXElementName::NamespacedName(_) => {}
        }
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.values.insert(id.name.to_string());
        *self.seen.entry(id.name.to_string()).or_default() += 1;
    }

    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        self.act(&c.callee);
        walk::walk_call_expression(self, c);
    }

    fn visit_new_expression(&mut self, n: &NewExpression<'a>) {
        self.act(&n.callee);
        walk::walk_new_expression(self, n);
    }

    fn visit_member_expression(&mut self, m: &MemberExpression<'a>) {
        if let (MemberExpression::StaticMemberExpression(p), Expression::Identifier(id)) = (m, m.object()) {
            let member = self.members.entry(id.name.to_string()).or_default();
            member.0.insert(p.property.name.to_string());
            member.1 += 1;
        }
        if let (MemberExpression::ComputedMemberExpression(p), Expression::Identifier(id)) = (m, m.object())
            && let Expression::StringLiteral(name) = &p.expression
        {
            let member = self.members.entry(id.name.to_string()).or_default();
            member.0.insert(name.value.to_string());
            member.1 += 1;
        }
        match (m, m.object().get_inner_expression()) {
            (MemberExpression::StaticMemberExpression(p), Expression::Identifier(id)) if is_component(&p.property.name) => {
                let part = self.parts.entry(id.name.to_string()).or_default();
                part.0.insert(p.property.name.to_string());
                part.1 += 1;
            }
            _ => self.act(m.object()),
        }
        walk::walk_member_expression(self, m);
    }

    fn visit_binary_expression(&mut self, b: &BinaryExpression<'a>) {
        self.act(&b.left);
        self.act(&b.right);
        walk::walk_binary_expression(self, b);
    }

    fn visit_logical_expression(&mut self, l: &LogicalExpression<'a>) {
        self.act(&l.left);
        if l.operator == LogicalOperator::And {
            self.act(&l.right);
        }
        walk::walk_logical_expression(self, l);
    }

    fn visit_unary_expression(&mut self, u: &UnaryExpression<'a>) {
        self.act(&u.argument);
        walk::walk_unary_expression(self, u);
    }

    fn visit_conditional_expression(&mut self, c: &ConditionalExpression<'a>) {
        self.act(&c.test);
        walk::walk_conditional_expression(self, c);
    }

    fn visit_if_statement(&mut self, i: &IfStatement<'a>) {
        self.act(&i.test);
        walk::walk_if_statement(self, i);
    }

    fn visit_switch_statement(&mut self, w: &SwitchStatement<'a>) {
        self.act(&w.discriminant);
        w.cases.iter().filter_map(|c| c.test.as_ref()).for_each(|t| self.act(t));
        walk::walk_switch_statement(self, w);
    }

    fn visit_jsx_child(&mut self, c: &JSXChild<'a>) {
        // A component cannot be drawn like this, so it is something else.
        if let JSXChild::ExpressionContainer(e) = c
            && let Some(e) = e.expression.as_expression()
        {
            self.act(e);
        }
        walk::walk_jsx_child(self, c);
    }

    fn visit_tagged_template_expression(&mut self, t: &TaggedTemplateExpression<'a>) {
        self.act(&t.tag);
        walk::walk_tagged_template_expression(self, t);
    }

    fn visit_meta_property(&mut self, m: &MetaProperty<'a>) {
        // A run that comes to `import.meta` ends there.
        if m.meta.name != "import" {
            self.why = Some("it uses `new.target`");
        }
    }

    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        walk::walk_static_member_expression(self, m);
    }

    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
}

/// Numbers and short texts in the code: around them something happens.
#[derive(Default)]
struct Literals {
    /// What regular expressions look for.
    patterns: BTreeSet<String>,
    values: Vec<Value>,
    /// Fields that are read, for objects without a type.
    fields: Vec<String>,
    /// What large products give, as `24 * 60 * 60 * 1000`: only good as a time.
    large: Vec<Value>,
}

impl Literals {
    fn piece(&mut self, piece: &Piece) {
        match piece {
            Piece::Function(f) => self.visit_function(f, ScopeFlags::Function),
            Piece::Variable(v) | Piece::Component(v, _) => self.visit_variable_declarator(v),
            Piece::Class(c) => self.visit_class(c),
            Piece::Loose(s) => self.visit_statement(s),
            Piece::Other(Declaration::TSEnumDeclaration(e)) => members(e).into_iter().flatten().for_each(|m| self.add(m.1)),
            Piece::Other(_) | Piece::Value(_) => {}
        }
    }

    fn add(&mut self, v: Value) {
        if self.values.len() < 60 && !self.values.contains(&v) {
            self.values.push(v);
        }
    }

    fn field(&mut self, name: &str) {
        if self.fields.len() < 40 && !self.fields.iter().any(|f| f == name) {
            self.fields.push(name.into());
        }
    }
}

impl<'a> Visit<'a> for Literals {
    fn visit_reg_exp_literal(&mut self, r: &RegExpLiteral<'a>) {
        self.patterns.insert(r.regex.pattern.text.to_string());
    }

    fn visit_string_literal(&mut self, s: &StringLiteral<'a>) {
        if s.value.len() < 40 {
            self.add(s.value.as_str().into());
        }
    }

    fn visit_numeric_literal(&mut self, n: &NumericLiteral<'a>) {
        self.add(plain(n.value));
    }

    fn visit_binary_expression(&mut self, b: &BinaryExpression<'a>) {
        // `5 * 60 * 1000` is a number as well.
        fn number(e: &Expression) -> Option<f64> {
            match e.get_inner_expression() {
                Expression::NumericLiteral(n) => Some(n.value),
                Expression::BinaryExpression(b) if b.operator == BinaryOperator::Multiplication => Some(number(&b.left)? * number(&b.right)?),
                _ => None,
            }
        }
        if b.operator == BinaryOperator::Multiplication
            && let (Some(x), Some(y)) = (number(&b.left), number(&b.right))
        {
            match x * y > 2e7 {
                true => self.large.push(plain(x * y)),
                false => self.add(plain(x * y)),
            }
        }
        walk::walk_binary_expression(self, b);
    }

    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        self.field(&m.property.name);
        walk::walk_static_member_expression(self, m);
    }

    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        // `map` in `xs.map(f)` is no field.
        match &c.callee {
            Expression::StaticMemberExpression(m) => self.visit_expression(&m.object),
            e => self.visit_expression(e),
        }
        self.visit_arguments(&c.arguments);
    }

    fn visit_binding_property(&mut self, p: &BindingProperty<'a>) {
        if let Some(name) = p.key.static_name() {
            self.field(&name);
        }
        walk::walk_binding_property(self, p);
    }

    fn visit_jsx_attribute_name(&mut self, n: &JSXAttributeName<'a>) {
        if let JSXAttributeName::Identifier(id) = n {
            self.field(&id.name);
        }
    }

    fn visit_object_property(&mut self, p: &ObjectProperty<'a>) {
        if let Some(name) = p.key.static_name() {
            self.field(&name);
        }
        walk::walk_object_property(self, p);
    }

    // Nothing depends on what is only written there.
    fn visit_jsx_attribute_value(&mut self, v: &JSXAttributeValue<'a>) {
        if !matches!(v, JSXAttributeValue::StringLiteral(_)) {
            walk::walk_jsx_attribute_value(self, v);
        }
    }
}

/// Stands for all other fields that the code may ask for, where a type has too many.
const MORE: &str = "...";

fn any() -> Value {
    json!({ "k": "any" })
}

fn is(v: Value) -> Value {
    json!({ "k": "is", "v": v })
}

/// An object that cannot be made. It stands there, but nothing can look at it. Only for what
/// is an object for sure: that something is compared with a text would not be noticed.
fn unmade(why: String, name: &str) -> Value {
    json!({ "k": "cut", "why": why, "name": name })
}

/// Types of the browser and of the language whose values are always objects.
fn is_object(name: &str) -> bool {
    const ALL: [&str; 65] = [
        "Element", "Node", "Document", "DocumentFragment", "ShadowRoot", "Window", "EventTarget", "NodeList", "NodeListOf", "HTMLCollection", "FileList", "DOMTokenList", "DOMRect", "DOMRectReadOnly", "DOMParser", "CSSStyleDeclaration",
        "Selection", "Range", "MediaQueryList", "CanvasRenderingContext2D", "Storage", "Blob", "File", "FormData", "Headers", "Request", "Response", "URL", "URLSearchParams", "AbortController", "AbortSignal", "WebSocket", "Worker",
        "ReadableStream", "WritableStream", "TransformStream", "ResizeObserver", "ResizeObserverEntry", "IntersectionObserver", "IntersectionObserverEntry", "MutationObserver", "MutationRecord", "TextEncoder", "TextDecoder",
        "IDBDatabase", "IDBTransaction", "IDBObjectStore", "Event", "CustomEvent", "KeyboardEvent", "MouseEvent", "PointerEvent", "TouchEvent", "WheelEvent", "FocusEvent", "DragEvent", "InputEvent", "ClipboardEvent", "MessageEvent",
        "StorageEvent", "UIEvent", "SubmitEvent", "WeakMap", "WeakSet", "ArrayBuffer",
    ];
    ALL.contains(&name) || (name.starts_with("HTML") || name.starts_with("SVG")) && name.ends_with("Element")
}

/// A type that is looked up later: what it is called, and what is given to it.
fn looked_up(key: &str) -> Option<(Name, Vec<Value>)> {
    let v: Value = serde_json::from_str(key).ok()?;
    Some(((v[0].as_u64()? as usize, v[1].as_str()?.into()), v[2].as_array()?.clone()))
}

/// These make something else of a type.
const WHOLE: [&str; 7] = ["Partial", "Required", "Pick", "Omit", "Exclude", "Extract", "NonNullable"];

type Env = HashMap<String, Value>;

/// How many parts this has, counted up to `most`.
fn parts(v: &Value, most: usize) -> usize {
    let all = |n: usize, x: &Value| if n >= most { n } else { n + parts(x, most - n) };
    match v {
        Value::Array(a) => a.iter().fold(1, all),
        Value::Object(o) => o.values().fold(1, all),
        _ => 1,
    }
}

/// Without anything that a terminal would obey.
pub fn harmless(text: &str) -> String {
    let odd = |c: char| c.is_control() || matches!(c, '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}' | '\u{feff}');
    text.chars().map(|c| if odd(c) { format!("\\u{{{:x}}}", c as u32) } else { c.to_string() }).collect()
}

/// Says for a type which values are made for it.
struct Kinds<'v, 'a> {
    view: &'v View<'a>,
    nested: (usize, u32),
    /// The types of the project that are being looked at, from the outside in.
    open: RefCell<Vec<Name>>,
    /// Those that are looked up later.
    wanted: RefCell<BTreeSet<String>>,
    steps: Cell<u32>,
    /// Parts that were written again for a type parameter.
    copied: Cell<usize>,
    /// Whether functions say what they take. Only those that somebody else will call do.
    signed: Cell<bool>,
    /// Whether it matters as well what the functions take that such a function gives.
    called: Cell<bool>,
    /// What comes of the functions whose types are written at them.
    said: RefCell<BTreeMap<String, &'static str>>,
    /// How often `written` was called, and how deep it is. `const f = useCallback(f, [])` has no end.
    looks: Cell<(u32, u32)>,
    /// Whether `gives` left one out because what it takes depends on what was given before.
    tied: Cell<bool>,
    /// Whether a type was met that depends on another one, and is taken for anything.
    vague: Cell<bool>,
}

/// A function that is part of what another one gives, as `["api", "reset"]`, and what it takes.
type Given = (Vec<String>, Vec<Value>);

/// At the end of a name, that it gets a value.
const SETS: &str = " =";
/// In a path, that what is there is called.
const CALL: &str = "()";
/// How many functions are looked at that other functions give.
const MOST: usize = 60;

/// Whether somebody looks further into what is there.
fn shallow(path: &[String]) -> bool {
    path.len() < if path.iter().any(|k| k == CALL) { 5 } else { 3 }
}

/// Another signature of the same function. If one of them cannot be used, none is, so that
/// nobody says that all is the same.
fn one_more(f: &mut Value, other: &Value) {
    let bad = |v: &Value| v["params"].as_array().is_none_or(|p| p.contains(&Value::Null));
    if f["of"] != other["of"] {
        f["of"] = any();
    }
    if bad(f) || bad(other) {
        f["params"] = json!([null]);
        f["ways"] = Value::Null;
    } else if let Some(all) = f["ways"].as_array_mut() {
        all.push(other["params"].clone());
    } else {
        f["ways"] = json!([other["params"]]);
    }
}

/// Without functions that have several signatures.
fn with_one(given: &mut Vec<Given>) {
    let several: HashSet<Vec<String>> = given.iter().filter(|g| g.0.last().is_some_and(|k| k.starts_with('#'))).map(|g| g.0[..g.0.len() - 1].to_vec()).collect();
    given.retain(|g| !several.contains(&g.0) && !g.0.last().is_some_and(|k| k.starts_with('#')));
}

/// The type parameters of a function, the type of what it gives, and its body, which may be
/// no more than that.
type Within<'x, 'a> = (Option<&'x TSTypeParameterDeclaration<'a>>, Option<&'x TSTypeAnnotation<'a>>, &'x FunctionBody<'a>, bool);

/// Adds one. If there is another one with this name that takes something else, neither is called.
fn add_given(out: &mut Vec<Given>, path: &[String], params: Vec<Value>) {
    let what = |all: &[Value]| all.iter().map(|p| json!([p["type"], p["optional"] == true, p["rest"] == true])).collect::<Vec<_>>();
    match out.iter_mut().find(|o| o.0 == path) {
        Some(o) => if what(&o.1) != what(&params) {
            o.1 = vec![Value::Null];
        },
        None => out.push((path.to_vec(), params)),
    }
}

/// The same with what it gives, as far as that matters to whoever calls it.
type Hand = (Vec<String>, Vec<Value>, &'static str);

/// Whether somebody looks at what a function gives, by its type: `void` says that nobody does,
/// and `Promise<void>` that somebody may wait for it.
fn asked_for(kind: &Value) -> &'static str {
    match kind["k"].as_str() {
        Some("undefined") => "nothing",
        Some("promise") => match asked_for(&kind["of"]) {
            "nothing" | "done" => "done",
            "unsure" => "unsure",
            "drawn" => "unsure",
            _ => "some",
        },
        Some("node" | "element") => "drawn",
        Some("or") => {
            let all: Vec<_> = kind["of"].as_array().into_iter().flatten().map(|k| (asked_for(k), &k["k"])).collect();
            match all.iter().all(|a| a.0 == "nothing") {
                true => "nothing",
                false if all.iter().all(|a| ["nothing", "done"].contains(&a.0)) => "done",
                false if all.iter().any(|a| a.0 == "unknown") => "unknown",
                false if all.iter().any(|a| a.0 == "unsure") => "unsure",
                false if all.iter().any(|a| a.0 == "drawn") && all.iter().all(|a| a.0 == "drawn" || ["undefined", "null", "string", "number", "boolean", "is"].iter().any(|k| a.1 == k)) => "drawn",
                false => "some",
            }
        }
        Some("any" | "cut") | None => "unknown",
        // `null` and `false` in there are drawn as the same.
        _ if kind.to_string().contains("\"k\":\"node\"") => "unsure",
        _ => "some",
    }
}

/// What the function at some place in a value of this kind gives.
fn given_back(v: &Value, path: &[String], out: &mut Vec<&'static str>) {
    match (v["k"].as_str(), path) {
        (Some("or"), _) => v["of"].as_array().into_iter().flatten().for_each(|v| given_back(v, path, out)),
        (Some("function"), []) => out.push(asked_for(&v["of"])),
        (Some("function"), [call, rest @ ..]) if call == CALL => given_back(if v["of"]["k"] == "promise" { &v["of"]["of"] } else { &v["of"] }, rest, out),
        (Some("tuple"), [n, rest @ ..]) => if let Some(v) = n.parse().ok().and_then(|n: usize| v["of"].get(n)) {
            given_back(v, rest, out);
        },
        (_, [name, rest @ ..]) => fields(v).into_iter().flatten().filter(|f| f[0] == name.as_str()).for_each(|f| given_back(&f[1], rest, out)),
        _ => {}
    }
}

/// What a function takes, the types in there that are looked up later, and the functions that
/// it gives.
type Signature = (Vec<Value>, Value, Vec<Given>, Vec<(String, Value)>, BTreeMap<String, &'static str>, Option<Object>);

/// The class of an object that a function gives, and what of it is read and not called.
#[derive(PartialEq)]
struct Object {
    class: Name,
    getters: BTreeSet<String>,
    /// Whether all that anybody can ask of it is known.
    whole: bool,
}

/// Whether an object of a class is asked for in there.
fn has_class(v: &Value) -> bool {
    match v {
        Value::Array(all) => all.iter().any(has_class),
        Value::Object(all) => all.contains_key("class") || all.values().any(has_class),
        _ => false,
    }
}

/// The types that are given to another one, as `P` in `FC<P>`.
fn given<'t, 'a>(t: &'t TSType<'a>) -> Vec<&'t TSType<'a>> {
    match t {
        TSType::TSTypeReference(r) => r.type_arguments.iter().flat_map(|a| &a.params).collect(),
        _ => vec![],
    }
}

/// The fields of an object: name, kind, and whether it may be missing.
fn fields(v: &Value) -> Option<&Vec<Value>> {
    (v["k"] == "object").then(|| v["fields"].as_array().expect("a list"))
}

/// Later ones go before earlier ones, in the order of their names.
fn with_fields(all: impl IntoIterator<Item = Value>) -> Value {
    let all: BTreeMap<String, Value> = all.into_iter().map(|f| (f[0].as_str().unwrap_or_default().to_string(), f)).collect();
    json!({ "k": "object", "fields": all.into_values().collect::<Vec<_>>() })
}

/// The texts that a type such as `"a" | "b"` stands for.
fn names(v: &Value) -> Option<Vec<String>> {
    let one = |v: &Value| (v["k"] == "is").then(|| v["v"].as_str().map(String::from)).flatten();
    match v["of"].as_array() {
        Some(all) if v["k"] == "or" => all.iter().map(one).collect(),
        _ => one(v).map(|n| vec![n]),
    }
}

/// Says something about a parameter by its place, before its type is asked.
type Known<'k, 'a> = dyn Fn(usize, &FormalParameter<'a>) -> Option<Result<Value, Why>> + 'k;

impl<'v, 'a: 'v> Kinds<'v, 'a> {
    /// What each parameter is.
    fn list(&self, at: usize, parameters: &FormalParameters<'a>, env: &Env, known: &Known<'_, 'a>) -> Result<Vec<Value>, Why> {
        let mut out = vec![];
        for (n, p) in parameters.items.iter().enumerate() {
            let name = match &p.pattern {
                BindingPattern::BindingIdentifier(id) => id.name.to_string(),
                _ => format!("argument {}", n + 1),
            };
            let kind = match (known(n, p), &p.type_annotation, p.initializer.as_deref()) {
                (Some(kind), ..) => kind?,
                (_, Some(t), _) => self.of(at, &t.type_annotation, env, 0)?,
                (_, None, Some(Expression::NumericLiteral(_))) => json!({ "k": "number" }),
                (_, None, Some(Expression::StringLiteral(_) | Expression::TemplateLiteral(_))) => json!({ "k": "string" }),
                (_, None, Some(Expression::BooleanLiteral(_))) => json!({ "k": "boolean" }),
                _ => any(),
            };
            out.push(json!({ "name": name, "type": kind, "optional": p.optional || p.initializer.is_some() }));
        }
        if let Some(rest) = &parameters.rest {
            let kind = match &rest.type_annotation {
                Some(t) => self.of(at, &t.type_annotation, env, 0)?,
                None => json!({ "k": "list", "of": any() }),
            };
            out.push(json!({ "name": "rest", "type": kind, "rest": true }));
        }
        Ok(out)
    }

    /// Type parameters matter only where it is said what a function takes.
    fn own(&self, at: usize, types: Option<&TSTypeParameterDeclaration<'a>>, env: &Env, deep: u32) -> Env {
        if self.signed.get() { self.generic(at, types, env, deep) } else { env.clone() }
    }

    fn generic(&self, at: usize, types: Option<&TSTypeParameterDeclaration<'a>>, env: &Env, deep: u32) -> Env {
        let mut env = env.clone();
        for p in types.iter().flat_map(|t| &t.params) {
            let kind = p.constraint.as_ref().and_then(|c| self.of(at, c, &env, deep + 1).ok()).filter(|k| k["k"] != "any");
            env.insert(p.name.name.to_string(), kind.unwrap_or(json!({ "k": "some" })));
        }
        env
    }

    fn result(&self, at: usize, parameters: &FormalParameters<'a>, t: Option<&TSTypeAnnotation<'a>>, env: &Env, deep: u32) -> Value {
        // What it is given, and what it gives, are not called by the one that calls it.
        let signed = self.signed.get();
        let called = signed && self.called.replace(false);
        self.signed.set(called);
        let of = t.map_or_else(any, |t| self.of(at, &t.type_annotation, env, deep + 1).unwrap_or_else(|_| any()));
        let mut out = json!({ "k": "function", "of": of });
        self.signed.set(false);
        if signed && let Ok(all) = self.list(at, parameters, env, &|_, _| None) {
            out["params"] = all.into();
        }
        self.signed.set(signed);
        self.called.set(self.called.get() || called);
        out
    }

    /// The kind of something by what it is at the beginning, as in `useState(0)`.
    fn begins(&self, at: usize, e: &Expression<'a>) -> Option<Value> {
        // Of a large table nobody needs to know everything.
        self.steps.set(self.steps.get() + 1);
        if self.steps.get() > STEPS {
            return None;
        }
        let kind = |k: &str| Some(json!({ "k": k }));
        match e {
            Expression::ParenthesizedExpression(e) => self.begins(at, &e.expression),
            Expression::TSAsExpression(x) => match x.type_annotation.is_const_type_reference() {
                true => self.begins(at, &x.expression),
                false => self.of(at, &x.type_annotation, &Env::new(), 0).ok(),
            },
            Expression::NumericLiteral(_) => kind("number"),
            Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => kind("string"),
            Expression::BooleanLiteral(_) => kind("boolean"),
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => Some(json!({ "k": "function", "of": any() })),
            Expression::ArrayExpression(a) => {
                let all: Vec<Value> = a.elements.iter().map(|e| self.begins(at, e.as_expression()?)).collect::<Option<_>>()?;
                all.first().filter(|k| all.iter().all(|o| o == *k)).map(|k| json!({ "k": "list", "of": k }))
            }
            Expression::ObjectExpression(o) => Some(with_fields(o.properties.iter().map(|p| match p {
                ObjectPropertyKind::ObjectProperty(p) => Some(json!([p.key.static_name()?, self.begins(at, &p.value).unwrap_or_else(any), false])),
                _ => None,
            }).collect::<Option<Vec<_>>>()?)),
            _ => None,
        }
    }

    /// What `setN` takes in `const [n, setN] = useState(0)`, and the same for `useReducer`.
    fn setter(&self, at: usize, d: &VariableDeclarator<'a>, name: &str, env: &Env) -> Option<Vec<Value>> {
        let BindingPattern::ArrayPattern(p) = &d.id else { return None };
        if p.elements.get(1)?.as_ref()?.get_binding_identifier()?.name != name {
            return None;
        }
        let Expression::CallExpression(c) = d.init.as_ref()?.get_inner_expression() else { return None };
        let first = c.arguments.first().and_then(|a| a.as_expression());
        let kind = match (self.hook(at, c)?, &c.type_arguments) {
            ("useState", Some(t)) => self.of(at, t.params.first()?, env, 0).ok()?,
            ("useState", None) => self.begins(at, first?)?,
            ("useReducer", _) => {
                let Expression::Identifier(id) = first? else { return None };
                let action = self.view.named(at, &id.name)?.iter().find_map(|p| match p {
                    Piece::Function(f) => f.params.items.get(1),
                    Piece::Variable(v) => match v.init.as_ref()?.get_inner_expression() {
                        Expression::ArrowFunctionExpression(f) => f.params.items.get(1),
                        _ => None,
                    },
                    _ => None,
                })?;
                self.of(at, &action.type_annotation.as_ref()?.type_annotation, &Env::new(), 0).ok()?
            }
            _ => return None,
        };
        Some(vec![json!({ "name": "value", "type": kind, "optional": false })])
    }

    /// Which hook of React is called.
    fn hook<'x>(&'x self, at: usize, c: &'x CallExpression<'a>) -> Option<&'x str> {
        match &c.callee {
            Expression::Identifier(id) => self.view.react(at, &id.name),
            Expression::StaticMemberExpression(m) if matches!(&m.object, Expression::Identifier(id) if self.view.all_react(at, &id.name)) => Some(m.property.name.as_str()),
            _ => None,
        }
    }

    /// The functions that something gives, by its type or by what is written there, and what
    /// comes of them. `types` are its own type parameters, `around` has those of its class.
    fn gives<'x>(&self, at: usize, types: Option<&TSTypeParameterDeclaration<'a>>, t: Option<&TSType<'a>>, found: &[&'x Expression<'a>], body: &'x [Statement<'a>], around: &Env) -> (Vec<Given>, BTreeMap<String, &'static str>) {
        let (mut given, mut backs) = (vec![], BTreeMap::new());
        self.signed.set(true);
        self.vague.set(false);
        let env = self.generic(at, types, around, 0);
        if let Some(v) = t.and_then(|t| self.of(at, t, &env, 0).ok()) {
            Self::callable(&v, &[], &mut given);
            self.untied(&env, &mut given, |free, out| if let Ok(v) = t.ok_or(String::new()).and_then(|t| self.of(at, t, free, 0)) { Self::callable(&v, &[], out) });
            for (path, _) in &given {
                let mut all = vec![];
                given_back(&v, path.strip_suffix(&[path.last().filter(|k| k.starts_with('#')).cloned().unwrap_or_default()]).unwrap_or(path), &mut all);
                if let Some(first) = all.first().filter(|a| all.iter().all(|b| *a == b)) {
                    backs.insert(path.join("."), *first);
                }
            }
            // `Record<string, (a: number) => boolean>` says what each of them takes, but not which ones there are.
            if let (true, Some(params)) = (v["k"] == "record", v["of"]["params"].as_array()) {
                for e in found {
                    let Expression::ObjectExpression(o) = e.get_inner_expression() else { continue };
                    for name in o.properties.iter().filter_map(|p| if let ObjectPropertyKind::ObjectProperty(p) = p { p.key.static_name() } else { None }) {
                        add_given(&mut given, &[name.to_string()], params.clone());
                        backs.insert(name.to_string(), asked_for(&v["of"]["of"]));
                    }
                }
            }
        }
        self.signed.set(false);
        let env = self.generic(at, types, around, 0);
        let mut more = vec![];
        self.vague.set(false);
        let all = |env: &Env, out: &mut Vec<Given>| found.iter().for_each(|e| self.written(at, e, body, env, &[], out));
        all(&env, &mut more);
        self.untied(&env, &mut more, all);
        more.retain(|m| given.iter().all(|g: &Given| g.0 != m.0));
        let said = self.said.take();
        for path in more.iter().map(|m| m.0.join(".")) {
            if let Some(back) = said.get(&path) {
                backs.entry(path).or_insert(*back);
            }
        }
        given.extend(more);
        given.retain(|g| !g.1.contains(&Value::Null) && (self.called.get() || !g.0.iter().any(|k| k == CALL)));
        (given, backs)
    }

    /// The functions that those give in turn, as `off` of `off = bus.on(f)`. Their path has a
    /// `()` where something is called.
    fn gives_then<'x>(&self, at: usize, types: Option<&TSTypeParameterDeclaration<'a>>, t: Option<&TSType<'a>>, found: &[&'x Expression<'a>], body: &'x [Statement<'a>], around: &Env) -> (Vec<Given>, BTreeMap<String, &'static str>) {
        let had = (self.steps.replace(0), self.copied.replace(0), self.looks.take(), self.tied.get());
        self.called.set(true);
        let (mut given, backs) = self.gives(at, types, t, found, body, around);
        self.called.set(false);
        self.steps.set(had.0);
        self.copied.set(had.1);
        self.looks.set(had.2);
        self.tied.set(had.3);
        given.retain(|g| g.0.iter().any(|k| k == CALL));
        // Of very many each would be called too seldom to say anything.
        if given.len() > MOST {
            given.retain(|g| g.0.last().is_some_and(|k| k == CALL));
        }
        given.truncate(if given.len() > MOST { 0 } else { MOST });
        (given, backs)
    }

    /// `set<K extends keyof State>(k: K): (v: State[K]) => void`: what it takes depends on what was
    /// given before, and the type alone does not say on what. The same goes for a type parameter of
    /// the class and for `T extends "a" ? number : string`. Such functions are not called.
    fn untied(&self, env: &Env, given: &mut [Given], again: impl Fn(&Env, &mut Vec<Given>)) {
        let several = |k: &Value| k["k"] == "or";
        let (vague, mut other) = (self.vague.get(), vec![]);
        let tied = env.values().any(several);
        if tied {
            let free: Env = env.iter().map(|(name, k)| (name.clone(), if several(k) { json!({ "k": "some" }) } else { k.clone() })).collect();
            again(&free, &mut other);
        }
        for g in given.iter_mut().filter(|g| !g.1.contains(&Value::Null)) {
            if tied && !other.contains(g) || vague && Value::from(g.1.clone()).to_string().contains("\"k\":\"any\"") {
                g.1 = vec![Value::Null];
                self.tied.set(true);
            }
        }
    }

    /// The functions in a value of this kind that can be called.
    fn callable(v: &Value, path: &[String], out: &mut Vec<Given>) {
        match v["k"].as_str() {
            Some("function") => {
                if let Some(all) = v["params"].as_array() {
                    add_given(out, path, all.clone());
                }
                for (n, all) in v["ways"].as_array().into_iter().flatten().enumerate() {
                    add_given(out, &[path, &[format!("#{}", n + 2)]].concat(), all.as_array().cloned().unwrap_or_default());
                }
                Self::callable(&v["more"], path, out);
                // What is not called itself has no `params`, and neither has what comes of it.
                if !path.iter().any(|k| k == CALL) {
                    let of = if v["of"]["k"] == "promise" { &v["of"]["of"] } else { &v["of"] };
                    Self::callable(of, &[path, &[CALL.to_string()]].concat(), out);
                }
            }
            Some("or") => v["of"].as_array().into_iter().flatten().for_each(|v| Self::callable(v, path, out)),
            Some("tuple") if shallow(path) => v["of"].as_array().into_iter().flatten().enumerate().for_each(|(n, v)| Self::callable(v, &[path, &[n.to_string()]].concat(), out)),
            _ if shallow(path) => for f in fields(v).into_iter().flatten().filter(|f| f[0] != MORE) {
                Self::callable(&f[1], &[path, &[f[0].as_str().unwrap_or_default().to_string()]].concat(), out);
            },
            _ => {}
        }
    }

    /// The same for what is written there, if all parameters have types. `body` is where names
    /// are looked up.
    fn written<'x>(&self, at: usize, e: &'x Expression<'a>, body: &'x [Statement<'a>], env: &Env, path: &[String], out: &mut Vec<Given>) {
        let (all, deep) = self.looks.get();
        if all > 2000 || deep > 20 {
            return;
        }
        self.looks.set((all + 1, deep + 1));
        self.written_there(at, e, body, env, path, out);
        self.looks.set((self.looks.get().0, deep));
    }

    fn written_there<'x>(&self, at: usize, e: &'x Expression<'a>, body: &'x [Statement<'a>], env: &Env, path: &[String], out: &mut Vec<Given>) {
        let add = |params: &FormalParameters<'a>, types: Option<&TSTypeParameterDeclaration<'a>>, back: Option<&TSTypeAnnotation<'a>>, out: &mut Vec<Given>| {
            let back = back.and_then(|t| self.of(at, &t.type_annotation, &self.generic(at, types, env, 0), 0).ok()).map_or("unknown", |v| asked_for(&v));
            self.says(path, back);
            let told = params.items.iter().all(|p| p.type_annotation.is_some() || p.initializer.is_some()) && params.rest.as_ref().is_none_or(|r| r.type_annotation.is_some());
            match self.list(at, params, &self.generic(at, types, env, 0), &|_, _| None) {
                Ok(all) if told => add_given(out, path, all),
                _ => add_given(out, path, vec![Value::Null]),
            }
        };
        match e.get_inner_expression() {
            Expression::ArrowFunctionExpression(f) => {
                add(&f.params, f.type_parameters.as_deref(), f.return_type.as_deref(), out);
                self.written_inside(at, (f.type_parameters.as_deref(), f.return_type.as_deref(), &f.body, f.expression), body, env, path, out);
            }
            Expression::FunctionExpression(f) => {
                add(&f.params, f.type_parameters.as_deref(), f.return_type.as_deref(), out);
                if let Some(own) = &f.body {
                    self.written_inside(at, (f.type_parameters.as_deref(), f.return_type.as_deref(), own, false), body, env, path, out);
                }
            }
            Expression::Identifier(id) => for s in body {
                match s {
                    Statement::FunctionDeclaration(f) if f.id.as_ref().is_some_and(|n| n.name == id.name) => {
                        add(&f.params, f.type_parameters.as_deref(), f.return_type.as_deref(), out);
                        if let Some(own) = &f.body {
                            self.written_inside(at, (f.type_parameters.as_deref(), f.return_type.as_deref(), own, false), body, env, path, out);
                        }
                    }
                    Statement::VariableDeclaration(v) => for d in &v.declarations {
                        if let Some(params) = self.setter(at, d, &id.name, env) {
                            add_given(out, path, params);
                        }
                        let own = d.id.get_binding_identifier().is_some_and(|n| n.name == id.name);
                        if let Some(t) = d.type_annotation.as_ref().filter(|_| own) {
                            let was = self.signed.replace(true);
                            if let Ok(v) = self.of(at, &t.type_annotation, env, 0) {
                                Self::callable(&v, path, out);
                            }
                            self.signed.set(was);
                        }
                        if own
                            && let Some(init) = d.init.as_ref().filter(|i| !matches!(i.get_inner_expression(), Expression::Identifier(_)))
                        {
                            // Its type goes before what is written there.
                            let mut more = vec![];
                            self.written(at, init, body, env, path, &mut more);
                            more.retain(|m| out.iter().all(|o| o.0 != m.0));
                            out.extend(more);
                        }
                    },
                    // `run.cancel = () => ...`
                    Statement::ExpressionStatement(e) if shallow(path) => if let Expression::AssignmentExpression(a) = &e.expression
                        && let AssignmentTarget::StaticMemberExpression(m) = &a.left
                        && matches!(m.object.get_inner_expression(), Expression::Identifier(o) if o.name == id.name)
                    {
                        let mut more = vec![];
                        self.written(at, &a.right, body, env, &[path, &[m.property.name.to_string()]].concat(), &mut more);
                        more.retain(|m| out.iter().all(|o| o.0 != m.0));
                        out.extend(more);
                    },
                    _ => {}
                }
            },
            // `useCallback(f, [])` is `f`.
            Expression::CallExpression(c) => if let Some(f) = c.arguments.first().and_then(|a| a.as_expression()) {
                match (self.hook(at, c), f.get_inner_expression()) {
                    (Some("useCallback"), f) => self.written(at, f, body, env, path, out),
                    (Some("useMemo"), Expression::ArrowFunctionExpression(f)) => {
                        let mut all = Returned { found: vec![] };
                        match f.body.statements.first() {
                            Some(Statement::ExpressionStatement(e)) if f.expression => all.found.push(&e.expression),
                            _ => all.statements(&f.body.statements),
                        }
                        all.found.into_iter().for_each(|e| self.written(at, e, body, env, path, out));
                    }
                    _ => {}
                }
            },
            Expression::ArrayExpression(a) if shallow(path) => for (n, e) in a.elements.iter().enumerate() {
                if let Some(e) = e.as_expression() {
                    self.written(at, e, body, env, &[path, &[n.to_string()]].concat(), out);
                }
            },
            Expression::ObjectExpression(o) if shallow(path) => for p in &o.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = p
                    && let Some(name) = p.key.static_name().filter(|_| p.kind == PropertyKind::Init)
                {
                    self.written(at, &p.value, body, env, &[path, &[name.to_string()]].concat(), out);
                }
            },
            _ => {}
        }
    }

    /// Notes what comes of a function. Two that are not the same say nothing.
    fn says(&self, path: &[String], back: &'static str) {
        let mut all = self.said.borrow_mut();
        let was = all.entry(path.join(".")).or_insert(back);
        if *was != back {
            *was = "unknown";
        }
    }

    /// What a function gives that is written there, by the type of that or by what it returns.
    fn written_inside<'x>(&self, at: usize, (types, back, own, short): Within<'x, 'a>, body: &'x [Statement<'a>], env: &Env, path: &[String], out: &mut Vec<Given>) {
        if !self.called.get() || path.iter().any(|k| k == CALL) {
            return;
        }
        let (path, env) = ([path, &[CALL.to_string()]].concat(), self.generic(at, types, env, 0));
        if let Some(t) = back {
            self.called.set(false);
            let was = self.signed.replace(true);
            if let Ok(v) = self.of(at, &t.type_annotation, &env, 0) {
                let (v, mut all) = (if v["k"] == "promise" { &v["of"] } else { &v }, vec![]);
                Self::callable(v, &path, &mut all);
                for (one, params) in all {
                    let mut backs = vec![];
                    given_back(v, &one[path.len()..], &mut backs);
                    self.says(&one, backs.first().copied().filter(|a| backs.iter().all(|b| a == b)).unwrap_or("unknown"));
                    add_given(out, &one, params);
                }
            }
            self.signed.set(was);
            self.called.set(true);
            return;
        }
        let mut all = Returned { found: vec![] };
        match own.statements.first() {
            Some(Statement::ExpressionStatement(e)) if short => all.found.push(&e.expression),
            _ => all.statements(&own.statements),
        }
        for e in all.found {
            let had = out.len();
            self.written(at, e, &own.statements, &env, &path, out);
            // It may be one from around it.
            if out.len() == had {
                self.written(at, e, body, &env, &path, out);
            }
        }
    }

    fn of(&self, at: usize, t: &TSType<'a>, env: &Env, deep: u32) -> Result<Value, Why> {
        // `[T, T]` in itself doubles with every step.
        self.kind(at, t, env, deep).and_then(|v| if parts(&v, PARTS) < PARTS { Ok(v) } else { Err(LARGE.into()) })
    }

    fn kind(&self, at: usize, t: &TSType<'a>, env: &Env, deep: u32) -> Result<Value, Why> {
        self.steps.set(self.steps.get() + 1);
        if self.steps.get() > STEPS || deep > 30 {
            return Err(LARGE.into());
        }
        let of = |t: &TSType<'a>| self.of(at, t, env, deep + 1);
        let kind = |k: &str| Ok(json!({ "k": k }));
        match t {
            TSType::TSNumberKeyword(_) => kind("number"),
            TSType::TSStringKeyword(_) | TSType::TSTemplateLiteralType(_) => kind("string"),
            TSType::TSBooleanKeyword(_) | TSType::TSTypePredicate(_) => kind("boolean"),
            TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_) => kind("any"),
            // No text and no number.
            TSType::TSObjectKeyword(_) => Ok(json!({ "k": "record", "of": { "k": "any" }, "object": true })),
            TSType::TSConditionalType(_) => {
                self.vague.set(true);
                kind("any")
            }
            TSType::TSNullKeyword(_) => kind("null"),
            TSType::TSUndefinedKeyword(_) | TSType::TSVoidKeyword(_) => kind("undefined"),
            TSType::TSBigIntKeyword(_) => kind("bigint"),
            TSType::TSLiteralType(l) => match &l.literal {
                TSLiteral::StringLiteral(s) => Ok(is(s.value.as_str().into())),
                TSLiteral::NumericLiteral(n) => Ok(is(plain(n.value))),
                TSLiteral::BooleanLiteral(b) => Ok(is(b.value.into())),
                TSLiteral::TemplateLiteral(_) => kind("string"),
                TSLiteral::BigIntLiteral(_) => kind("bigint"),
                TSLiteral::UnaryExpression(u) => match &u.argument {
                    Expression::NumericLiteral(n) => Ok(is(plain(-n.value))),
                    _ => kind("number"),
                },
            },
            TSType::TSArrayType(a) => Ok(json!({ "k": "list", "of": of(&a.element_type)? })),
            TSType::TSTupleType(t) => {
                let all: Result<Vec<_>, Why> = t.element_types.iter().map(|e| match e {
                    TSTupleElement::TSOptionalType(o) => of(&o.type_annotation),
                    TSTupleElement::TSRestType(_) => Err("the type of a parameter is not supported".into()),
                    e => match e.to_ts_type() {
                        TSType::TSNamedTupleMember(m) => m.element_type.as_ts_type().map_or(Err("the type of a parameter is not supported".into()), of),
                        t => of(t),
                    },
                }).collect();
                Ok(json!({ "k": "tuple", "of": all? }))
            }
            TSType::TSParenthesizedType(p) => of(&p.type_annotation),
            TSType::TSUnionType(u) => {
                let all: Vec<_> = u.types.iter().map(of).collect();
                let good: Vec<Value> = all.iter().flatten().cloned().collect();
                match all.into_iter().find_map(|r| r.err()) {
                    Some(why) => Err(why),
                    None => Ok(json!({ "k": "or", "of": good })),
                }
            }
            TSType::TSIntersectionType(i) => {
                // `P & (A | B)` is `P & A | P & B`.
                let mut all: Vec<Vec<Value>> = vec![vec![]];
                for t in &i.types {
                    let v = self.whole(of(t)?, deep)?;
                    if v["k"] == "cut" {
                        return Ok(v);
                    }
                    let ways: Option<Vec<&Vec<Value>>> = match v["of"].as_array() {
                        Some(ways) if v["k"] == "or" => ways.iter().map(fields).collect(),
                        _ => fields(&v).map(|f| vec![f]),
                    };
                    let ways = ways.filter(|w| w.len() * all.len() <= 16).ok_or("the type of a parameter is not supported")?;
                    all = all.iter().flat_map(|a| ways.iter().map(|w| [&a[..], &w[..]].concat())).collect();
                }
                let mut all: Vec<Value> = all.into_iter().map(joined).collect();
                match all.len() {
                    1 => Ok(all.remove(0)),
                    _ => Ok(json!({ "k": "or", "of": all })),
                }
            }
            TSType::TSTypeLiteral(l) => self.members(at, &l.members, env, deep),
            TSType::TSFunctionType(f) => Ok(self.result(at, &f.params, Some(&f.return_type), &self.generic(at, f.type_parameters.as_deref(), env, deep), deep)),
            TSType::TSTypeOperatorType(o) => {
                let v = of(&o.type_annotation)?;
                let v = if o.operator == TSTypeOperatorOperator::Keyof { self.whole(v, deep)? } else { v };
                match o.operator {
                    TSTypeOperatorOperator::Keyof if v["k"] == "cut" => Ok(v),
                    TSTypeOperatorOperator::Keyof => match fields(&v) {
                        Some(all) if !all.is_empty() => Ok(json!({ "k": "or", "of": all.iter().map(|f| if f[0] == MORE { json!({ "k": "string" }) } else { is(f[0].clone()) }).collect::<Vec<_>>() })),
                        _ => kind("string"),
                    },
                    _ => Ok(v),
                }
            }
            TSType::TSIndexedAccessType(i) => {
                let (object, key) = (self.whole(of(&i.object_type)?, deep)?, self.whole(of(&i.index_type)?, deep)?);
                if let Some(keys) = names(&key) {
                    let one = |v: &Value| Some(fields(v)?.iter().filter(|f| keys.iter().any(|k| f[0] == **k)).map(|f| with_nothing(&f[1], &f[2])).collect::<Vec<_>>());
                    let all: Option<Vec<Vec<Value>>> = match object["of"].as_array() {
                        Some(all) if object["k"] == "or" => all.iter().map(one).collect(),
                        _ => one(&object).map(|v| vec![v]),
                    };
                    if let Some(all) = all {
                        let flat = all.concat().into_iter().flat_map(|v| if v["k"] == "or" { v["of"].as_array().cloned().unwrap_or_default() } else { vec![v] }).collect();
                        return Ok(one_of(flat).unwrap_or_else(any));
                    }
                }
                match object["k"].as_str() {
                    Some("list" | "record") => Ok(object["of"].clone()),
                    Some("cut") => Ok(object),
                    Some("tuple") => Ok(json!({ "k": "or", "of": object["of"] })),
                    _ => {
                        self.vague.set(true);
                        Ok(any())
                    }
                }
            }
            TSType::TSTypeQuery(q) => self.query(at, q),
            TSType::TSMappedType(m) => {
                let keys = self.whole(of(&m.constraint)?, deep)?;
                if keys["k"] == "cut" {
                    return Ok(keys);
                }
                let mut env = env.clone();
                // `{ [K in keyof State]: (v: State[K]) => void }` is something else for each of them.
                if let (Some(names), Some(t)) = (names(&keys).filter(|n| n.len() <= 20), &m.type_annotation) {
                    let missing = matches!(m.optional, Some(TSMappedTypeModifierOperator::True | TSMappedTypeModifierOperator::Plus));
                    let all: Result<Vec<Value>, Why> = names.into_iter().map(|k| {
                        env.insert(m.key.name.to_string(), json!({ "k": "is", "v": k }));
                        Ok(json!([k, self.of(at, t, &env, deep + 1)?, missing]))
                    }).collect();
                    return Ok(with_fields(all?));
                }
                env.insert(m.key.name.to_string(), json!({ "k": "string" }));
                let value = m.type_annotation.as_ref().map_or_else(|| Ok(any()), |t| self.of(at, t, &env, deep + 1))?;
                let missing = matches!(m.optional, Some(TSMappedTypeModifierOperator::True | TSMappedTypeModifierOperator::Plus));
                match names(&keys) {
                    Some(keys) => Ok(with_fields(keys.into_iter().map(|k| json!([k, value, missing])))),
                    None => Ok(json!({ "k": "record", "of": value })),
                }
            }
            TSType::TSTypeReference(r) => {
                let given = given(t);
                match &r.type_name {
                    TSTypeName::IdentifierReference(id) => self.reference(at, &id.name, &given, env, deep),
                    _ => match self.of_react(at, &r.type_name) {
                        Some(name) => self.drawn(at, name, &given, env, deep),
                        None => Err("the type of a parameter is not supported".into()),
                    },
                }
            }
            _ => Err("the type of a parameter is not supported".into()),
        }
    }

    /// The name of a type of React, however it is written.
    fn of_react<'t>(&'t self, at: usize, name: &'t TSTypeName<'a>) -> Option<&'t str> {
        match name {
            TSTypeName::IdentifierReference(id) => self.view.react(at, &id.name),
            TSTypeName::QualifiedName(q) => match &q.left {
                TSTypeName::IdentifierReference(id) if self.view.all_react(at, &id.name) => Some(&q.right.name),
                // These are known without an import.
                TSTypeName::IdentifierReference(id) if ["React", "JSX"].contains(&id.name.as_str()) && !self.view.outline(at)?.imports.contains_key(id.name.as_str()) && self.view.named(at, &id.name).is_none() => Some(&q.right.name),
                TSTypeName::QualifiedName(q) if q.right.name == "JSX" => match &q.left {
                    TSTypeName::IdentifierReference(id) if self.view.all_react(at, &id.name) => Some("Element"),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    fn component(&self, at: usize, t: &TSType<'a>) -> bool {
        matches!(t, TSType::TSTypeReference(r) if self.of_react(at, &r.type_name).is_some_and(|n| ["FC", "FunctionComponent", "VFC"].contains(&n)))
    }

    fn with_children(&self, props: Value) -> Result<Value, Why> {
        let all = fields(&props).ok_or("the type of a parameter is not supported")?;
        let children = [json!(["children", { "k": "node" }, true])];
        Ok(with_fields(children.into_iter().filter(|c| !all.iter().any(|f| f[0] == c[0])).chain(all.iter().cloned())))
    }

    /// Types of React, as far as they say what a component is given.
    fn drawn(&self, at: usize, name: &str, given: &[&TSType<'a>], env: &Env, deep: u32) -> Result<Value, Why> {
        let kind = |k: &str| json!({ "k": k });
        let style = || json!({ "k": "object", "fields": [["color", kind("string"), true], ["width", kind("number"), true], [MORE, { "k": "more", "css": true }, true]] });
        if let (true, Some(TSType::TSTypeQuery(q))) = (name.starts_with("ComponentProps"), given.first())
            && let TSTypeQueryExprName::IdentifierReference(id) = &q.expr_name
            && (self.view.named(at, &id.name).is_some() || self.view.import(at, &id.name).is_ok())
        {
            return Err("the type of a parameter is not supported".into());
        }
        match name {
            "ReactNode" | "ReactChild" | "ReactFragment" => Ok(kind("node")),
            "ReactElement" | "Element" => Ok(kind("element")),
            "FC" | "FunctionComponent" | "ComponentType" | "ElementType" | "VFC" => Ok(kind("component")),
            "Ref" | "ForwardedRef" | "RefObject" | "MutableRefObject" | "LegacyRef" | "RefCallback" => Ok(kind("ref")),
            "Key" => Ok(json!({ "k": "or", "of": [kind("string"), kind("number")] })),
            "CSSProperties" => Ok(json!({ "k": "object", "fields": [["color", kind("string"), true], ["width", kind("number"), true], [MORE, { "k": "more", "css": true }, true]] })),
            "PropsWithChildren" => self.with_children(self.whole(given.first().map_or_else(|| Ok(with_fields([])), |t| self.of(at, t, env, deep + 1))?, deep)?),
            "ReactEventHandler" => Ok(json!({ "k": "function", "of": kind("undefined") })),
            _ if name.ends_with("EventHandler") => Ok(json!({ "k": "function", "of": kind("undefined") })),
            _ if name.ends_with("HTMLAttributes") || ["HTMLProps", "SVGProps", "SVGAttributes", "ComponentProps", "ComponentPropsWithoutRef"].contains(&name) => Ok(json!({ "k": "object", "fields": [
                ["children", kind("node"), true], ["className", kind("string"), true], ["disabled", kind("boolean"), true], ["id", kind("string"), true],
                ["onClick", { "k": "function", "of": kind("undefined") }, true], ["style", style(), true], ["title", kind("string"), true], [MORE, { "k": "more" }, true],
            ] })),
            _ if name.ends_with("Event") => Ok(unmade(format!("a parameter has the type `{name}`"), name)),
            _ => Err(format!("the type `{name}` of a parameter comes from a package")),
        }
    }

    /// What `cva(base, { variants })` can be asked for.
    fn variants(&self, at: usize, t: &TSType<'a>) -> Option<Value> {
        fn field<'x, 'a>(e: &'x Expression<'a>, name: &str) -> Option<&'x Expression<'a>> {
            let Expression::ObjectExpression(o) = e.get_inner_expression() else { return None };
            o.properties.iter().find_map(|p| match p {
                ObjectPropertyKind::ObjectProperty(p) if p.key.static_name().is_some_and(|n| n == name) => Some(&p.value),
                _ => None,
            })
        }
        fn keys(e: &Expression) -> Vec<String> {
            let Expression::ObjectExpression(o) = e.get_inner_expression() else { return vec![] };
            o.properties.iter().filter_map(|p| match p {
                ObjectPropertyKind::ObjectProperty(p) => p.key.static_name().map(|n| n.to_string()),
                _ => None,
            }).collect()
        }
        let TSType::TSTypeQuery(q) = t else { return None };
        let TSTypeQueryExprName::IdentifierReference(id) = &q.expr_name else { return None };
        let (at, name) = match self.view.named(at, &id.name) {
            Some(_) => (at, id.name.to_string()),
            None => self.view.import(at, &id.name).ok()?,
        };
        let Some(Piece::Variable(v)) = self.view.named(at, &name)?.first() else { return None };
        let Expression::CallExpression(c) = v.init.as_ref()?.get_inner_expression() else { return None };
        let all = field(c.arguments.get(1)?.as_expression()?, "variants")?;
        Some(with_fields(keys(all).into_iter().filter_map(|name| {
            let kinds: Vec<Value> = keys(field(all, &name)?).into_iter().map(|k| match k.as_str() {
                "true" => is(true.into()),
                "false" => is(false.into()),
                _ => is(k.parse::<u32>().map_or_else(|_| k.clone().into(), Value::from)),
            }).chain([json!({ "k": "null" })]).collect();
            Some(json!([name, { "k": "or", "of": kinds }, true]))
        })))
    }

    /// `typeof LEVELS`, for a list or an object that is written there.
    fn query(&self, at: usize, q: &TSTypeQuery<'a>) -> Result<Value, Why> {
        let no = || "the type of a parameter is not supported".to_string();
        let TSTypeQueryExprName::IdentifierReference(id) = &q.expr_name else { return Err(no()) };
        let (at, name) = match self.view.named(at, &id.name) {
            Some(_) => (at, id.name.to_string()),
            None => self.view.import(at, &id.name)?,
        };
        let Some(Piece::Variable(v)) = self.view.named(at, &name).and_then(|p| p.first()) else { return Err(no()) };
        let mut e = v.init.as_ref().ok_or_else(no)?;
        while let Expression::TSAsExpression(x) = e {
            e = &x.expression;
        }
        let literal = |e: &Expression| match e {
            Expression::StringLiteral(s) => is(s.value.as_str().into()),
            Expression::NumericLiteral(n) => is(plain(n.value)),
            Expression::BooleanLiteral(b) => is(b.value.into()),
            _ => any(),
        };
        match e {
            Expression::ArrayExpression(a) => Ok(json!({ "k": "tuple", "of": a.elements.iter().map(|e| e.as_expression().map_or_else(any, literal)).collect::<Vec<_>>() })),
            Expression::ObjectExpression(o) => Ok(with_fields(o.properties.iter().filter_map(|p| match p {
                ObjectPropertyKind::ObjectProperty(p) => Some(json!([p.key.static_name()?, literal(&p.value), false])),
                _ => None,
            }))),
            _ => Err(no()),
        }
    }

    fn members(&self, at: usize, all: &[TSSignature<'a>], env: &Env, deep: u32) -> Result<Value, Why> {
        let (mut out, mut record, mut call) = (vec![], None, None::<Value>);
        let named = |key: &PropertyKey| key.static_name().map(|n| n.to_string()).ok_or("the type of a parameter is not supported".to_string());
        for m in all {
            match m {
                TSSignature::TSPropertySignature(p) => {
                    // Whatever cannot be made here matters only if somebody reads it.
                    let kind = match p.type_annotation.as_ref().map_or_else(|| Ok(any()), |t| self.of(at, &t.type_annotation, env, deep + 1)) {
                        Err(why) if why != LARGE => json!({ "k": "cut", "why": why, "flat": true }),
                        kind => kind?,
                    };
                    out.push(json!([named(&p.key)?, kind, p.optional]));
                }
                TSSignature::TSMethodSignature(p) => out.push(json!([named(&p.key)?, self.result(at, &p.params, p.return_type.as_deref(), &self.own(at, p.type_parameters.as_deref(), env, deep), deep), p.optional])),
                TSSignature::TSIndexSignature(i) => record = Some(self.of(at, &i.type_annotation.type_annotation, env, deep + 1)?),
                // Such as `interface Debounced { (x: number): void; cancel(): void }`.
                TSSignature::TSCallSignatureDeclaration(c) if self.signed.get() => {
                    let own = self.result(at, &c.params, c.return_type.as_deref(), &self.own(at, c.type_parameters.as_deref(), env, deep), deep);
                    match &mut call {
                        Some(call) => one_more(call, &own),
                        None => call = Some(own),
                    }
                }
                TSSignature::TSCallSignatureDeclaration(c) => return Ok(self.result(at, &c.params, c.return_type.as_deref(), &self.own(at, c.type_parameters.as_deref(), env, deep), deep)),
                TSSignature::TSConstructSignatureDeclaration(_) => return Err("the type of a parameter is not supported".into()),
            }
        }
        if self.signed.get() {
            // A caller may use any of several signatures.
            let mut all: Vec<Value> = vec![];
            for f in std::mem::take(&mut out) {
                match all.iter_mut().find(|o| o[0] == f[0] && o[1]["k"] == "function" && f[1]["k"] == "function") {
                    Some(o) => one_more(&mut o[1], &f[1]),
                    None => all.push(f),
                }
            }
            out = all;
        }
        if let Some(mut call) = call {
            call["more"] = with_fields(out);
            return Ok(call);
        }
        match record {
            Some(of) if out.is_empty() => Ok(json!({ "k": "record", "of": of })),
            _ => Ok(with_fields(out)),
        }
    }

    fn reference(&self, at: usize, name: &str, given: &[&TSType<'a>], env: &Env, deep: u32) -> Result<Value, Why> {
        if let Some(v) = env.get(name) {
            self.copied.set(self.copied.get() + parts(v, PARTS));
            if self.copied.get() > 10 * PARTS {
                return Err(LARGE.into());
            }
            return Ok(v.clone());
        }
        if let Some(own) = self.view.react(at, name) {
            return self.drawn(at, own, given, env, deep);
        }
        match self.view.package(at, name) {
            Some(("class-variance-authority", "VariantProps")) => return Ok(given.first().and_then(|t| self.variants(at, t)).unwrap_or_else(|| with_fields([]))),
            Some(("clsx", "ClassValue") | ("tailwind-merge", "ClassNameValue")) => return Ok(json!({ "k": "or", "of": [{ "k": "string" }, { "k": "undefined" }, is(false.into()), { "k": "list", "of": { "k": "string" } }] })),
            _ => {}
        }
        let of = |n: usize| given.get(n).map_or_else(|| Ok(any()), |t| self.of(at, t, env, deep + 1));
        let place = match self.view.named(at, name) {
            Some(_) => Some((at, name.to_string())),
            None if self.view.outline(at).is_some_and(|o| o.imports.contains_key(name)) => Some(self.view.import(at, name).map_err(|_| format!("the type `{name}` of a parameter comes from a package"))?),
            None => None,
        };
        let Some((at, name)) = place else { return self.standard(name, &|n| of(n).and_then(|v| if WHOLE.contains(&name) { self.whole(v, deep) } else { Ok(v) })) };
        // Types that contain themselves have to end somewhere.
        let here = (at, name);
        if self.open.borrow().iter().filter(|n| **n == here).count() >= self.nested.0 || deep > self.nested.1 && self.object(&here) {
            let mut v = unmade(LARGE.into(), "");
            if !self.object(&here) {
                // It may be a text just as well, so nothing can stand there instead.
                v["flat"] = true.into();
            }
            let given: Result<Vec<Value>, Why> = given.iter().map(|t| self.of(at, t, env, deep + 1)).collect();
            let key = json!([here.0, here.1, given?]).to_string();
            // In `N<N<T>>` the name of a type holds another one, and so on without an end.
            if key.len() < NAME {
                v["type"] = key.as_str().into();
                self.wanted.borrow_mut().insert(key);
            }
            return Ok(v);
        }
        self.open.borrow_mut().push(here.clone());
        let given: Result<Vec<Value>, Why> = given.iter().map(|t| self.of(at, t, env, deep + 1)).collect();
        let found = given.and_then(|given| self.declared(here, &given, deep));
        self.open.borrow_mut().pop();
        found
    }

    /// The type itself, if it was only to be looked up later. What is made of it needs that.
    fn whole(&self, v: Value, deep: u32) -> Result<Value, Why> {
        if v["k"] == "or" {
            let all: Result<Vec<Value>, Why> = v["of"].as_array().into_iter().flatten().map(|v| self.whole(v.clone(), deep + 1)).collect();
            let flat = all?.into_iter().flat_map(|v| if v["k"] == "or" { v["of"].as_array().cloned().unwrap_or_default() } else { vec![v] }).collect();
            return Ok(one_of(flat).unwrap_or(v));
        }
        let Some((here, given)) = v["type"].as_str().and_then(looked_up) else { return Ok(v) };
        if deep > 20 || self.open.borrow().iter().filter(|n| **n == here).count() > 1 {
            return Ok(unmade(LARGE.into(), ""));
        }
        self.open.borrow_mut().push(here.clone());
        let found = self.declared(here, &given, deep + 1);
        self.open.borrow_mut().pop();
        found.and_then(|v| self.whole(v, deep + 1))
    }

    /// All types that are looked up later, by their names.
    fn types(&self) -> Result<Value, Why> {
        let mut out = serde_json::Map::new();
        loop {
            let next = self.wanted.borrow_mut().pop_first();
            let Some(key) = next else { return Ok(out.into()) };
            let Some((here, given)) = looked_up(&key).filter(|_| !out.contains_key(&key)) else { continue };
            self.steps.set(0);
            self.copied.set(0);
            self.open.replace(vec![here.clone()]);
            let v = match self.declared(here, &given, 0) {
                // It matters as soon as one is made.
                Err(why) if why != LARGE => json!({ "k": "cut", "why": why, "flat": true }),
                v => v?,
            };
            out.insert(key, v);
            if out.len() > 200 || out.values().map(|v| parts(v, PARTS)).sum::<usize>() > 3 * PARTS {
                return Err(LARGE.into());
            }
        }
    }

    /// Whether a type is one with parts, and not only another name for a few texts.
    fn object(&self, (at, name): &Name) -> bool {
        self.view.named(*at, name).into_iter().flatten().any(|p| match p {
            Piece::Other(Declaration::TSInterfaceDeclaration(_)) => true,
            Piece::Other(Declaration::TSTypeAliasDeclaration(t)) => matches!(t.type_annotation, TSType::TSTypeLiteral(_) | TSType::TSIntersectionType(_) | TSType::TSArrayType(_) | TSType::TSTupleType(_) | TSType::TSMappedType(_)),
            _ => false,
        })
    }

    fn declared(&self, (at, name): Name, given: &[Value], deep: u32) -> Result<Value, Why> {
        let bind = |types: Option<&TSTypeParameterDeclaration<'a>>| -> Result<Env, Why> {
            let mut out = Env::new();
            for (n, p) in types.iter().flat_map(|t| &t.params).enumerate() {
                let kind = match (given.get(n), &p.default) {
                    (None, Some(d)) => self.of(at, d, &out, deep + 1)?,
                    (given, _) => given.cloned().unwrap_or_else(any),
                };
                out.insert(p.name.name.to_string(), kind);
            }
            Ok(out)
        };
        let mut all = vec![];
        for piece in self.view.named(at, &name).into_iter().flatten() {
            match piece {
                Piece::Other(Declaration::TSTypeAliasDeclaration(t)) => return self.of(at, &t.type_annotation, &bind(t.type_parameters.as_deref())?, deep + 1),
                Piece::Other(Declaration::TSInterfaceDeclaration(i)) => {
                    let env = bind(i.type_parameters.as_deref())?;
                    for e in &i.extends {
                        let given: Vec<&TSType<'a>> = e.type_arguments.iter().flat_map(|a| &a.params).collect();
                        let more = match &e.expression {
                            Expression::Identifier(id) => self.reference(at, &id.name, &given, &env, deep + 1)?,
                            Expression::StaticMemberExpression(m) if matches!(&m.object, Expression::Identifier(id) if self.view.all_react(at, &id.name) || id.name == "React") => self.drawn(at, &m.property.name, &given, &env, deep + 1)?,
                            _ => return Err("the type of a parameter is not supported".into()),
                        };
                        let more = self.whole(more, deep)?;
                        if more["k"] == "cut" {
                            return Ok(more);
                        }
                        all.extend(fields(&more).into_iter().flatten().cloned());
                    }
                    let own = self.members(at, &i.body.body, &env, deep)?;
                    match fields(&own) {
                        Some(own) => all.extend(own.iter().cloned()),
                        None => return Ok(own),
                    }
                }
                Piece::Other(Declaration::TSEnumDeclaration(e)) => {
                    let own = |name: &str| e.body.members.iter().any(|m| m.id.static_name() == name);
                    let of: Vec<_> = members(e)?.into_iter().filter(|m| own(&m.0)).map(|m| is(m.1)).collect();
                    return Ok(json!({ "k": "or", "of": of }));
                }
                Piece::Class(_) => {
                    let mut v = unmade(format!("a parameter is an object of the class `{name}`"), &name);
                    v["class"] = json!([at, name]);
                    // One of a class may also stand where one of its parent is wanted.
                    let (mut top, mut steps) = ((at, name.clone()), 0);
                    while let Some(up) = self.view.parent(&top).filter(|_| steps < 20) {
                        (top, steps) = (up, steps + 1);
                    }
                    v["group"] = format!("{} {}", top.0, top.1).into();
                    return Ok(v);
                }
                _ => return Err("the type of a parameter is not supported".into()),
            }
        }
        Ok(with_fields(all))
    }

    /// Types that come with the language.
    fn standard(&self, name: &str, of: &dyn Fn(usize) -> Result<Value, Why>) -> Result<Value, Why> {
        let kind = |k: &str| Ok(json!({ "k": k }));
        // The same fields, all of them optional or none.
        let all = |v: Value, missing: bool| match fields(&v) {
            Some(all) => with_fields(all.iter().map(|f| json!([f[0], f[1], missing]))),
            None => v,
        };
        match name {
            "Array" | "ReadonlyArray" | "Iterable" | "ArrayLike" => Ok(json!({ "k": "list", "of": of(0)? })),
            "Record" => {
                let (keys, value) = (of(0)?, of(1)?);
                if keys["k"] == "cut" {
                    return Ok(keys);
                }
                Ok(match names(&keys) {
                    Some(keys) => with_fields(keys.into_iter().map(|k| json!([k, value, false]))),
                    None => json!({ "k": "record", "of": value }),
                })
            }
            "Map" | "ReadonlyMap" => Ok(json!({ "k": "map", "key": of(0)?, "of": of(1)? })),
            "Set" | "ReadonlySet" => Ok(json!({ "k": "set", "of": of(0)? })),
            "Date" => kind("date"),
            "RegExp" => kind("regexp"),
            "Error" => kind("error"),
            "VoidFunction" => Ok(match self.signed.get() {
                true => json!({ "k": "function", "of": { "k": "undefined" }, "params": [] }),
                false => json!({ "k": "function", "of": { "k": "undefined" } }),
            }),
            "Function" => Ok(json!({ "k": "function", "of": any() })),
            "PropertyKey" => kind("string"),
            "Uint8Array" => kind("bytes"),
            "Promise" => Ok(json!({ "k": "promise", "of": of(0)? })),
            "Parameters" => match of(0)?["params"].as_array() {
                Some(all) if all.last().is_some_and(|p| p["rest"] == true) && all.len() == 1 => Ok(all[0]["type"].clone()),
                Some(all) if all.iter().all(|p| p["rest"] != true) => Ok(json!({ "k": "tuple", "of": all.iter().map(|p| with_nothing(&p["type"], &p["optional"])).collect::<Vec<_>>() })),
                _ => Err(format!("a parameter has the type `{name}`")),
            },
            "Partial" => Ok(all(of(0)?, true)),
            "Required" => Ok(all(of(0)?, false)),
            "NonNullable" => Ok(match of(0)? {
                v if v["k"] == "or" => one_of(v["of"].as_array().into_iter().flatten().filter(|v| v["k"] != "null" && v["k"] != "undefined").cloned().collect()).unwrap_or(v),
                v => v,
            }),
            "Readonly" | "Awaited" => of(0),
            "Pick" | "Omit" => {
                let (object, keys) = (of(0)?, of(1)?);
                if keys["k"] == "cut" {
                    return Ok(keys);
                }
                let keys = names(&keys).unwrap_or_default();
                Ok(match fields(&object) {
                    Some(all) => {
                        let more = all.iter().any(|f| f[0] == MORE);
                        let kept = all.iter().filter(|f| keys.iter().any(|k| f[0] == **k) == (name == "Pick")).cloned();
                        // Those that are not made must not come back with the others.
                        let rest = keys.iter().filter(|k| name == "Pick" && more && !all.iter().any(|f| f[0] == ***k)).map(|k| match k.strip_prefix("on") {
                            Some(event) if event.starts_with(|c: char| c.is_ascii_uppercase()) => json!([k, { "k": "function", "of": { "k": "undefined" } }, true]),
                            _ => json!([k, { "k": "string" }, true]),
                        });
                        without(with_fields(kept.chain(rest)), &keys.iter().map(|k| k.as_str()).collect::<Vec<_>>())
                    }
                    None => object,
                })
            }
            "Exclude" | "Extract" => {
                let (all, other) = (of(0)?, of(1)?);
                if all["why"] == LARGE {
                    return Ok(all);
                }
                let list = |v: &Value| if v["k"] == "or" { v["of"].as_array().cloned().unwrap_or_default() } else { vec![v.clone()] };
                let kept = list(&all).into_iter().filter(|v| list(&other).iter().any(|o| fits(v, o)) == (name == "Extract")).collect();
                one_of(kept).ok_or("the type of a parameter is not supported".into())
            }
            _ if is_object(name) => Ok(unmade(format!("a parameter has the type `{name}`"), name)),
            _ => Err(format!("a parameter has the type `{name}`")),
        }
    }
}

impl Piece<'_, '_> {
    fn visit(&self, r: &mut jsx::Rewrite) {
        match self {
            Piece::Function(f) => r.visit_function(f, ScopeFlags::Function),
            Piece::Variable(v) | Piece::Component(v, _) => r.visit_variable_declarator(v),
            Piece::Class(c) => r.visit_class(c),
            Piece::Other(d) => r.visit_declaration(d),
            Piece::Value(d) => r.visit_export_default_declaration_kind(d),
            Piece::Loose(s) => r.visit_statement(s),
        }
    }
}

/// Runs both versions of these functions of the project. Each one gets a process of its own.
pub fn run(p: &Project, names: &[Name]) -> Vec<Trial> {
    if names.is_empty() {
        return vec![];
    }
    let (first, second) = (Allocator::default(), Allocator::default());
    let (old, new) = (View::new(p, true, &first), View::new(p, false, &second));
    let node = usable();
    // Each version with what only the other one has, for parts that stand among others.
    let (grown, placed, kept) = (OnceCell::new(), OnceCell::new(), OnceCell::new());
    let all = |wanted: &[&Name], explain: &dyn Fn(&Name) -> Vec<String>| {
        let jobs: Vec<Result<Job, Why>> = wanted.iter().map(|n| {
            let others: Vec<&str> = names.iter().filter(|w| w.0 == n.0 && w.1 != n.1).map(|w| w.1.as_str()).collect();
            let explain = explain(n);
            job(&old, &new, [&|| grown.get_or_init(|| old.grown(&new, false)), &|| placed.get_or_init(|| old.grown(&new, true)), &|| kept.get_or_init(|| new.grown(&old, true))], n.0, &n.1, &others, &explain.iter().map(String::as_str).collect::<Vec<_>>())
        }).collect();
        run_all(&jobs, &node)
    };
    let mut out = all(&names.iter().collect::<Vec<_>>(), &|_| vec![]);
    let class = |n: &Name| n.1.split_once('.').map(|(class, _)| (n.0, class.to_string()));
    // Some have nothing to do with a difference that was seen. Then those that make one have to
    // explain it, or it is there only because of several, as if two do the same to a text.
    let mut said: HashMap<Name, Vec<String>> = HashMap::new();
    for (n, _) in names.iter().zip(&out).filter(|(_, t)| matches!(t, Trial::Different { .. })) {
        if let (Some(c), Some((_, part))) = (class(n), n.1.split_once('.')) {
            said.entry(c).or_default().push(part.into());
        }
    }
    let of = |n: &Name| class(n).and_then(|c| said.get(&c)).cloned().unwrap_or_default();
    let shared: Vec<usize> = (0..names.len()).filter(|i| matches!(out[*i], Trial::Alike { shared: true, .. })).collect();
    let (again, nobody): (Vec<usize>, Vec<usize>) = shared.into_iter().partition(|i| !of(&names[*i]).is_empty());
    for (i, t) in again.iter().zip(all(&again.iter().map(|i| &names[*i]).collect::<Vec<_>>(), &of)) {
        out[*i] = match t {
            Trial::Alike { runs, threw, constant, draws, outside, shared: true, left, .. } => Trial::Alike { runs, threw, constant, draws, outside, shared: true, from: of(&names[*i]), left, example: None },
            t => t,
        };
    }
    for i in nobody {
        out[i] = match &mut out[i] {
            Trial::Alike { example: Some(example), .. } => Trial::Unclaimed { why: TOGETHER.into(), example: example.clone() },
            _ => Trial::Not(TOGETHER.into()),
        };
    }
    out
}

/// Runs these. Each one gets a process of its own.
fn run_all(jobs: &[Result<Job, Why>], node: &Result<(), Why>) -> Vec<Trial> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![Trial::Not(String::new()); jobs.len()]);
    let threads = std::thread::available_parallelism().map_or(2, |n| n.get() / 2).clamp(1, 8);
    std::thread::scope(|s| {
        for _ in 0..threads.min(jobs.len()) {
            s.spawn(|| {
                while let Some((i, job)) = Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).and_then(|i| Some((i, jobs.get(i)?))) {
                    let trial = match (job, node) {
                        (Err(why), _) | (_, Err(why)) => Trial::Not(harmless(why)),
                        (Ok(job), Ok(())) => match compare(&job.text) {
                            Trial::Alike { .. } if job.hidden.is_some() => Trial::Not(harmless(job.hidden.as_deref().unwrap_or_default())),
                            Trial::Alike { runs, threw, constant, draws: met, shared, left, example, .. } => Trial::Alike { runs, threw, constant, draws: [&job.parts[..], &met].concat(), outside: job.outside.clone(), shared, from: vec![], left, example },
                            Trial::Different { input, before, now, differ, runs, .. } => Trial::Different { input, before, now, differ, runs, outside: job.outside.clone() },
                            t => t,
                        },
                    };
                    out.lock().expect("no thread panics here")[i] = trial;
                }
            });
        }
    });
    out.into_inner().expect("no thread panics here")
}

/// Whether nothing at all may be given for this.
fn takes_nothing(v: &Value) -> bool {
    match v["k"].as_str() {
        Some("undefined" | "any" | "node") => true,
        Some("or") => v["of"].as_array().is_some_and(|all| all.iter().any(takes_nothing)),
        _ => false,
    }
}

/// `x?: T` takes what `x: T | undefined` takes.
fn with_nothing(kind: &Value, optional: &Value) -> Value {
    match optional == true && !takes_nothing(kind) {
        true => json!({ "k": "or", "of": [kind, { "k": "undefined" }] }),
        false => kind.clone(),
    }
}

/// One of these, each of them once.
fn one_of(all: Vec<Value>) -> Option<Value> {
    let mut out: Vec<Value> = vec![];
    for v in all {
        if !out.contains(&v) {
            out.push(v);
        }
    }
    match out.len() {
        0 | 1 => out.pop(),
        _ => Some(json!({ "k": "or", "of": out })),
    }
}

/// What was given before and still can be: new fields are left out if nobody has to give
/// them. Those that are gone are still given, because that is what they did that counts.
fn both(a: &Value, b: &Value) -> Option<Value> {
    Types::default().both(a, b)
}

/// The types that are looked up later: those of the version before, those of now, and
/// what fits both.
#[derive(Default)]
struct Types {
    before: Value,
    now: Value,
    out: RefCell<serde_json::Map<String, Value>>,
    /// How much was compared, and how deep it is now. `type X = X | string` has no end.
    steps: Cell<u32>,
    deep: Cell<u32>,
}

/// Whether there is a type in it that is looked up.
fn looks_up(v: &Value) -> bool {
    match v {
        Value::Array(all) => all.iter().any(looks_up),
        Value::Object(o) => o.get("k").is_some_and(|k| k == "cut") && o.contains_key("type") || o.values().any(looks_up),
        _ => false,
    }
}

impl Types {
    /// As it is, with the types that it needs from one of the versions.
    fn keep(&self, v: &Value, old: bool) -> Value {
        match v {
            Value::Array(all) => all.iter().map(|v| self.keep(v, old)).collect(),
            Value::Object(o) => match (o.get("k").is_some_and(|k| k == "cut"), o.get("type").and_then(|t| t.as_str())) {
                (true, Some(key)) => {
                    let (new, from) = (format!("{} {key}", if old { "before" } else { "now" }), if old { &self.before } else { &self.now });
                    if !self.out.borrow().contains_key(&new) {
                        self.out.borrow_mut().insert(new.clone(), Value::Null);
                        let made = self.keep(&from[key], old);
                        self.out.borrow_mut().insert(new.clone(), made);
                    }
                    let mut v = v.clone();
                    v["type"] = new.into();
                    v
                }
                _ => Value::Object(o.iter().map(|(k, v)| (k.clone(), self.keep(v, old))).collect()),
            },
            v => v.clone(),
        }
    }

    /// Two types that are looked up. While they are compared they count as fitting, because
    /// they may contain themselves.
    fn pair(&self, a: &Value, b: &Value) -> Option<Value> {
        let (x, y) = (a["type"].as_str()?, b["type"].as_str()?);
        let (Some(was), Some(is)) = (self.before.get(x), self.now.get(y)) else { return (x == y).then(|| a.clone()) };
        let key = format!("{x} {y}");
        let known = self.out.borrow().contains_key(&key);
        if !known {
            self.out.borrow_mut().insert(key.clone(), Value::Null);
            let made = self.both(was, is);
            if made.is_none() {
                self.out.borrow_mut().remove(&key);
            }
            self.out.borrow_mut().insert(key.clone(), made?);
        }
        let mut v = a.clone();
        v["type"] = key.into();
        Some(v)
    }

    fn both(&self, a: &Value, b: &Value) -> Option<Value> {
        self.steps.set(self.steps.get() + 1);
        if self.steps.get() > 50 * STEPS || self.deep.get() > 100 {
            return None;
        }
        self.deep.set(self.deep.get() + 1);
        let out = self.compared(a, b);
        self.deep.set(self.deep.get() - 1);
        out
    }

    /// Whether two objects with the same `kind` do not go together.
    fn apart(&self, a: &Value, b: &Value) -> bool {
        let whole = |v: &Value, all: &Value| v["type"].as_str().and_then(|t| all.get(t)).unwrap_or(v).clone();
        let tags = |v: &Value| -> Vec<(Value, Value)> { fields(v).into_iter().flatten().filter(|f| f[1]["k"] == "is").map(|f| (f[0].clone(), f[1]["v"].clone())).collect() };
        let (Some(x), Some(y)) = (a["of"].as_array(), b["of"].as_array()) else { return false };
        x.iter().any(|a| {
            let mine = tags(&whole(a, &self.before));
            let same: Vec<&Value> = y.iter().filter(|b| !mine.is_empty() && { let theirs = tags(&whole(b, &self.now)); mine.iter().all(|t| theirs.contains(t)) }).collect();
            !same.is_empty() && same.iter().all(|b| self.both(a, b).is_none())
        })
    }

    fn compared(&self, a: &Value, b: &Value) -> Option<Value> {
        if b["k"] == "any" || a == b && !looks_up(a) {
            return Some(self.keep(a, true));
        }
        let kind = |v: &Value| v["k"].as_str().unwrap_or_default().to_string();
        let of = || self.both(&a["of"], &b["of"]);
        match (kind(a).as_str(), kind(b).as_str()) {
            // `object` says nothing more about one than that it is one.
            ("object" | "list" | "tuple" | "map" | "set" | "date", "record") if b["object"] == true => Some(self.keep(a, true)),
            ("record", "object" | "list" | "tuple" | "map" | "set" | "date") if a["object"] == true => Some(self.keep(b, false)),
            ("or", "record") if b["object"] == true && a["of"].as_array()?.iter().all(|a| self.both(a, b).is_some()) => Some(self.keep(a, true)),
            ("record", "or") if a["object"] == true && b["of"].as_array()?.iter().all(|b| self.both(a, b).is_some()) => Some(self.keep(b, false)),
            // Nothing was said about it before.
            ("any", _) => Some(self.keep(b, false)),
            ("cut", "cut") if a["type"].is_string() && b["type"].is_string() => self.pair(a, b),
            ("cut", "cut") if a["why"] == LARGE || b["why"] == LARGE => Some(if a["type"].is_string() { self.keep(a, true) } else { self.keep(b, false) }),
            ("cut", "cut") => (a["name"] == b["name"] && a["why"] == b["why"]).then(|| a.clone()),
            ("cut", "or") if b["of"].as_array()?.iter().any(|b| b["type"].is_string() && b["type"] == a["type"]) => self.pair(a, a),
            // One of them was looked at and the other one was not.
            ("cut", _) if a["type"].is_string() && self.before.get(a["type"].as_str()?).is_some() => self.both(&self.before[a["type"].as_str()?], b),
            (_, "cut") if b["type"].is_string() && self.now.get(b["type"].as_str()?).is_some() => self.both(a, &self.now[b["type"].as_str()?]),
            ("cut", "or") => b["of"].as_array()?.iter().find_map(|b| self.both(a, b)),
            ("cut", k) => (a["why"] == LARGE && a["flat"] != true && matches!(k, "object" | "record")).then(|| self.keep(a, true)),
            // `{ kind: "b", ... }` is there in both, but nothing goes with both of them.
            ("or", "or") if self.apart(a, b) => None,
            ("or", _) => one_of(a["of"].as_array()?.iter().filter_map(|a| self.both(a, b)).collect()),
            (_, "or") => {
                let all: Vec<Value> = b["of"].as_array()?.iter().filter_map(|b| self.both(a, b)).collect();
                if all.contains(a) { Some(a.clone()) } else { one_of(all) }
            }
            (k, "cut") => (b["why"] == LARGE && b["flat"] != true && matches!(k, "object" | "record")).then(|| self.keep(b, false)),
            (_, "some") => Some(self.keep(a, true)),
            ("is", k) => (k == "string" && a["v"].is_string() || k == "number" && a["v"].is_number() || k == "boolean" && a["v"].is_boolean() || k == "node").then(|| a.clone()),
            (_, "is") => self.both(b, a),
            ("string" | "number" | "boolean" | "null" | "undefined" | "element", "node") => Some(a.clone()),
            ("list", "node") => Some(json!({ "k": "list", "of": self.both(&a["of"], b)? })),
            (x @ ("list" | "set" | "record" | "promise" | "function"), y) if x == y => Some(json!({ "k": x, "of": of()? })),
            ("map", "map") => Some(json!({ "k": "map", "key": self.both(&a["key"], &b["key"])?, "of": of()? })),
            ("tuple", "tuple") => {
                let (x, y) = (a["of"].as_array()?, b["of"].as_array()?);
                let all: Option<Vec<_>> = x.iter().zip(y).map(|(a, b)| self.both(a, b)).collect();
                all.filter(|_| x.len() == y.len()).map(|all| json!({ "k": "tuple", "of": all }))
            }
            ("more", "more") => {
                let no: BTreeSet<&str> = [a, b].iter().flat_map(|v| v["not"].as_array()).flatten().filter_map(|n| n.as_str()).collect();
                Some(json!({ "k": "more", "not": no, "css": a["css"] == true || b["css"] == true }))
            }
            ("object", "object") => {
                let (x, y) = (fields(a)?, fields(b)?);
                let find = |all: &[Value], f: &Value| all.iter().find(|g| g[0] == f[0]).cloned();
                let new: Vec<&Value> = y.iter().filter(|f| find(x, f).is_none()).collect();
                if new.iter().any(|f| f[2] != true) {
                    return None;
                }
                let all: Option<Vec<_>> = x.iter().map(|f| match find(y, f) {
                    Some(g) => self.both(&f[1], &with_nothing(&g[1], &g[2])).map(|k| json!([f[0], k, f[2] == true && (g[2] == true || takes_nothing(&g[1]))])),
                    None => Some(self.keep(f, true)),
                }).collect();
                Some(without(with_fields(all?), &new.iter().filter_map(|f| f[0].as_str()).collect::<Vec<_>>()))
            }
            _ => None,
        }
    }
}

/// `new Intl.NumberFormat("en")` and the like never change.
fn is_format(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::NewExpression(n) if matches!(&n.callee, Expression::StaticMemberExpression(m) if matches!(&m.object, Expression::Identifier(id) if id.name == "Intl")))
}

/// Whether all parts of a list or an object that is written there are numbers, texts and the like.
fn of_literals(e: &Expression) -> bool {
    let plain = |e: &Expression| e.is_literal() || matches!(e.get_inner_expression(), Expression::UnaryExpression(u) if u.argument.is_literal());
    match e.get_inner_expression() {
        Expression::ArrayExpression(a) => a.elements.iter().all(|e| e.as_expression().is_some_and(plain)),
        Expression::ObjectExpression(o) => o.properties.iter().all(|p| matches!(p, ObjectPropertyKind::ObjectProperty(p) if plain(&p.value))),
        e => e.is_literal(),
    }
}

/// Whether every `a` is a `b`, for what tells the parts of a union apart.
fn fits(a: &Value, b: &Value) -> bool {
    if a["k"] == "cut" || b["k"] == "cut" {
        return a == b && a["why"] != LARGE || b["k"] == "any";
    }
    match (fields(a), fields(b)) {
        (Some(x), Some(y)) => y.iter().all(|g| match x.iter().find(|f| f[0] == g[0]) {
            Some(f) => (f[2] != true || g[2] == true) && fits(&f[1], &g[1]),
            None => g[2] == true,
        }),
        _ => both(a, b).is_some_and(|v| v == *a),
    }
}

/// `A & B`: a field has to be given if one of them says so, and is what fits both.
fn joined(all: Vec<Value>) -> Value {
    let mut out: Vec<Value> = vec![];
    for f in all {
        match out.iter_mut().find(|g| g[0] == f[0]) {
            Some(g) => {
                let kind = both(&g[1], &f[1]).or_else(|| both(&f[1], &g[1])).unwrap_or_else(|| f[1].clone());
                *g = json!([f[0], kind, g[2] == true && f[2] == true]);
            }
            None => out.push(f),
        }
    }
    with_fields(out)
}

/// These names are not made up for an object that may have any others.
fn without(mut object: Value, names: &[&str]) -> Value {
    for f in object["fields"].as_array_mut().into_iter().flatten().filter(|f| f[0] == MORE) {
        let mut no: BTreeSet<String> = f[1]["not"].as_array().into_iter().flatten().filter_map(|n| n.as_str()).map(String::from).collect();
        no.extend(names.iter().map(|n| n.to_string()));
        f[1] = json!({ "k": "more", "not": no, "css": f[1]["css"] == true });
    }
    object
}

/// What can be given to both versions of a function.
fn agreed(was: Vec<Value>, now: Vec<Value>, found: &Types) -> Result<Vec<Value>, Why> {
    let (mut parameters, was) = (now, was);
    // One more at the end that callers need not give is left out.
    if parameters.len() > was.len() && parameters[was.len()..].iter().all(|p| p["optional"] == true || p["rest"] == true) {
        parameters.truncate(was.len());
    }
    // Those that are gone from the end are still given, as fields are.
    if parameters.len() < was.len() && parameters.iter().zip(&was).all(|(b, a)| a["name"] == b["name"] && a["rest"] == b["rest"]) {
        parameters.extend(was[parameters.len()..].iter().cloned());
    }
    let other = "the parameters have other types now";
    if was.len() != parameters.len() {
        return Err(other.into());
    }
    for (a, b) in was.iter().zip(&mut parameters) {
        // Who had to give it before still does.
        let optional = a["optional"] == true && (b["optional"] == true || takes_nothing(&b["type"]));
        b["type"] = found.both(&a["type"], &with_nothing(&b["type"], &b["optional"])).filter(|_| a["rest"] == b["rest"]).ok_or(other)?;
        b["optional"] = optional.into();
    }
    Ok(parameters)
}

/// What is run, and the components in it.
struct Job {
    text: String,
    parts: Vec<Drawn>,
    /// Something else that has changed and that no run can show.
    hidden: Option<Why>,
    outside: Vec<String>,
}

/// `others` are the names in this file that have changed as well. `explain` are other
/// parts of the class, which may be the reason for everything that is seen. `grown` is `old`
/// with all that only `new` has, `near` with its functions only, and `kept` is `new` with those
/// that only `old` has.
fn job<'v, 'a: 'v>(old: &View<'a>, new: &View<'a>, [grown, near, kept]: [&dyn Fn() -> &'v View<'a>; 3], at: usize, name: &str, others: &[&str], explain: &[&str]) -> Result<Job, Why> {
    let (name, member) = name.split_once('.').map_or((name, None), |(class, member)| (class, Some(member)));
    let before = old.cut(at, name, member, &Tags::new()).map_err(|why| format!("before: {why}"))?;
    let now = new.cut(at, name, member, &before.tags).map_err(|why| format!("now: {why}"))?;
    // An object may also look at the time. Then some of the runs let it pass.
    let looks = |c: &Cut| ["Date.now", "new Date()", "new Date;", "performance.now"].iter().any(|t| c.code.contains(t));
    let looks_now = looks(&before) || looks(&now);
    let timers = match before.timers || now.timers {
        true => json!(true),
        false if member.is_some() && looks_now => json!("some"),
        false => json!(false),
    };
    // What has the same name has to be the same.
    let from = |tags: &Tags, called: &str| tags.iter().filter(|t| t.called == called).map(|t| t.from.clone()).collect::<Vec<_>>();
    if let Some(odd) = now.tags.iter().find(|n| before.tags.iter().any(|b| b.called == n.called) && from(&now.tags, &n.called) != from(&before.tags, &n.called)) {
        return Err(format!("`{}` comes from somewhere else now", harmless(&odd.called)));
    }
    // Its classes may be others there.
    let gone = |a: &Cut, b: &Cut| a.styles.keys().any(|f| !b.styles.contains_key(f));
    if gone(&before, &now) && gone(&now, &before) {
        return Err("it takes its classes from another file now".into());
    }
    let mut classes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    for (file, read) in before.styles.iter().chain(&now.styles) {
        let path = STYLES.iter().find_map(|end| file.strip_suffix(end)).unwrap_or(file);
        let called = path.rsplit('/').next().unwrap_or(path).to_string();
        if files.insert(called.clone(), file.clone()).is_some_and(|f| f != *file) {
            return Err("it takes its classes from two files with the same name".into());
        }
        classes.entry(called).or_default().extend(read.iter().cloned());
    }
    // `@/logo.svg` may be the same as `../logo.svg`, which only some configuration says.
    let last = |f: &String| f.rsplit(['/', '?']).next().unwrap_or(f).to_string();
    if before.pictures.difference(&now.pictures).any(|a| now.pictures.difference(&before.pictures).any(|b| last(a) == last(b) && [a, b].iter().any(|f| f.starts_with('?')))) {
        return Err("it takes a picture from another place now, which may be the same".into());
    }
    let forwards = |v: &View| v.wrapped(at, name).is_some_and(|w| w.forwards);
    if forwards(old) != forwards(new) {
        return Err("it is given its `ref` in another way now".into());
    }
    if old.asks_for_ref(at, name) || new.asks_for_ref(at, name) {
        return Err("it asks what kind of `ref` it is given".into());
    }
    // Small parts that are looked up are better than large ones, of which every run makes many.
    fn fitting<T>(both: impl Fn((usize, u32)) -> Result<(T, T), Why>, size: impl Fn(&T) -> usize) -> Result<(T, T), Why> {
        let fits = |r: &Result<(T, T), Why>| match r {
            Ok((a, b)) => size(a).max(size(b)) < COMFORT,
            Err(why) => why != LARGE,
        };
        NESTED.iter().map(|n| both(*n)).find(fits).unwrap_or_else(|| both(NESTED[NESTED.len() - 1]))
    }
    let (mut was, mut types_before, mut parameters, mut types, sessions);
    let (mut hands_before, mut hands_now) = (BTreeMap::new(), BTreeMap::new());
    let (mut gives_before, mut gives_now) = (vec![], vec![]);
    let (mut around_before, mut around_now) = (vec![], vec![]);
    let (mut backs_before, mut backs_now) = (BTreeMap::new(), BTreeMap::new());
    let (mut object_before, mut object_now) = (None, None);
    if let Some(member) = member {
        let others = others.iter().filter_map(|n| n.strip_prefix(name)?.strip_prefix('.')).filter(|n| *n != member).map(String::from).collect();
        let (a, b) = fitting(|n| Ok((old.session(at, name, member, &others, n)?, new.session(at, name, member, &others, n)?)), |s| s.size())?;
        (was, types_before, parameters, types) = (a.made.clone(), a.types.clone(), b.made.clone(), b.types.clone());
        sessions = Some((a, b));
    } else {
        let size = |all: &Signature| all.0.iter().chain([&all.1]).map(|v| parts(v, PARTS)).sum::<usize>();
        ((was, types_before, gives_before, around_before, backs_before, object_before), (parameters, types, gives_now, around_now, backs_now, object_now)) = fitting(|n| Ok((old.parameters(at, name, &before.contexts, n)?, new.parameters(at, name, &now.contexts, n)?)), size)?;
        sessions = None;
        let (more_before, more_now);
        (hands_before, more_before) = old.hands(&before.tags);
        (hands_now, more_now) = new.hands(&now.tags);
        for (types, more) in [(&mut types_before, more_before), (&mut types, more_now)] {
            if let Some(types) = types.as_object_mut() {
                more.into_iter().for_each(|(k, v)| _ = types.entry(k).or_insert(v));
            }
        }
    }
    // A component always gets an object, also if it takes nothing.
    let options = |p: &Value| fields(&p["type"]).is_some_and(|all| all.iter().all(|f| f[2] == true));
    if member.is_none() && was.is_empty() && parameters.len() == 1 && options(&parameters[0]) && name.starts_with(|c: char| c.is_ascii_uppercase()) {
        was.push(json!({ "name": parameters[0]["name"], "type": without(with_fields([]), &[]), "optional": false }));
        parameters[0]["optional"] = false.into();
    }
    let found = Types { before: types_before, now: types, ..Types::default() };
    let parameters = agreed(was, parameters, &found)?;
    let mut session = match &sessions {
        Some((a, b)) => a.both(b, at, name, &found)?,
        None => Value::Null,
    };
    if timers != false && member.is_some() {
        session["time"] = timers.clone();
    }
    // Those that have other types now are not called, so nothing is known about them.
    let all_before = gives_before.clone();
    let gives: Vec<(Vec<String>, Vec<Value>)> = gives_before.into_iter().filter_map(|(path, was)| {
        let now = gives_now.iter().find(|n| n.0 == path)?.1.clone();
        // All signatures have to be there in both.
        let more = |all: &[Given]| all.iter().filter(|g| g.0.len() == path.len() + 1 && g.0.starts_with(&path) && g.0[path.len()].starts_with('#')).count();
        if more(&all_before) != more(&gives_now) {
            return None;
        }
        Some((path, agreed(was, now, &found).ok()?))
    }).collect();
    // Both have to give an object of the same class.
    let mut gives = gives;
    let object = match (object_before, object_now) {
        (Some(a), Some(b)) if a.class == b.class => {
            gives.retain(|(path, _)| a.getters.contains(&path[0]) == b.getters.contains(&path[0]));
            let whole = a.whole && b.whole && gives.len() == all_before.len() && gives.len() == gives_now.len();
            (!gives.is_empty()).then_some(Object { class: b.class, getters: b.getters, whole })
        }
        (None, None) => None,
        _ => {
            gives.clear();
            None
        }
    };
    // What they give may depend on the time as well, as for a cache.
    let of_class = object.is_some();
    // One that leaves something behind for the next call is called several times.
    let repeat = member.is_none() && (before.stays || now.stays);
    let timers = if looks_now && (!gives.is_empty() || repeat) { json!(true) } else { timers };
    // The same for what is around a component.
    let contexts: Vec<Value> = around_before.into_iter().filter_map(|(name, was)| {
        let is = &around_now.iter().find(|n| n.0 == name)?.1;
        Some(json!({ "name": name, "type": found.both(&was, is).filter(|_| !was.is_null() && !is.is_null()) }))
    }).collect();
    // And for the functions that it gives to components. One that only one version has is known there.
    let called: BTreeSet<&String> = hands_before.keys().chain(hands_now.keys()).collect();
    let hands: serde_json::Map<String, Value> = called.into_iter().map(|name| {
        let (was, is) = (hands_before.get(name).or(hands_now.get(name)), hands_now.get(name).or(hands_before.get(name)));
        let both = was.into_iter().flatten().filter_map(|(path, was, back)| {
            let is = is?.iter().find(|n| n.0 == *path)?;
            let back = if is.2 == *back { back } else { "unknown" };
            Some(json!({ "path": path.join("."), "params": agreed(was.clone(), is.1.clone(), &found).ok()?, "back": back }))
        });
        (name.clone(), both.collect())
    }).collect();
    let types_now = Value::Object(found.out.into_inner());
    let given: Vec<&Value> = session["members"].as_array().into_iter().flatten().flat_map(|m| m["params"].as_array().into_iter().chain(m["gives"].as_array().into_iter().flatten().filter_map(|g| g["params"].as_array()))).flatten().chain(gives.iter().flat_map(|g| &g.1)).chain(&contexts).collect();
    // It could be compared with one that the class itself has, as `Level.HIGH`.
    let mut kinds: Vec<&Value> = parameters.iter().chain(given).map(|p| &p["type"]).chain(types_now.as_object().into_iter().flat_map(|t| t.values())).collect();
    while let Some(v) = kinds.pop() {
        if let (Some(i), Some(n)) = (v["class"][0].as_u64(), v["class"][1].as_str())
            && [&before, &now].iter().any(|c| c.classes.contains(&(i as usize, n.to_string())))
        {
            return Err(v["why"].as_str().unwrap_or_default().to_string());
        }
        match v {
            Value::Array(all) => kinds.extend(all),
            Value::Object(all) => kinds.extend(all.values()),
            _ => {}
        }
    }
    // What a component gives is drawn, so `null` and `false` are the same: nothing.
    // For other functions with JSX it depends on who uses that.
    let (named, jsx) = (name.starts_with(|c: char| c.is_ascii_uppercase()), before.code.contains("__jsx(") || now.code.contains("__jsx("));
    let page = match (named, jsx) {
        _ if member.is_some() => 0,
        (true, true) => 2,
        // Such as one that only passes its children on.
        (true, false) if parameters.iter().any(|p| p["type"].to_string().contains("\"k\":\"node\"")) => 2,
        _ => (jsx || named && new.files[at].path.extension().is_some_and(|e| e == "tsx")) as u8,
    };
    let mut fields = before.fields;
    fields.extend(now.fields);
    let fields: BTreeSet<String> = fields.into_iter().filter(|f| f != "length").collect();
    let mut literals = before.literals;
    let large = if timers != false || looks_now { [before.large, now.large].concat() } else { vec![] };
    for l in now.literals.into_iter().chain(large) {
        if !literals.contains(&l) {
            literals.push(l);
        }
    }
    // A test that is gone or was changed says something about what it did before.
    let examples = examples::some([new.examples(at, name, member), old.examples(at, name, member)].concat());
    let parts = now.tags.into_iter().filter_map(|t| t.own).collect();
    let with = |to: &View, from: &View, parts: &[&str]| Some(to.with_parts(from, at, name, parts)?.cut(at, name, member, &before.tags).ok()?.code);
    // Whether nothing else has changed that this needs.
    let only = member.is_none_or(|m| with(old, new, &[m]).is_some_and(|code| same_code(&code, &now.code)));
    // The class as it is now, but with this part as it was: so it is known whose difference it is.
    let mixed = member.filter(|_| !only).and_then(|m| with(kept(), old, &[m]));
    // The class as it was, but with those parts as they are now that make a difference, and
    // with what they may need that was not there before.
    let explained = if explain.is_empty() { None } else { with(grown(), new, explain) };
    // What is new may make the difference without any of them.
    let bare = if explain.is_empty() { None } else { with(grown(), new, &[]) };
    // The class as it was, but with this part as it is now, if the one above does not settle it.
    let placed = member.filter(|_| !only && session["alone"] == false).and_then(|m| with(near(), new, &[m]));
    // One that is drawn is used as on a page, and a hook as in a component.
    let hooks = [&before.code, &now.code].iter().any(|c| HOOKS.iter().any(|h| h.0 != "createContext" && c.contains(&format!("__classes.{}", h.1))) || c.contains("__classes.react;") || c.contains("__classes.router."));
    // Whether it goes to other pages, and whether it also asks where it is.
    let router = match [&before.code, &now.code].map(|c| ["Location", "Pathname", "Params", "EncodedParams", "SearchParams", "ReadonlySearchParams"].iter().any(|n| c.contains(&format!("__classes.router.use{n};")))) {
        [false, false] if before.code.contains("__classes.router.") || now.code.contains("__classes.router.") => "goes".into(),
        [false, false] => Value::Null,
        _ => "reads".into(),
    };
    let play = match (page, hooks) {
        (2, _) => json!("page"),
        (_, true) if name.starts_with("use") => json!("hook"),
        (_, true) => return Err("it uses hooks, but is no component and no hook".into()),
        _ => Value::Null,
    };
    // Types outside of it say what is in an address.
    let source = [new, old].iter().filter(|_| !router.is_null()).filter_map(|v| v.files[at].text).collect::<Vec<_>>().join("\n");
    let object = object.filter(|_| page == 0 && play.is_null());
    let gives: Vec<Value> = gives.iter().filter(|_| page == 0 && (object.is_some() || !of_class)).map(|(path, params)| {
        let back = backs_before.get(&path.join(".")).filter(|b| backs_now.get(&path.join(".")) == Some(b));
        json!({ "path": path, "params": params, "back": back, "get": object.as_ref().is_some_and(|o| o.getters.contains(&path[0])), "set": object.as_ref().and_then(|_| path[0].strip_suffix(SETS)) })
    }).collect();
    let object = object.map(|o| json!({ "class": [o.class.0, o.class.1], "whole": o.whole }));
    let repeat = (repeat && page == 0 && play.is_null()).then(|| name.rsplit('.').next().unwrap_or(name));
    // One that only throws says all that there is to say about it with that. Texts of errors are
    // not compared, so the code has to be the same there.
    let throws = old.only_throws(at, name, member).zip(new.only_throws(at, name, member)).is_some_and(|(a, b)| a.content_eq(b));
    let job = json!({ "throws": throws, "object": object, "repeat": repeat, "gives": gives, "play": play, "hands": hands, "router": router, "source": source, "patterns": before.patterns.union(&now.patterns).take(40).collect::<Vec<_>>(), "styled": classes, "contexts": contexts, "timers": timers, "mixed": mixed, "placed": placed, "only": only, "explain": !explain.is_empty(), "explained": explained, "bare": bare, "inside": concat!(include_str!("trial/classes.js"), include_str!("trial/sessions.js"), include_str!("trial/inside.js")), "parameters": parameters, "types": types_now, "forwards": forwards(new), "session": session, "literals": literals, "examples": examples, "fields": fields, "draws": page, "before": before.code, "now": now.code }).to_string();
    // Fields of a function, as in `Card.Row = Row`. Calls say nothing about them.
    let mut hidden = (old.put_on(at, name) != new.put_on(at, name)).then(|| format!("what is put on `{name}` has changed"));
    // Nobody can see one with `#`.
    if member.is_some_and(|m| !m.starts_with('#')) && sessions.as_ref().is_some_and(|(a, b)| a.another_way(b)) {
        hidden = Some("reading it gave the same, but it is a field in only one of the versions: `Object.keys` and copies show that".into());
    }
    Ok(Job { text: job, parts, hidden, outside: before.outside.union(&now.outside).cloned().collect() })
}

/// Whether two texts are the same code, whatever its layout is.
fn same_code(a: &str, b: &str) -> bool {
    let alloc = Allocator::default();
    let read = |t| Parser::new(&alloc, alloc.alloc_str(t), SourceType::ts().with_module(false)).parse();
    // The last line is a `return`, which a file cannot have.
    let around = |t: &str| format!("(() => {{ {t} }})();");
    let (x, y) = (read(&around(a)), read(&around(b)));
    a == b || x.errors.is_empty() && y.errors.is_empty() && !x.panicked && !y.panicked && x.program.body.content_eq(&y.program.body)
}

fn node() -> Command {
    let mut c = Command::new("node");
    // Nothing of the surroundings, where secrets may be.
    c.env_clear();
    for name in ["PATH", "SYSTEMROOT", "TZ", "LANG", "LC_ALL"] {
        if let Some(v) = std::env::var_os(name) {
            c.env(name, v);
        }
    }
    c.args(["--permission", "--disable-warning=ExperimentalWarning", "--disallow-code-generation-from-strings", "--max-old-space-size=512"]);
    c.stderr(Stdio::null());
    c
}

/// Whether there is a Node that can take permissions away and read types.
fn usable() -> Result<(), Why> {
    let out = node().args(["-p", "typeof require('node:module').stripTypeScriptTypes"]).stdin(Stdio::null()).output();
    match out {
        Ok(o) if o.status.success() && o.stdout.starts_with(b"function") => Ok(()),
        _ => Err("trial runs need Node 22.13 or newer".into()),
    }
}

/// Reads the script and what it works on, and starts it. The script itself does not fit into a
/// command: Windows allows no more than 32,767 letters. Otherwise a letter that is more than one
/// byte long may be cut in two, so it is read as text.
const BEGIN: &str = r#"let t = ""; process.stdin.setEncoding("utf8").on("data", d => t += d).on("end", () => { const n = t.indexOf("\n") + 1, to = n + Number(t.slice(0, n)); globalThis.__given = t.slice(to); const script = t.slice(n, to); t = undefined; new (require("node:vm").Script)(script).runInThisContext(); });"#;

fn compare(job: &str) -> Trial {
    let not = |why: &str| Trial::Not(why.into());
    let script = include_str!("trial/outside.js");
    let Ok(mut child) = node().args(["-e", BEGIN]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn() else { return not("node did not start") };
    let (mut to, mut from) = (child.stdin.take().expect("a pipe"), child.stdout.take().expect("a pipe"));
    let text = std::thread::scope(|s| {
        s.spawn(move || {
            to.write_all(format!("{}\n{script}", script.encode_utf16().count()).as_bytes())?;
            to.write_all(job.as_bytes())
        });
        let reader = s.spawn(move || {
            let mut text = String::new();
            from.read_to_string(&mut text).map(|_| text)
        });
        let begin = Instant::now();
        while child.try_wait().is_ok_and(|done| done.is_none()) {
            if begin.elapsed() > PATIENCE {
                let _ = child.kill();
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        reader.join().ok().and_then(|r| r.ok())
    });
    let Some(v) = text.and_then(|t| serde_json::from_str::<Value>(&t).ok()) else { return not("it takes too long or needs too much memory") };
    let example = v["example"].is_object().then(|| {
        let of = |k: &str| harmless(v["example"][k].as_str().unwrap_or_default());
        Example { input: of("input"), before: of("before"), now: of("now") }
    });
    if let Some(why) = v["refused"].as_str() {
        return match example {
            Some(example) => Trial::Unclaimed { why: harmless(why), example },
            None => not(&harmless(why)),
        };
    }
    let (number, text) = (|k: &str| v[k].as_u64().unwrap_or(0), |k: &str| harmless(v[k].as_str().unwrap_or_default()));
    match number("differ") {
        0 => Trial::Alike { runs: number("runs"), threw: number("threw"), constant: v["constant"] == true, draws: v["met"].as_array().into_iter().flatten().filter_map(|m| Some(((m[0].as_u64()? as usize, m[1].as_str()?.to_string()), false))).collect(), outside: vec![], shared: v["shared"] == true, from: vec![], left: v["left"].as_array().into_iter().flatten().filter_map(|n| n.as_str()).map(harmless).collect(), example },
        differ => Trial::Different { input: text("input"), before: text("before"), now: text("now"), differ, runs: number("runs"), outside: vec![] },
    }
}
