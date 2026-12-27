//! What is not the same as before in the files of a project, and which functions use it.
//! Nothing is compared by what it does here, only by what is written.

use crate::types::{self, tidy};
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::{Parser, ParserReturn};
use oxc_span::{ContentEq, SourceType};
use oxc_syntax::scope::ScopeFlags;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// A file as it is now.
pub struct Source {
    /// From the root of the file system, so that imports can be followed.
    pub path: PathBuf,
    pub text: String,
    pub before: Before,
}

pub enum Before {
    /// It did not change.
    Same,
    /// There was no such file.
    New,
    /// Its path and text at that time.
    Was(PathBuf, String),
}

/// A name in a file, by the place of that file.
pub type Name = (usize, String);

pub struct Project {
    pub files: Vec<Source>,
    /// `None` if the file has a syntax error.
    outlines: Vec<Option<Outline>>,
    places: HashMap<PathBuf, usize>,
    /// Who uses a name.
    users: HashMap<Name, Vec<Name>>,
}

/// What is written in another way in one file.
#[derive(Debug, Default, PartialEq)]
pub struct Changed {
    /// Functions that both versions have, in their order.
    pub functions: Vec<String>,
    /// Constants, classes, enums and imports. Types are left out: they do nothing when the
    /// code runs.
    pub others: Vec<String>,
    pub gone: Vec<String>,
    pub added: Vec<String>,
    /// Whether code changed that is run when the file is loaded.
    pub outside: bool,
}

#[derive(Default)]
struct Outline {
    declared: Vec<Declared>,
    /// By the name in this file.
    imports: HashMap<String, (String, Taken)>,
    exports: HashMap<String, Export>,
    stars: Vec<String>,
}

struct Declared {
    name: String,
    function: bool,
    /// Whether it is only a type.
    erased: bool,
    uses: HashSet<String>,
}

#[derive(Clone, PartialEq)]
enum Taken {
    Name(String),
    All,
}

enum Export {
    Own(String),
    From(String, Taken),
}

/// Something with a name, as it is written.
enum Piece<'a, 'b> {
    Function(&'b Function<'a>),
    Variable(&'b VariableDeclarator<'a>),
    Class(&'b Class<'a>),
    Other(&'b Declaration<'a>),
    Value(&'b ExportDefaultDeclarationKind<'a>),
    /// A statement that may change the value of a variable.
    Loose(&'b Statement<'a>),
}

impl<'a> Piece<'a, '_> {
    fn same(&self, other: &Piece) -> bool {
        match (self, other) {
            (Piece::Function(a), Piece::Function(b)) => a.content_eq(b),
            (Piece::Variable(a), Piece::Variable(b)) => a.id.content_eq(&b.id) && a.type_annotation.content_eq(&b.type_annotation) && a.init.content_eq(&b.init),
            (Piece::Class(a), Piece::Class(b)) => a.content_eq(b),
            (Piece::Other(a), Piece::Other(b)) => a.content_eq(b),
            (Piece::Value(a), Piece::Value(b)) => a.content_eq(b),
            (Piece::Loose(a), Piece::Loose(b)) => a.content_eq(b),
            _ => false,
        }
    }

    fn uses(&self, all: &mut HashSet<String>) {
        let mut uses = Uses(all);
        match self {
            Piece::Function(f) => uses.visit_function(f, ScopeFlags::Function),
            Piece::Variable(v) => uses.visit_variable_declarator(v),
            Piece::Class(c) => uses.visit_class(c),
            Piece::Other(d) => uses.visit_declaration(d),
            Piece::Value(d) => uses.visit_export_default_declaration_kind(d),
            Piece::Loose(s) => uses.visit_statement(s),
        }
    }

    fn erased(&self) -> bool {
        matches!(self, Piece::Other(Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_)))
    }

    fn function(&self) -> bool {
        fn value(e: &Expression) -> bool {
            match e {
                Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => true,
                Expression::ParenthesizedExpression(e) => value(&e.expression),
                Expression::TSAsExpression(e) => value(&e.expression),
                Expression::TSSatisfiesExpression(e) => value(&e.expression),
                _ => false,
            }
        }
        match self {
            Piece::Function(_) => true,
            Piece::Variable(v) => v.init.as_ref().is_some_and(value),
            Piece::Value(ExportDefaultDeclarationKind::ArrowFunctionExpression(_) | ExportDefaultDeclarationKind::FunctionDeclaration(_)) => true,
            _ => false,
        }
    }
}

/// Every name that is mentioned. A parameter with the name of something in the file
/// counts as well: too much is looked at rather than too little.
struct Uses<'n>(&'n mut HashSet<String>);

impl<'a> Visit<'a> for Uses<'_> {
    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.0.insert(id.name.to_string());
        walk::walk_identifier_reference(self, id);
    }
}

/// All pieces of a file, those with one name together.
struct Pieces<'a, 'b> {
    named: Vec<(String, Vec<Piece<'a, 'b>>)>,
    loose: Vec<&'b Statement<'a>>,
    outline: Outline,
}

impl<'a, 'b> Pieces<'a, 'b> {
    fn of(program: &'b Program<'a>) -> Self {
        let mut p = Pieces { named: vec![], loose: vec![], outline: Outline::default() };
        program.body.iter().for_each(|s| p.statement(s));
        for s in std::mem::take(&mut p.loose) {
            let mut uses = HashSet::new();
            Piece::Loose(s).uses(&mut uses);
            // As in `sizes.large = 3`. A function stays the same if it is called here.
            for (_, all) in p.named.iter_mut().filter(|(name, all)| uses.contains(name) && all.iter().any(|x| matches!(x, Piece::Variable(_)) && !x.function())) {
                all.push(Piece::Loose(s));
            }
            p.loose.push(s);
        }
        for (name, all) in &p.named {
            let mut uses = HashSet::new();
            all.iter().for_each(|x| x.uses(&mut uses));
            let erased = all.iter().all(|x| x.erased());
            p.outline.declared.push(Declared { name: name.clone(), function: all.iter().any(|x| x.function()), erased, uses });
        }
        p
    }

    fn add(&mut self, name: &str, piece: Piece<'a, 'b>) {
        match self.named.iter_mut().find(|n| n.0 == name) {
            Some(n) => n.1.push(piece),
            None => self.named.push((name.into(), vec![piece])),
        }
    }

    /// Returns the names that are declared.
    fn declaration(&mut self, d: &'b Declaration<'a>) -> Vec<String> {
        let name = match d {
            Declaration::VariableDeclaration(v) => {
                let mut all = vec![];
                for d in &v.declarations {
                    for id in d.id.get_binding_identifiers() {
                        self.add(&id.name, Piece::Variable(d));
                        all.push(id.name.to_string());
                    }
                }
                return all;
            }
            Declaration::FunctionDeclaration(f) => {
                let Some(id) = &f.id else { return vec![] };
                self.add(&id.name, Piece::Function(f));
                &id.name
            }
            Declaration::ClassDeclaration(c) => {
                let Some(id) = &c.id else { return vec![] };
                self.add(&id.name, Piece::Class(c));
                &id.name
            }
            Declaration::TSTypeAliasDeclaration(t) => &t.id.name,
            Declaration::TSInterfaceDeclaration(t) => &t.id.name,
            Declaration::TSEnumDeclaration(t) => &t.id.name,
            Declaration::TSImportEqualsDeclaration(t) => &t.id.name,
            Declaration::TSModuleDeclaration(t) => match &t.id {
                TSModuleDeclarationName::Identifier(id) => &id.name,
                TSModuleDeclarationName::StringLiteral(_) => return vec![],
            },
            _ => return vec![],
        };
        if !matches!(d, Declaration::FunctionDeclaration(_) | Declaration::ClassDeclaration(_)) {
            self.add(name, Piece::Other(d));
        }
        vec![name.to_string()]
    }

    fn statement(&mut self, s: &'b Statement<'a>) {
        let own = |name: &str| Export::Own(name.into());
        match s {
            Statement::ImportDeclaration(i) if i.specifiers.as_ref().is_some_and(|s| !s.is_empty()) => {
                for s in i.specifiers.iter().flatten() {
                    let taken = match s {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => Taken::Name(s.imported.name().to_string()),
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(_) => Taken::Name("default".into()),
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => Taken::All,
                    };
                    self.outline.imports.insert(s.name().to_string(), (i.source.value.to_string(), taken));
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                for name in d.declaration.as_ref().map(|d| self.declaration(d)).unwrap_or_default() {
                    self.outline.exports.insert(name.clone(), own(&name));
                }
                for s in &d.specifiers {
                    let local = s.local.name().to_string();
                    let export = match &d.source {
                        Some(from) => Export::From(from.value.to_string(), Taken::Name(local)),
                        None => Export::Own(local),
                    };
                    self.outline.exports.insert(s.exported.name().to_string(), export);
                }
            }
            Statement::ExportAllDeclaration(d) => match &d.exported {
                Some(name) => {
                    self.outline.exports.insert(name.name().to_string(), Export::From(d.source.value.to_string(), Taken::All));
                }
                None => self.outline.stars.push(d.source.value.to_string()),
            },
            Statement::ExportDefaultDeclaration(d) => {
                let (name, piece) = match &d.declaration {
                    ExportDefaultDeclarationKind::Identifier(id) => {
                        self.outline.exports.insert("default".into(), own(&id.name));
                        return;
                    }
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => (f.id.as_ref(), Piece::Function(f)),
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => (c.id.as_ref(), Piece::Class(c)),
                    kind => (None, Piece::Value(kind)),
                };
                let name = name.map_or("default", |id| id.name.as_str());
                self.add(name, piece);
                self.outline.exports.insert("default".into(), own(name));
            }
            s => match s.as_declaration() {
                Some(d) => {
                    self.declaration(d);
                }
                None => self.loose.push(s),
            },
        }
    }
}

fn parsed<'a>(alloc: &'a Allocator, text: &'a str, path: &Path) -> Option<ParserReturn<'a>> {
    let ret = Parser::new(alloc, text, SourceType::from_path(path).unwrap_or(SourceType::ts())).parse();
    (!ret.panicked && ret.errors.is_empty()).then_some(ret)
}

/// Without the ending, so that `./a`, `./a.js` and `a.ts` are one place.
fn stem(path: &Path) -> String {
    let text = types::shown(&tidy(path));
    let text = [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"].iter().find_map(|e| text.strip_suffix(e)).unwrap_or(&text);
    text.strip_suffix("/index").unwrap_or(text).into()
}

impl Project {
    pub fn new(files: Vec<Source>) -> Project {
        let outlines: Vec<_> = files
            .iter()
            .map(|f| {
                let alloc = Allocator::default();
                parsed(&alloc, &f.text, &f.path).map(|ret| Pieces::of(&ret.program).outline)
            })
            .collect();
        let places = files.iter().enumerate().map(|(i, f)| (types::real(&f.path), i)).collect();
        let mut p = Project { files, outlines, places, users: HashMap::new() };
        let mut users: HashMap<Name, Vec<Name>> = HashMap::new();
        for (i, o) in p.outlines.iter().enumerate().filter_map(|(i, o)| Some((i, o.as_ref()?))) {
            for d in o.declared.iter().filter(|d| !d.erased) {
                for name in &d.uses {
                    if o.imports.contains_key(name) || o.declared.iter().any(|d| d.name == *name && !d.erased) {
                        users.entry((i, name.clone())).or_default().push((i, d.name.clone()));
                    }
                }
            }
            for (name, (from, taken)) in &o.imports {
                for target in p.taken(i, from, taken, &mut HashSet::new()) {
                    users.entry(target).or_default().push((i, name.clone()));
                }
            }
        }
        p.users = users;
        p
    }

    fn place(&self, by: usize, from: &str) -> Option<usize> {
        self.places.get(&types::module(&self.files[by].path, from)?).copied()
    }

    /// Where something is declared that another file exports.
    fn taken(&self, by: usize, from: &str, taken: &Taken, seen: &mut HashSet<(usize, Option<String>)>) -> Vec<Name> {
        let Some(at) = self.place(by, from) else { return vec![] };
        let Some(o) = &self.outlines[at] else { return vec![] };
        let name = match taken {
            Taken::Name(name) => Some(name),
            Taken::All => None,
        };
        if !seen.insert((at, name.cloned())) {
            return vec![];
        }
        let mut out = vec![];
        for (_, e) in o.exports.iter().filter(|e| name.is_none_or(|n| n == e.0)) {
            match e {
                Export::Own(own) => match o.imports.get(own) {
                    Some((from, taken)) => out.extend(self.taken(at, from, taken, seen)),
                    None => out.push((at, own.clone())),
                },
                Export::From(from, taken) => out.extend(self.taken(at, from, taken, seen)),
            }
        }
        if out.is_empty() || name.is_none() {
            o.stars.iter().for_each(|from| out.extend(self.taken(at, from, taken, seen)));
        }
        out
    }

    /// What changed in a file that both versions have, or which of them has a syntax
    /// error: `true` for the newer one.
    pub fn changed(&self, i: usize) -> Result<Changed, bool> {
        let f = &self.files[i];
        let Before::Was(old_path, old) = &f.before else { return Ok(Changed::default()) };
        let (first, second) = (Allocator::default(), Allocator::default());
        let b = parsed(&second, &f.text, &f.path).ok_or(true)?;
        let a = parsed(&first, old, old_path).ok_or(false)?;
        let (a, b) = (Pieces::of(&a.program), Pieces::of(&b.program));
        let mut out = Changed::default();
        for ((name, now), d) in b.named.iter().zip(&b.outline.declared) {
            let was = a.named.iter().position(|n| n.0 == *name);
            let function = d.function && was.is_none_or(|n| a.outline.declared[n].function);
            match was.map(|n| &a.named[n].1) {
                Some(was) if was.len() == now.len() && was.iter().zip(now).all(|(a, b)| a.same(b)) => {}
                Some(_) if function => out.functions.push(name.clone()),
                None if function => out.added.push(name.clone()),
                _ if d.erased => {}
                _ => out.others.push(name.clone()),
            }
        }
        for d in a.outline.declared.iter().filter(|d| !d.erased && !b.named.iter().any(|n| n.0 == d.name)) {
            if d.function { &mut out.gone } else { &mut out.others }.push(d.name.clone());
        }
        let mut imports: Vec<_> = b.outline.imports.iter().filter(|(name, now)| !a.outline.imports.get(*name).is_some_and(|was| self.moved(i, old_path, was, now))).map(|i| i.0.clone()).collect();
        imports.sort();
        out.others.extend(imports.into_iter().filter(|n| a.outline.imports.contains_key(n) || a.named.iter().any(|a| a.0 == *n)));
        out.outside = a.loose.len() != b.loose.len() || a.loose.iter().zip(&b.loose).any(|(a, b)| !a.content_eq(b));
        Ok(out)
    }

    /// Whether an import still leads to the same file, which may have another name now.
    fn moved(&self, by: usize, old_by: &Path, was: &(String, Taken), now: &(String, Taken)) -> bool {
        if was.1 != now.1 {
            return false;
        }
        let Some(at) = self.place(by, &now.0) else { return was.0 == now.0 };
        let before = match &self.files[at].before {
            Before::Was(path, _) => path,
            _ => &self.files[at].path,
        };
        was.0.starts_with('.') && stem(&old_by.parent().unwrap_or(Path::new("")).join(&was.0)) == stem(before)
    }

    pub fn is_function(&self, name: &Name) -> bool {
        self.outlines[name.0].iter().flat_map(|o| &o.declared).any(|d| d.function && d.name == name.1)
    }

    /// All functions that use one of these, also through others, but not through those
    /// in `stop`. The first ones are only among them if they use another one.
    pub fn users(&self, of: &[Name], stop: &HashSet<Name>) -> BTreeSet<Name> {
        let mut seen: BTreeSet<Name> = BTreeSet::new();
        let mut next: Vec<&Name> = of.iter().collect();
        while let Some(name) = next.pop() {
            for user in self.users.get(name).into_iter().flatten() {
                if !stop.contains(user) && seen.insert(user.clone()) {
                    next.push(user);
                }
            }
        }
        seen.retain(|n| self.is_function(n));
        seen
    }
}
