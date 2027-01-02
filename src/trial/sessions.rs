//! Methods of classes. An object is made and asked for this and that, as a program would
//! do it, and among the calls is the one that has changed.

use super::*;
use crate::changed::{field_function, label, meant, part, those};

/// A function of a class, or a field that can be read.
struct Member<'a, 'b> {
    name: String,
    own: bool,
    how: &'static str,
    /// Whether it can be used from outside.
    open: bool,
    hidden: bool,
    /// The file and the class that it is written in.
    from: (usize, &'b Class<'a>),
    params: Option<&'b FormalParameters<'a>>,
    types: Option<&'b TSTypeParameterDeclaration<'a>>,
    gives: Gives<'a, 'b>,
    /// Other parts of the object that it uses.
    uses: HashSet<String>,
    touches: Touches,
}

/// What somebody gets who asks for a part of a class: its type, what is written there, and where
/// names in that are looked up.
#[derive(Default, Clone)]
struct Gives<'a, 'b> {
    of: Option<&'b TSType<'a>>,
    /// The type of a field with a function in it.
    whole: Option<&'b TSType<'a>>,
    found: Vec<&'b Expression<'a>>,
    body: &'b [Statement<'a>],
}

impl<'a, 'b> Gives<'a, 'b> {
    fn of(of: &'b Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>, body: &'b [Statement<'a>], short: bool) -> Self {
        let mut all = Returned { found: vec![] };
        match body.first() {
            Some(Statement::ExpressionStatement(e)) if short => all.found.push(&e.expression),
            _ => all.statements(body),
        }
        Gives { of: of.as_ref().map(|t| &t.type_annotation), whole: None, found: all.found, body }
    }
}

/// What a part of a class has to do with, to know whether two of them can matter to each other.
#[derive(Default, Clone)]
struct Touches {
    /// Names of the class itself and of those above it.
    own: Vec<String>,
    /// Parts of the object, or of the class.
    parts: HashSet<String>,
    /// Those that get another value.
    sets: HashSet<String>,
    /// How they are read: the names after each other, as in `this.options.level`, and the
    /// method that is called on that.
    reads: Vec<(Vec<String>, Option<String>)>,
    /// Other names, as those of variables of the file.
    names: HashSet<String>,
    /// All of the object is used, or in a way that does not say what: anything may happen to it.
    all: bool,
    /// Parts that are called, and those of other objects.
    called: HashSet<String>,
    others: HashSet<String>,
    /// How many functions are around, and whether one of them uses the object: it may be kept
    /// and called by others.
    deep: u32,
    kept: bool,
    /// It may come to something that cannot be run.
    far: bool,
}

impl Touches {
    fn is_own(&self, e: &Expression) -> bool {
        match e.get_inner_expression() {
            Expression::ThisExpression(_) => true,
            Expression::Identifier(id) => self.own.iter().any(|n| *n == id.name.as_str()),
            _ => false,
        }
    }

    /// The names in `this.a.b.c`.
    fn path(&self, e: &Expression) -> Option<Vec<String>> {
        match e.get_inner_expression() {
            Expression::StaticMemberExpression(m) => self.path_of(&m.object, m.property.name.to_string()),
            Expression::PrivateFieldExpression(m) => self.path_of(&m.object, format!("#{}", m.field.name)),
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::StaticMemberExpression(m) => self.path_of(&m.object, m.property.name.to_string()),
                ChainElement::PrivateFieldExpression(m) => self.path_of(&m.object, format!("#{}", m.field.name)),
                _ => None,
            },
            _ => None,
        }
    }

    fn path_of(&self, object: &Expression, last: String) -> Option<Vec<String>> {
        let mut path = if self.is_own(object) { vec![] } else { self.path(object)? };
        path.push(last);
        Some(path)
    }

    /// Something that begins with a part of the object is read, or a method of it is called.
    fn read(&mut self, path: Vec<String>, method: Option<String>) {
        self.kept |= self.deep > 0;
        // From there it may come to all of the class.
        self.all |= path[0] == "constructor";
        self.parts.insert(path[0].clone());
        self.others.extend(path[1..].iter().chain(&method).cloned());
        self.reads.push((path, method));
    }
}

impl<'a> Visit<'a> for Touches {
    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        match self.path_of(&m.object, m.property.name.to_string()) {
            Some(path) => self.read(path, None),
            None => {
                self.others.insert(m.property.name.to_string());
                walk::walk_static_member_expression(self, m);
            }
        }
    }

    fn visit_private_field_expression(&mut self, m: &PrivateFieldExpression<'a>) {
        match self.path_of(&m.object, format!("#{}", m.field.name)) {
            Some(path) => self.read(path, None),
            None => {
                // It belongs to another object of the class.
                self.kept |= self.deep > 0;
                self.parts.insert(format!("#{}", m.field.name));
                self.sets.insert(format!("#{}", m.field.name));
                walk::walk_private_field_expression(self, m);
            }
        }
    }

    fn visit_simple_assignment_target(&mut self, t: &SimpleAssignmentTarget<'a>) {
        let path = match t {
            SimpleAssignmentTarget::StaticMemberExpression(m) => self.path_of(&m.object, m.property.name.to_string()),
            SimpleAssignmentTarget::PrivateFieldExpression(m) => self.path_of(&m.object, format!("#{}", m.field.name)),
            SimpleAssignmentTarget::ComputedMemberExpression(m) => self.path(&m.object),
            // `this.count!++`, `(this.mode as string) = "a"`
            _ => t.get_expression().and_then(|e| match e.get_inner_expression() {
                Expression::ComputedMemberExpression(m) => self.path(&m.object),
                e => self.path(e),
            }),
        };
        self.sets.extend(path.into_iter().map(|p| p[0].clone()));
        walk::walk_simple_assignment_target(self, t);
    }

    fn visit_unary_expression(&mut self, u: &UnaryExpression<'a>) {
        if u.operator == UnaryOperator::Delete {
            let path = match u.argument.get_inner_expression() {
                Expression::ComputedMemberExpression(m) => self.path(&m.object),
                e => self.path(e),
            };
            self.sets.extend(path.into_iter().map(|p| p[0].clone()));
        }
        walk::walk_unary_expression(self, u);
    }

    fn visit_variable_declarator(&mut self, d: &VariableDeclarator<'a>) {
        // `const { a, b } = this`.
        if let (BindingPattern::ObjectPattern(o), Some(e)) = (&d.id, &d.init)
            && self.is_own(e)
            && o.rest.is_none()
            && o.properties.iter().all(|p| p.key.static_name().is_some())
        {
            self.kept |= self.deep > 0;
            for p in &o.properties {
                self.read(p.key.static_name().into_iter().map(|n| n.to_string()).collect(), None);
            }
            o.properties.iter().for_each(|p| self.visit_binding_pattern(&p.value));
            return;
        }
        walk::walk_variable_declarator(self, d);
    }

    fn visit_return_statement(&mut self, r: &ReturnStatement<'a>) {
        // `return this;` does nothing to it.
        if !matches!(r.argument.as_ref().map(|e| e.get_inner_expression()), Some(Expression::ThisExpression(_))) {
            walk::walk_return_statement(self, r);
        }
    }

    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.all = true;
    }

    fn visit_arrow_function_expression(&mut self, f: &ArrowFunctionExpression<'a>) {
        self.deep += 1;
        walk::walk_arrow_function_expression(self, f);
        self.deep -= 1;
    }

    fn visit_super(&mut self, _: &Super) {
        self.all = true;
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        match self.own.iter().any(|n| *n == id.name.as_str()) {
            true => self.all = true,
            false => _ = self.names.insert(id.name.to_string()),
        }
    }

    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        match c.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) if self.is_own(&m.object) => _ = self.called.insert(m.property.name.to_string()),
            Expression::PrivateFieldExpression(m) => _ = self.called.insert(format!("#{}", m.field.name)),
            _ => {}
        }
        // `this.items.has(key)` asks a part of the object for something.
        let method = match c.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => self.path(&m.object).map(|p| (p, m.property.name.to_string())),
            _ => None,
        };
        match method {
            Some((path, method)) => {
                self.read(path, Some(method));
                self.visit_arguments(&c.arguments);
            }
            None => walk::walk_call_expression(self, c),
        }
    }

    fn visit_import_expression(&mut self, e: &ImportExpression<'a>) {
        self.far = true;
        walk::walk_import_expression(self, e);
    }

    fn visit_meta_property(&mut self, _: &MetaProperty<'a>) {
        self.far = true;
    }

    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
}

/// What a class hands out in a field, as in `this.api = { add: this.add.bind(this) }`.
#[derive(Default)]
struct Offers<'b, 'a> {
    all: Vec<Offer<'b, 'a>>,
    /// The part of the class that is looked at.
    from: String,
}

struct Offer<'b, 'a> {
    /// The field, and the names there.
    path: Vec<String>,
    from: String,
    what: Offered<'b, 'a>,
    /// Whether it uses nothing but what it is given.
    plain: bool,
}

/// Something in the type of an object.
#[derive(Clone, Copy)]
enum Way<'a> {
    Method(&'a FormalParameters<'a>),
    Field(&'a TSType<'a>),
}

type Ways<'a> = Vec<(usize, &'a FormalParameters<'a>, bool)>;

const UNCLEAR: &str = "the type of the field does not say how";

enum Offered<'b, 'a> {
    Method(String),
    Written(&'b FormalParameters<'a>, HashSet<String>),
}

impl<'b, 'a> Offers<'b, 'a> {
    fn object(&mut self, path: &[String], e: &'b Expression<'a>) {
        let of_this = |e: &Expression| match e.get_inner_expression() {
            Expression::StaticMemberExpression(m) if matches!(m.object, Expression::ThisExpression(_)) => Some(m.property.name.to_string()),
            _ => None,
        };
        let o = match e.get_inner_expression() {
            Expression::ObjectExpression(o) => o,
            // `Object.freeze({ ... })`
            Expression::CallExpression(c) => match (&c.callee, c.arguments.first().and_then(|a| a.as_expression())) {
                (Expression::StaticMemberExpression(m), Some(e)) if m.property.name == "freeze" && m.object.is_specific_id("Object") => return self.object(path, e),
                _ => return,
            },
            _ => return,
        };
        for p in &o.properties {
            let ObjectPropertyKind::ObjectProperty(p) = p else { continue };
            let Some(name) = p.key.static_name() else { continue };
            let path = [path, &[name.to_string()]].concat();
            let (mut uses, mut touches) = (Uses::default(), Touches::default());
            let what = match p.value.get_inner_expression() {
                Expression::CallExpression(c) => match &c.callee {
                    Expression::StaticMemberExpression(m) if m.property.name == "bind" && c.arguments.len() == 1 => of_this(&m.object).map(Offered::Method),
                    _ => None,
                },
                Expression::ArrowFunctionExpression(f) => {
                    uses.visit_arrow_function_expression(f);
                    touches.visit_arrow_function_expression(f);
                    Some(Offered::Written(&f.params, uses.0))
                }
                _ => None,
            };
            match what {
                Some(what) => {
                    // Its own parameters are among the names.
                    let given: HashSet<String> = match &what {
                        Offered::Written(p, _) => p.items.iter().flat_map(|p| p.pattern.get_binding_identifiers()).map(|id| id.name.to_string()).collect(),
                        Offered::Method(_) => HashSet::new(),
                    };
                    let plain = !touches.all && !touches.far && touches.parts.is_empty() && touches.names.is_subset(&given);
                    self.all.push(Offer { path, from: self.from.clone(), what, plain });
                }
                None if path.len() < 5 => self.object(&path, &p.value),
                None => {}
            }
        }
    }

    fn statement(&mut self, s: &'b Statement<'a>) {
        match s {
            Statement::ExpressionStatement(s) => {
                if let Expression::AssignmentExpression(a) = &s.expression
                    && a.operator == AssignmentOperator::Assign
                    && let AssignmentTarget::StaticMemberExpression(m) = &a.left
                    && matches!(m.object, Expression::ThisExpression(_))
                {
                    self.object(&[m.property.name.to_string()], &a.right);
                }
            }
            Statement::BlockStatement(b) => b.body.iter().for_each(|s| self.statement(s)),
            Statement::IfStatement(i) => [Some(&i.consequent), i.alternate.as_ref()].into_iter().flatten().for_each(|s| self.statement(s)),
            Statement::TryStatement(t) => t.block.body.iter().for_each(|s| self.statement(s)),
            _ => {}
        }
    }
}

/// Parts of `this` that are used.
#[derive(Default)]
struct Uses(HashSet<String>);

impl<'a> Visit<'a> for Uses {
    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) {
            self.0.insert(m.property.name.to_string());
        }
        walk::walk_static_member_expression(self, m);
    }

    fn visit_private_field_expression(&mut self, m: &PrivateFieldExpression<'a>) {
        self.0.insert(format!("#{}", m.field.name));
        walk::walk_private_field_expression(self, m);
    }

    fn visit_binding_property(&mut self, p: &BindingProperty<'a>) {
        self.0.extend(p.key.static_name().map(|n| n.to_string()));
        walk::walk_binding_property(self, p);
    }
}

/// What a session needs to know of one version.
pub(super) struct Session {
    pub made: Vec<Value>,
    pub types: Value,
    members: Vec<Value>,
    /// The kind of the part that has changed, or that it is not there.
    target: Vec<&'static str>,
    /// Whether anybody may make an object of it.
    object: bool,
    /// Whether it is a `Map`, a list or something else of the language as well.
    basic: bool,
    inner: Vec<String>,
    iterates: bool,
    own: bool,
    /// What that part uses of its object, and all that objects have but what has changed.
    uses: HashSet<String>,
    steady: HashSet<String>,
    /// Its fields, and those that this part uses, also through other methods.
    fields: HashSet<String>,
    touched: HashSet<String>,
    /// Whether that part has to do with how an object is made.
    /// And whether that may come to something that cannot be run.
    maker: (bool, bool),
}

/// Where something has to be put into the code, so that it is known when that part runs.
pub(super) fn marks(c: &Class, target: &str) -> Vec<(Span, String)> {
    fn body(b: &FunctionBody) -> Vec<(Span, String)> {
        vec![(Span::new(b.span.start + 1, b.span.start + 1), " __hit();".into())]
    }
    let mut out = vec![];
    for e in those(c, target) {
        match e {
            ClassElement::MethodDefinition(m) => out.extend(m.value.body.iter().flat_map(|b| body(b))),
            ClassElement::PropertyDefinition(p) => match field_function(p) {
                Some(Expression::FunctionExpression(f)) => out.extend(f.body.iter().flat_map(|b| body(b))),
                Some(Expression::ArrowFunctionExpression(f)) => match f.get_expression() {
                    Some(e) => {
                        let at = e.span();
                        // `() => ({ a: 1 })`, where the brackets may not be part of it.
                        out.extend([(Span::new(at.start, at.start), "(__hit(), ".into()), (Span::new(at.end, at.end), ")".into())]);
                    }
                    None => out.extend(body(&f.body)),
                },
                _ => {}
            },
            _ => {}
        }
    }
    out
}

/// Whether nothing can be done to something of this type if it is read like that: with these
/// names after each other, and then this method.
fn only_read(v: &Value, path: &[String], method: Option<&str>) -> bool {
    let plain = |v: &Value| matches!(v["k"].as_str(), Some("string" | "number" | "boolean" | "bigint" | "undefined" | "null" | "is"));
    if v["k"] == "or" {
        return v["of"].as_array().is_some_and(|all| all.iter().all(|v| plain(v) && v["k"] != "string" || only_read(v, path, method)));
    }
    match path {
        [] => match (v["k"].as_str(), method) {
            _ if plain(v) => true,
            (Some("list" | "tuple" | "map" | "set"), Some("has" | "includes" | "indexOf" | "lastIndexOf" | "join")) => true,
            (Some("list" | "map"), Some("get" | "at")) => plain(&v["of"]) || plain(&v["value"]),
            _ => false,
        },
        [name] if method.is_none() && matches!((v["k"].as_str(), name.as_str()), (Some("list" | "tuple" | "string"), "length") | (Some("map" | "set"), "size")) => true,
        [name, rest @ ..] => fields(v).and_then(|all| all.iter().find(|f| f[0] == name.as_str())).is_some_and(|f| only_read(&f[1], rest, method)),
    }
}

/// Whether what has changed is there from the beginning.
fn changed_kind(all: &[Member], target: &dyn Fn(&Member) -> bool) -> bool {
    all.iter().any(|m| target(m) && matches!(m.how, "new" | "read"))
}

impl<'a> View<'a> {
    /// All files as they are, but with these parts of a class as they are written in `old`.
    pub(super) fn with_parts(&self, old: &View, at: usize, class: &str, parts: &[&str]) -> Option<View<'a>> {
        let (was, now) = (old.class(at, class)?, self.class(at, class)?);
        let (from, text) = (old.files[at].text?, self.files[at].text?);
        let spans = |c: &Class, name: &str| those(c, name).iter().map(|e| e.span()).collect::<Vec<_>>();
        let mut edits: Vec<(Span, String)> = vec![];
        for name in parts {
            let written: String = spans(was, name).iter().map(|s| format!("{}\n", &from[s.start as usize..s.end as usize])).collect();
            let places = spans(now, name);
            if written.is_empty() || places.is_empty() {
                return None;
            }
            edits.extend(places.into_iter().enumerate().map(|(n, s)| (s, if n == 0 { written.clone() } else { String::new() })));
        }
        edits.sort_by_key(|e| e.0.start);
        let (mut out, mut done) = (String::new(), 0);
        for (s, new) in edits {
            out += &text[done..s.start as usize];
            out += &new;
            done = s.end as usize;
        }
        out += &text[done..];
        let text: &'a str = self.alloc.alloc_str(&out);
        let mut files = self.files.clone();
        files[at] = File { text: Some(text), parsed: Rc::default(), examples: Rc::default(), ..files[at].clone() };
        Some(View { files, stems: self.stems.clone(), alloc: self.alloc, shared: self.shared.clone(), set: self.set.clone() })
    }

    /// All files as they are, and with everything that only `now` has: functions, constants and
    /// imports of the files, and parts of their classes. What both have stays as it is here.
    /// With `methods` only private methods of classes are added, which nobody else can see: an old
    /// field that is there but that nobody uses any more would look like an effect.
    pub(super) fn grown(&self, now: &View<'a>, methods: bool) -> View<'a> {
        let files: Vec<File> = self.files.iter().zip(&now.files).enumerate().map(|(i, (was, is))| match (was.text, is.text) {
            (None, Some(_)) => is.clone(),
            (Some(a), Some(b)) if a != b => match self.grown_file(now, i, methods) {
                Some(text) => File { text: Some(self.alloc.alloc_str(&text)), parsed: Rc::default(), examples: Rc::default(), ..was.clone() },
                None => was.clone(),
            },
            _ => was.clone(),
        }).collect();
        let stems = Stems::new(files.iter().enumerate().filter(|f| f.1.text.is_some()).map(|(i, f)| (i, f.path.as_path())));
        View { files, stems: Rc::new(stems), alloc: self.alloc, shared: Rc::default(), set: Rc::default() }
    }

    fn grown_file(&self, now: &View, at: usize, methods: bool) -> Option<String> {
        let (was, is) = (self.at(at)?, now.at(at)?);
        let (from, text) = (now.files[at].text?, self.files[at].text?);
        let has = |name: &str| was.pieces.named.iter().any(|n| n.0 == name) || was.pieces.outline.imports.contains_key(name);
        let cut = |s: Span| &from[s.start as usize..s.end as usize];
        let mut more: BTreeMap<u32, String> = BTreeMap::new();
        for (name, pieces) in &is.pieces.named {
            if name == "default" {
                continue;
            }
            for p in pieces {
                let own = cut(p.span());
                // The same for a variable that keeps something.
                if methods && matches!(p, Piece::Variable(v) if !p.function() && (is.assigned.contains(name) || !v.init.as_ref().is_some_and(|e| e.is_literal()))) {
                    continue;
                }
                let written = match p {
                    Piece::Variable(_) | Piece::Component(..) => format!("export {} {own};", if is.assigned.contains(name) { "let" } else { "const" }),
                    Piece::Function(_) | Piece::Class(_) | Piece::Other(_) => format!("export {own}"),
                    Piece::Loose(_) => own.to_string(),
                    Piece::Value(_) => continue,
                };
                more.insert(p.span().start, written);
            }
        }
        // One statement may make several names, and what one of the old ones is stays.
        for p in is.pieces.named.iter().filter(|n| has(&n.0)).flat_map(|n| &n.1) {
            more.remove(&p.span().start);
        }
        let mut out = String::new();
        // What a class has only now. Not how an object is made: that would be a change.
        let mut done = 0;
        let mut classes: Vec<(&Class, &Class)> = was.pieces.named.iter().filter_map(|(name, _)| Some((self.class(at, name)?, now.class(at, name)?))).collect();
        classes.sort_by_key(|c| c.0.span.start);
        for (a, b) in classes {
            let parts: HashSet<_> = a.body.body.iter().filter_map(part).collect();
            let hidden = |e: &ClassElement| matches!(e.accessibility(), Some(TSAccessibility::Private)) || part(e).is_some_and(|p| p.0.starts_with('#'));
            let new: String = b.body.body.iter().filter(|e| part(e).is_some_and(|p| p.0 != "constructor" && !parts.contains(&p)) && (b.super_class.is_none() && !methods || hidden(e)) && (!methods || matches!(e, ClassElement::MethodDefinition(_)))).map(|e| format!("\n{}", cut(e.span()))).collect();
            let end = a.body.span.end as usize - 1;
            if end >= done {
                out += &text[done..end];
                out += &new;
                done = end;
            }
        }
        out += &text[done..];
        for (name, (source, taken)) in is.pieces.outline.imports.iter().filter(|n| !has(n.0)) {
            let source = Value::from(source.as_str());
            out += &match taken {
                Taken::Name(own) => format!("\nimport {{ {own} as {name} }} from {source};"),
                Taken::All => format!("\nimport * as {name} from {source};"),
            };
        }
        more.values().for_each(|m| out += &format!("\n{m}"));
        Some(out)
    }

    /// Variables of files that are used, also through functions, and that are more than a number
    /// or a text: what one part does to them can be seen by another.
    /// Also which parts of other objects are used there, and whether something in it is one of
    /// the names in `far`. Nothing if it comes to one of these `classes`, or if that is not known.
    fn variables(&self, mut next: Vec<Name>, classes: &[Name], far: &HashSet<Name>) -> Option<Touches> {
        // Values that nobody can change.
        fn plain(e: &Expression) -> bool {
            match e {
                Expression::RegExpLiteral(_) => false,
                Expression::ArrayExpression(a) => a.elements.iter().all(|e| e.as_expression().is_some_and(plain)),
                Expression::ObjectExpression(o) => o.properties.iter().all(|p| matches!(p, ObjectPropertyKind::ObjectProperty(p) if !p.computed && plain(&p.value))),
                Expression::UnaryExpression(u) => plain(&u.argument),
                Expression::TemplateLiteral(t) => t.expressions.is_empty(),
                e => e.is_literal(),
            }
        }
        let fixed = |e: &Expression| match e {
            Expression::TSAsExpression(a) => a.type_annotation.is_const_type_reference() && plain(&a.expression),
            Expression::ArrayExpression(_) | Expression::ObjectExpression(_) => false,
            e => plain(e),
        };
        let (mut out, mut touched, mut seen) = (HashSet::new(), Touches::default(), HashSet::new());
        while let Some((at, name)) = next.pop() {
            touched.far |= far.contains(&(at, name.clone()));
            let declared = self.named(at, &name).is_some();
            let (at, name) = match self.import(at, &name) {
                _ if declared => (at, name),
                Ok(to) => to,
                // All of a file, or something that is not found: anything may be in there.
                Err(_) if self.outline(at).is_some_and(|o| o.imports.contains_key(&name)) && self.from_outside(at, &name).is_none() => return None,
                Err(_) => continue,
            };
            if classes.contains(&(at, name.clone())) {
                return None;
            }
            if !seen.insert((at, name.clone())) {
                continue;
            }
            for p in self.named(at, &name).into_iter().flatten().filter(|p| !p.erased()) {
                let fixed = matches!(p, Piece::Variable(v) if v.init.as_ref().is_some_and(&fixed));
                if !p.function() && !matches!(p, Piece::Other(_)) && (!fixed || self.at(at).is_some_and(|f| f.assigned.contains(&name))) {
                    // `const { get, set } = signal();` is one.
                    out.insert(format!("{at} {}", p.span().start));
                }
                match p {
                    Piece::Function(f) => touched.visit_function(f, ScopeFlags::Function),
                    Piece::Variable(v) => touched.visit_variable_declarator(v),
                    _ => {}
                }
                next.extend(p.used().names.iter().map(|n| (at, n.clone())));
            }
        }
        Some(Touches { names: out, ..touched })
    }

    /// Whether something of a class can be gone through with `for ... of`.
    fn iterates(&self, at: usize, name: &str) -> bool {
        let mut next = Some((at, name.to_string()));
        for _ in 0..20 {
            let Some(here) = next.take() else { break };
            let own = |e: &ClassElement| matches!(e, ClassElement::MethodDefinition(m) if matches!(&m.key, PropertyKey::StaticMemberExpression(k) if k.property.name == "iterator" && k.object.is_specific_id("Symbol")));
            if self.class(here.0, &here.1).is_some_and(|c| c.body.body.iter().any(own)) {
                return true;
            }
            next = self.parent(&here);
        }
        false
    }

    pub(super) fn class(&self, at: usize, name: &str) -> Option<&'a Class<'a>> {
        self.named(at, name)?.iter().find_map(|p| if let Piece::Class(c) = p { Some(*c) } else { None })
    }

    /// Everything that objects of a class have, also from the classes above it.
    fn all_members(&self, at: usize, name: &str) -> Vec<Member<'a, 'a>> {
        let mut out: Vec<Member> = vec![];
        // What the class and those above it are called.
        let mut names = vec![name.to_string()];
        let mut top = (at, name.to_string());
        while names.len() < 40
            && let Some(up) = self.parent(&top)
        {
            names.push(up.1.clone());
            // It may have another name in this file.
            if let Some(Expression::Identifier(id)) = self.class(top.0, &top.1).and_then(|c| c.super_class.as_ref()) {
                names.push(id.name.to_string());
            }
            top = up;
        }
        let mut next = Some((at, name.to_string()));
        for _ in 0..20 {
            let Some((at, name)) = next.take() else { break };
            let Some(class) = self.class(at, &name) else { break };
            let before = out.len();
            let add = |name: String, own, how, hidden: bool, params, types, gives, (uses, touches): (Uses, Touches), out: &mut Vec<Member<'a, 'a>>| {
                // What is written further down goes before what is above.
                if !out[..before].iter().any(|m| m.name == name && m.own == own) {
                    let open = !hidden && !name.starts_with(['_', '#']);
                    out.push(Member { name, own, how, open, hidden, from: (at, class), params, types, gives, uses: uses.0, touches });
                }
            };
            let hidden = |a: Option<TSAccessibility>| matches!(a, Some(TSAccessibility::Private | TSAccessibility::Protected));
            for e in &class.body.body {
                let Some((name, own)) = part(e) else { continue };
                let mut uses = Uses::default();
                uses.visit_class_element(e);
                let mut touches = Touches { own: names.clone(), ..Touches::default() };
                touches.visit_class_element(e);
                let mut uses = (uses, touches);
                match e {
                    ClassElement::MethodDefinition(m) if m.value.body.is_some() => {
                        let how = match m.kind {
                            MethodDefinitionKind::Constructor => {
                                // `constructor(public name: string)` makes a field.
                                for p in m.value.params.items.iter().filter(|p| p.accessibility.is_some() || p.readonly) {
                                    if let Some(id) = p.pattern.get_binding_identifier() {
                                        uses.1.parts.insert(id.name.to_string());
                                        add(id.name.to_string(), false, "read", hidden(p.accessibility), None, None, Gives::default(), Default::default(), &mut out);
                                    }
                                }
                                "new"
                            }
                            MethodDefinitionKind::Method => "call",
                            MethodDefinitionKind::Get => "get",
                            MethodDefinitionKind::Set => "set",
                        };
                        add(name, own, how, hidden(m.accessibility), Some(&m.value.params), m.value.type_parameters.as_deref(), Gives::of(&m.value.return_type, m.value.body.as_ref().map_or(&[], |b| &b.statements), false), uses, &mut out);
                    }
                    ClassElement::PropertyDefinition(p) if !p.declare => match field_function(p) {
                        Some(Expression::FunctionExpression(f)) => add(name, own, "call", hidden(p.accessibility), Some(&f.params), f.type_parameters.as_deref(), Gives { whole: p.type_annotation.as_ref().map(|t| &t.type_annotation), ..Gives::of(&f.return_type, f.body.as_ref().map_or(&[], |b| &b.statements), false) }, uses, &mut out),
                        Some(Expression::ArrowFunctionExpression(f)) => add(name, own, "call", hidden(p.accessibility), Some(&f.params), f.type_parameters.as_deref(), Gives { whole: p.type_annotation.as_ref().map(|t| &t.type_annotation), ..Gives::of(&f.return_type, &f.body.statements, f.expression) }, uses, &mut out),
                        _ => add(name, own, "read", hidden(p.accessibility), None, None, Gives { of: p.type_annotation.as_ref().map(|t| &t.type_annotation), whole: None, found: p.value.iter().collect(), body: &[] }, uses, &mut out),
                    },
                    _ => {}
                }
            }
            next = self.parent(&(at, name));
        }
        out
    }

    /// What the type of a field says about the parameters of a function in it, as `add` in
    /// `api: Api`: each way to call it, and where that is written. The last one is `true` if
    /// it stands in the class itself. Nothing if the field has no type, an error if it is not
    /// understood.
    fn declared(&self, at: usize, class: &'a Class<'a>, path: &[String]) -> Option<Result<Ways<'a>, Why>> {
        let kind = class.body.body.iter().find_map(|e| match e {
            ClassElement::PropertyDefinition(p) if part(e).is_some_and(|p| p.0 == path[0] && !p.1) => p.type_annotation.as_ref(),
            _ => None,
        })?;
        // That is as good as none.
        if matches!(kind.type_annotation, TSType::TSAnyKeyword(_)) {
            return None;
        }
        let mut next = (at, &kind.type_annotation, true);
        for (n, name) in path[1..].iter().enumerate() {
            let mut found = vec![];
            if self.ways(next, name, 0, &mut found).is_none() {
                return Some(Err(UNCLEAR.into()));
            }
            if n + 2 == path.len() {
                let all: Option<Vec<_>> = found.into_iter().map(|(at, w, here)| match w {
                    Way::Method(p) => Some((at, p, here)),
                    Way::Field(TSType::TSFunctionType(f)) if f.type_parameters.is_none() => Some((at, &*f.params, here)),
                    Way::Field(_) => None,
                }).collect();
                return Some(all.filter(|all| !all.is_empty()).ok_or(UNCLEAR.into()));
            }
            match found[..] {
                [(at, Way::Field(t), here)] => next = (at, t, here),
                _ => return Some(Err(UNCLEAR.into())),
            }
        }
        Some(Err(UNCLEAR.into()))
    }

    /// Everything with this name in an object of that type. Nothing if that is not known.
    fn ways(&self, (at, kind, here): (usize, &'a TSType<'a>, bool), name: &str, deep: u32, out: &mut Vec<(usize, Way<'a>, bool)>) -> Option<()> {
        if deep > 10 {
            return None;
        }
        let all: &[TSSignature] = match kind {
            TSType::TSTypeLiteral(l) => &l.members,
            TSType::TSParenthesizedType(p) => return self.ways((at, &p.type_annotation, here), name, deep + 1, out),
            // `Api | null`
            TSType::TSUnionType(u) => {
                let mut some = u.types.iter().filter(|t| !matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_)));
                let one = some.next()?;
                return if some.next().is_none() { self.ways((at, one, here), name, deep + 1, out) } else { None };
            }
            TSType::TSTypeReference(r) => {
                let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
                let own = self.named(at, &id.name).is_some();
                if let Some(args) = &r.type_arguments {
                    return match (&args.params[..], id.name.as_str()) {
                        ([one], "Readonly" | "Partial" | "Required") if !own => self.ways((at, one, here), name, deep + 1, out),
                        _ => None,
                    };
                }
                return self.ways_of(at, &id.name, name, deep + 1, out);
            }
            _ => return None,
        };
        self.signatures(at, all, name, here, out)
    }

    fn ways_of(&self, at: usize, called: &str, name: &str, deep: u32, out: &mut Vec<(usize, Way<'a>, bool)>) -> Option<()> {
        let (at, called) = if self.named(at, called).is_some() { (at, called.to_string()) } else { self.import(at, called).ok()? };
        let pieces = self.named(at, &called)?;
        for p in pieces {
            match p {
                Piece::Other(Declaration::TSTypeAliasDeclaration(t)) if t.type_parameters.is_none() => self.ways((at, &t.type_annotation, false), name, deep + 1, out)?,
                Piece::Other(Declaration::TSInterfaceDeclaration(i)) if i.type_parameters.is_none() && deep < 10 => {
                    let before = out.len();
                    self.signatures(at, &i.body.body, name, false, out)?;
                    // What is written here goes before what is above.
                    if out.len() == before {
                        for up in &i.extends {
                            let Expression::Identifier(id) = &up.expression else { return None };
                            if up.type_arguments.is_some() {
                                return None;
                            }
                            self.ways_of(at, &id.name, name, deep + 1, out)?;
                        }
                    }
                }
                _ => return None,
            }
        }
        Some(())
    }

    fn signatures(&self, at: usize, all: &'a [TSSignature<'a>], name: &str, here: bool, out: &mut Vec<(usize, Way<'a>, bool)>) -> Option<()> {
        let before = out.len();
        for m in all {
            match m {
                TSSignature::TSMethodSignature(m) if m.key.static_name().is_some_and(|k| k == name) => {
                    if m.type_parameters.is_some() {
                        return None;
                    }
                    out.push((at, Way::Method(&m.params), here));
                }
                TSSignature::TSPropertySignature(p) if p.key.static_name().is_some_and(|k| k == name) => out.push((at, Way::Field(&p.type_annotation.as_ref()?.type_annotation), here)),
                _ => {}
            }
        }
        // `[name: string]: (n: number) => number`
        if out.len() == before {
            out.extend(all.iter().filter_map(|m| if let TSSignature::TSIndexSignature(i) = m { Some((at, Way::Field(&i.type_annotation.type_annotation), here)) } else { None }));
        }
        Some(())
    }

    /// Whether a class extends one of the language.
    fn of_language(&self, at: usize, name: &str) -> bool {
        let mut top = (at, name.to_string());
        for _ in 0..20 {
            let Some(up) = self.parent(&top) else { break };
            top = up;
        }
        self.class(top.0, &top.1).is_some_and(|c| c.super_class.is_some())
    }

    /// Fields that only the class itself may read, as far as the types say.
    pub(super) fn private_fields(&self, at: usize, name: &str) -> Vec<String> {
        self.all_members(at, name).into_iter().filter(|m| !m.own && !m.open).map(|m| m.name).collect()
    }

    /// The class of the object that a function gives, by its type or by what is written there,
    /// and what is given to its type parameters.
    pub(super) fn instance<'x>(&self, at: usize, t: Option<&'x TSType<'a>>, found: &[&'x Expression<'a>], body: &'x [Statement<'a>]) -> Option<(Name, Vec<&'x TSType<'a>>)> {
        let place = |name: &str| -> Option<Name> {
            let to = if self.named(at, name).is_some() { (at, name.to_string()) } else { self.import(at, name).ok()? };
            self.class(to.0, &to.1).map(|_| to)
        };
        match t {
            Some(TSType::TSParenthesizedType(p)) => self.instance(at, Some(&p.type_annotation), found, body),
            Some(TSType::TSUnionType(u)) => {
                let mut all = u.types.iter().filter(|t| !matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_)));
                all.next().filter(|_| all.next().is_none()).and_then(|t| self.instance(at, Some(t), found, body))
            }
            Some(t @ TSType::TSTypeReference(r)) => match &r.type_name {
                TSTypeName::IdentifierReference(id) => Some((place(&id.name)?, given(t))),
                _ => None,
            },
            Some(_) => None,
            None => {
                let made = |e: &'x Expression<'a>| match e.get_inner_expression() {
                    Expression::NewExpression(n) => match &n.callee {
                        Expression::Identifier(id) => Some((id.name.as_str(), n.type_arguments.iter().flat_map(|a| &a.params).collect::<Vec<_>>())),
                        _ => None,
                    },
                    _ => None,
                };
                let one = |e: &'x Expression<'a>| match e.get_inner_expression() {
                    Expression::Identifier(id) => body.iter().find_map(|s| match s {
                        Statement::VariableDeclaration(v) => v.declarations.iter().find(|d| d.id.get_binding_identifier().is_some_and(|n| n.name == id.name))?.init.as_ref(),
                        _ => None,
                    }).and_then(made),
                    _ => made(e),
                };
                let mut all = found.iter().filter(|e| !matches!(e.get_inner_expression(), Expression::NullLiteral(_)) && !e.is_specific_id("undefined")).map(|e| one(e));
                let first = all.next()??;
                let same = all.all(|o| o.is_some_and(|o| o.0 == first.0));
                Some((place(first.0).filter(|_| same)?, first.1))
            }
        }
    }

    /// What anybody can ask of an object of a class: what its methods take and give, and which
    /// of them are getters. The last one says whether that is all. Nothing if it is not known
    /// what its type parameters are.
    pub(super) fn methods(&self, kinds: &Kinds<'_, 'a>, (at, name): &Name, of: &[Value]) -> Option<(Vec<Given>, BTreeMap<String, &'static str>, BTreeSet<String>, bool)> {
        let class = self.class(*at, name)?;
        let mut env = Env::new();
        for (n, p) in class.type_parameters.iter().flat_map(|t| &t.params).enumerate() {
            let kind = match (of.get(n), &p.default) {
                (Some(kind), _) => kind.clone(),
                (None, Some(t)) => kinds.of(*at, t, &env, 0).ok()?,
                _ => return None,
            };
            env.insert(p.name.name.to_string(), kind);
        }
        // Some parts of it cannot be asked for here, and some have several signatures.
        let (mut whole, mut several) = (!self.iterates(*at, name), HashSet::new());
        let mut next = Some((*at, name.clone()));
        for _ in 0..20 {
            let Some(here) = next.take() else { break };
            let c = self.class(here.0, &here.1)?;
            for e in &c.body.body {
                match (e, part(e)) {
                    (ClassElement::MethodDefinition(m), Some((name, false))) if m.value.body.is_none() => _ = several.insert(name),
                    (ClassElement::MethodDefinition(_) | ClassElement::PropertyDefinition(_), Some(_)) | (ClassElement::StaticBlock(_) | ClassElement::TSIndexSignature(_), _) => {}
                    _ => whole = false,
                }
            }
            next = self.parent(&here);
            whole &= next.is_some() || c.super_class.is_none();
        }
        let (mut out, mut backs, mut getters) = (vec![], BTreeMap::new(), BTreeSet::new());
        for m in self.all_members(*at, name).into_iter().filter(|m| m.open && !m.own && ["call", "get", "set"].contains(&m.how)) {
            // What a class above it gets for its type parameters is not known.
            let known = std::ptr::eq(m.from.1, class) || m.from.1.type_parameters.is_none();
            let (own, none) = (if std::ptr::eq(m.from.1, class) { env.clone() } else { Env::new() }, Env::new());
            let from = m.from.0;
            kinds.steps.set(0);
            let env = kinds.generic(from, m.types, if known { &own } else { &none }, 0);
            let typed = m.params.is_none_or(|p| p.items.iter().all(|p| p.type_annotation.is_some() || p.initializer.is_some()) && p.rest.as_ref().is_none_or(|r| r.type_annotation.is_some()));
            let params = match m.params {
                _ if !known || !typed || several.contains(&m.name) => None,
                Some(p) => kinds.list(from, p, &env, &|_, _| None).ok().filter(|all| !all.iter().any(|p| has_class(p) || p["type"]["k"] == "cut" && p["type"]["type"].is_null())),
                None => None,
            };
            let Some(params) = params.filter(|_| out.len() < MOST) else {
                whole = false;
                continue;
            };
            if let Some(v) = m.gives.of.and_then(|t| kinds.of(from, t, &env, 0).ok()) {
                backs.insert(m.name.clone(), asked_for(&v));
            }
            if m.how == "get" {
                getters.insert(m.name.clone());
            }
            if m.how == "set" {
                // `volume.level = 3`
                let name = format!("{}{SETS}", m.name);
                backs.insert(name.clone(), "nothing");
                out.push((vec![name], params));
                continue;
            }
            out.push((vec![m.name], params));
        }
        Some((out, backs, getters, whole))
    }

    pub(super) fn parent(&self, (at, name): &Name) -> Option<Name> {
        let Some(Expression::Identifier(id)) = &self.class(*at, name)?.super_class else { return None };
        match self.named(*at, &id.name) {
            Some(_) => Some((*at, id.name.to_string())),
            None => self.import(*at, &id.name).ok(),
        }
    }

    /// `others` are parts of the class that have changed as well.
    pub(super) fn session(&self, at: usize, name: &str, target: &str, others: &HashSet<String>, nested: (usize, u32)) -> Result<Session, Why> {
        let class = self.class(at, name).ok_or("it was not found")?;
        let all = self.all_members(at, name);
        // Something of the class itself and of its objects may have one name. What uses that
        // name may use both.
        let goal = meant(class, target);
        let is_target = |m: &Member| m.name == goal.0 && m.own == goal.1;
        let target = goal.0.as_str();
        let exact: HashSet<(String, bool)> = others.iter().map(|o| meant(class, o)).collect();
        let is_other = |name: &str, own: bool| exact.contains(&(name.to_string(), own));
        let others: HashSet<String> = exact.iter().map(|o| o.0.clone()).collect();
        let found = all.iter().find(|m| is_target(m) && std::ptr::eq(m.from.1, class));
        let own = found.is_some_and(|m| m.own);
        let maker = all.iter().find(|m| m.how == "new");
        let object = !class.r#abstract && maker.is_none_or(|m| !m.hidden);
        if class.r#abstract && !own {
            return Err("it belongs to an abstract class".into());
        }
        let kinds = Kinds { view: self, nested, open: RefCell::default(), wanted: RefCell::default(), steps: Cell::new(0), copied: Cell::new(0), signed: Cell::new(false), looks: Cell::default(), tied: Cell::default(), vague: Cell::default(), called: Cell::default(), said: RefCell::default() };
        let listed = |m: &Member<'a, 'a>| {
            let (at, class) = m.from;
            kinds.steps.set(0);
            let env = kinds.generic(at, class.type_parameters.as_deref(), &Env::new(), 0);
            let mut env = kinds.generic(at, m.types, &env, 0);
            // `T extends { id: string }` has more than that, or nobody would ask for a type.
            for v in env.values_mut() {
                if let Some(all) = fields(v).filter(|all| !all.is_empty() && !all.iter().any(|f| f[0] == "more")) {
                    *v = with_fields(all.iter().cloned().chain([json!(["more", { "k": "number" }, true])]));
                }
            }
            // `add: (s: string) => void = s => { .. }` says it only there.
            let whole = m.gives.whole.and_then(|t| {
                let was = kinds.signed.replace(true);
                let v = kinds.of(at, t, &env, 0).ok();
                kinds.signed.set(was);
                v?["params"].as_array().cloned()
            });
            let known = |n: usize, p: &FormalParameter<'a>| match (&p.type_annotation, whole.as_ref().and_then(|w| w.get(n))) {
                (None, Some(t)) if t["type"].is_object() && t["rest"] != true => Some(Ok(with_nothing(&t["type"], &t["optional"]))),
                _ => None,
            };
            kinds.list(at, m.params.expect("it is a function"), &env, &known)
        };
        // Which parts lead to one of these, also through others.
        let reach = |goal: &dyn Fn(&str) -> bool| {
            let mut found: HashSet<&str> = HashSet::new();
            loop {
                let more: Vec<&str> = all.iter().filter(|m| !found.contains(m.name.as_str()) && m.uses.iter().any(|u| goal(u) || found.contains(u.as_str()))).map(|m| m.name.as_str()).collect();
                if more.is_empty() {
                    return found;
                }
                found.extend(more);
            }
        };
        let (leads, odd) = (reach(&|n| n == target), reach(&|n| others.contains(n)));
        let mut offers = Offers::default();
        let mut classes = vec![(at, name.to_string())];
        while classes.len() < 20
            && let Some(up) = self.parent(&classes[classes.len() - 1])
        {
            classes.push(up);
        }
        for e in classes.iter().filter_map(|(at, name)| self.class(*at, name)).flat_map(|c| &c.body.body) {
            offers.from = part(e).map(|p| p.0).unwrap_or_default();
            match e {
                ClassElement::PropertyDefinition(p) if !p.r#static => {
                    if let (Some(name), Some(e)) = (p.key.static_name(), &p.value) {
                        offers.object(&[name.to_string()], e);
                    }
                }
                ClassElement::MethodDefinition(m) if !m.r#static => m.value.body.iter().flat_map(|b| &b.statements).for_each(|s| offers.statement(s)),
                _ => {}
            }
        }
        // Only what anybody can read.
        offers.all.retain(|o| all.iter().any(|m| m.name == o.path[0] && m.open && m.how == "read"));
        // Whether one of these may see what the other one does, or change what it sees. It is no
        // only if that is plain. Methods that anybody can call are asked on their own.
        let basic = self.of_language(at, name);
        let mut needed = BTreeMap::new();
        self.need((at, name), at, name, &mut needed)?;
        let far: HashSet<Name> = needed.into_iter().flat_map(|(i, n)| n.far.into_keys().map(move |n| (i, n))).collect();
        // What the types say about the fields, for those that are only read.
        let field_types: RefCell<HashMap<(String, bool), Value>> = RefCell::default();
        let type_of = |m: &Member<'a, 'a>| -> Value {
            if let Some(v) = field_types.borrow().get(&(m.name.clone(), m.own)) {
                return v.clone();
            }
            let (at, class) = m.from;
            let of = |t: &Option<oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>, init: Option<&Expression>| match (t, init.map(|e| e.get_inner_expression())) {
                (Some(t), _) => {
                    kinds.steps.set(0);
                    kinds.of(at, &t.type_annotation, &Env::new(), 0).ok()
                }
                (None, Some(Expression::NumericLiteral(_))) => Some(json!({ "k": "number" })),
                (None, Some(Expression::StringLiteral(_) | Expression::TemplateLiteral(_))) => Some(json!({ "k": "string" })),
                (None, Some(Expression::BooleanLiteral(_))) => Some(json!({ "k": "boolean" })),
                _ => None,
            };
            let found = class.body.body.iter().find_map(|e| match e {
                ClassElement::PropertyDefinition(p) if part(e).is_some_and(|p| p.0 == m.name && p.1 == m.own) => Some(of(&p.type_annotation, p.value.as_ref())),
                ClassElement::MethodDefinition(f) if !m.own && f.kind == MethodDefinitionKind::Constructor => {
                    let p = f.value.params.items.iter().find(|p| (p.accessibility.is_some() || p.readonly) && p.pattern.get_binding_identifier().is_some_and(|id| id.name == m.name.as_str()))?;
                    Some(of(&p.type_annotation, p.initializer.as_deref()))
                }
                _ => None,
            });
            let v = found.flatten().unwrap_or(Value::Null);
            field_types.borrow_mut().insert((m.name.clone(), m.own), v.clone());
            v
        };
        let touched = |from: &[&Member<'a, 'a>]| {
            let (mut out, mut next, mut seen) = (Touches::default(), from.iter().map(|m| m.name.clone()).collect::<Vec<_>>(), HashSet::new());
            let (mut names, mut others): (Vec<Name>, HashSet<String>) = (vec![], HashSet::new());
            // Methods that only the class may call are followed on other objects as well.
            let hidden = |others: &HashSet<String>| others.iter().filter(|o| all.iter().any(|m| m.name == **o && m.how == "call" && !m.open)).cloned().collect::<Vec<_>>();
            while let Some(n) = next.pop() {
                if !seen.insert(n.clone()) {
                    continue;
                }
                let mut found = false;
                for m in all.iter().filter(|m| m.name == n) {
                    found = true;
                    // What a getter or a method does is seen there.
                    if m.how == "read" {
                        out.parts.insert(n.clone());
                    }
                    // What a field holds may do anything if it is called.
                    out.kept |= m.touches.kept;
                    out.all |= m.touches.all || m.touches.called.iter().any(|c| all.iter().any(|o| o.name == *c && matches!(o.how, "read" | "get")));
                    names.extend(m.touches.names.iter().map(|n| (m.from.0, n.clone())));
                    next.extend(m.touches.parts.iter().cloned());
                    out.sets.extend(m.touches.sets.iter().cloned());
                    // Whatever is more than a number or a text may be changed by whoever gets it.
                    for (path, method) in &m.touches.reads {
                        let only_read = all.iter().find(|o| o.name == path[0]).is_some_and(|o| o.how != "read" || only_read(&type_of(o), &path[1..], method.as_deref()));
                        if !only_read {
                            out.sets.insert(path[0].clone());
                        }
                    }
                    out.far |= m.touches.far;
                    others.extend(m.touches.others.iter().cloned());
                    next.extend(hidden(&m.touches.others));
                }
                // Something that a `Map` or a list has itself, or that nobody has declared.
                if !found {
                    let n = if basic { "*".into() } else { n };
                    out.sets.insert(n.clone());
                    out.parts.insert(n);
                }
            }
            match self.variables(names, &classes, &far) {
                Some(more) => {
                    out.names = more.names;
                    out.far |= more.far;
                    out.all |= !hidden(&more.others).is_empty();
                    others.extend(more.others);
                }
                None => (out.all, out.far) = (true, true),
            }
            // Something of another object, which may be one of this class.
            let others: Vec<String> = others.into_iter().filter(|o| all.iter().any(|m| m.name == *o && m.how != "call")).collect();
            out.sets.extend(others.iter().cloned());
            out.parts.extend(others);
            out
        };
        // Making an object also gives the fields their values.
        let making: Vec<&Member> = all.iter().filter(|m| m.how == "new" || m.how == "read" && !m.own).collect();
        let mut made_of = touched(&making);
        // If it cannot be made with some arguments, nobody knows what the fields would be then.
        made_of.sets.extend(making.iter().filter(|m| m.how == "read").map(|m| m.name.clone()));
        let near = |a: &Member<'a, 'a>, b: &Touches| {
            let mut a = touched(&[a]);
            // The value that a field begins with, or what a constructor puts there.
            if changed_kind(&all, &is_target) {
                a.sets.extend(a.parts.clone());
            }
            let shared = |x: &Touches, y: &Touches| !x.names.is_disjoint(&made_of.names) && !y.parts.is_empty();
            b.all || (made_of.kept || made_of.all) && !b.parts.is_empty() || a.all && !(b.parts.is_empty() && b.names.is_empty()) || !a.sets.is_disjoint(&b.parts) || !b.sets.is_disjoint(&a.parts) || !a.names.is_disjoint(&b.names) || shared(&a, b) || shared(b, &a)
        };
        let changed = found.or_else(|| all.iter().find(|m| is_target(m)));
        let (made, object) = match maker {
            Some(m) if object => match listed(m) {
                Ok(made) => (made, true),
                // The class itself can be asked all the same.
                Err(why) if own && why != LARGE => (vec![], false),
                Err(why) => return Err(why),
            },
            _ => (vec![], object),
        };
        // Those that others wait for, as `init` for a method that throws before that.
        let used: HashSet<String> = match changed {
            Some(c) => touched(&[c]).parts.into_iter().chain(offers.all.iter().map(|o| o.path[0].clone())).collect(),
            None => HashSet::new(),
        };
        let mut members = vec![];
        for (i, o) in offers.all.iter().enumerate() {
            let changed_there = o.from == target && !goal.1 || is_other(&o.from, false);
            let class_env = || kinds.generic(at, class.type_parameters.as_deref(), &Env::new(), 0);
            let (params, uses, touches) = match &o.what {
                // Methods that anybody can call are only looked at there if that may be new.
                Offered::Method(to) => match all.iter().find(|m| m.name == *to && m.how == "call" && !m.own) {
                    Some(m) if !m.open || changed_there => (listed(m), HashSet::from([to.clone()]), Some(touched(&[m]))),
                    _ => continue,
                },
                Offered::Written(params, uses) => {
                    kinds.steps.set(0);
                    let typed = params.items.iter().all(|p| p.type_annotation.is_some() || p.initializer.is_some());
                    (if typed { kinds.list(at, params, &class_env(), &|_, _| None) } else { Err(UNCLEAR.into()) }, uses.clone(), None)
                }
            };
            // Whoever calls it there goes by the type of the field.
            let ways: Vec<Result<Vec<Value>, Why>> = match all.iter().find(|m| m.name == o.path[0]).and_then(|m| self.declared(m.from.0, m.from.1, &o.path)) {
                Some(Ok(ways)) => ways.into_iter().map(|(at, p, here)| {
                    kinds.steps.set(0);
                    kinds.list(at, p, &if here { class_env() } else { Env::new() }, &|_, _| None)
                }).collect(),
                Some(Err(why)) => vec![Err(why)],
                // Two methods may put something else there.
                None if offers.all.iter().filter(|x| x.path == o.path).count() > 1 => vec![Err("it is not always the same function".into())],
                None => vec![params],
            };
            let reaches = |set: &HashSet<&str>| uses.iter().any(|u| set.contains(u.as_str()));
            let to_it = uses.contains(target) || reaches(&leads);
            let plain = matches!(&o.what, Offered::Written(_, uses) if uses.is_empty()) && o.plain;
            let before = offers.all[..i].iter().filter(|x| x.path == o.path).count();
            for (n, params) in ways.into_iter().enumerate() {
                let name = match (before, n) {
                    (0, 0) => o.path.join("."),
                    _ => format!("{} ({}.{})", o.path.join("."), before + 1, n + 1),
                };
                let mut v = json!({ "name": name, "path": o.path, "own": false, "how": "call", "open": true, "target": false, "leads": to_it, "opens": false,
                    "odd": is_other(&o.from, false) || uses.iter().any(|u| others.contains(u)) || reaches(&odd),
                    "far": !plain && touches.as_ref().is_none_or(|t| t.far), "near": !plain && (to_it || touches.as_ref().is_none_or(|t| changed.is_none_or(|c| near(c, t)))) });
                match params {
                    Ok(p) => v["params"] = p.into(),
                    Err(why) => v["why"] = why.into(),
                }
                members.push(v);
            }
        }
        for m in all.iter().filter(|m| (m.open || is_target(m)) && m.how != "new") {
            let mut v = json!({ "name": m.name, "own": m.own, "how": m.how, "open": m.open, "target": is_target(m), "label": label(&m.name, m.own, all.iter().any(|o| o.name == m.name && o.own != m.own)), "leads": leads.contains(m.name.as_str()), "opens": !is_target(m) && m.how == "call" && !m.own && !touched(&[m]).sets.is_disjoint(&used), "far": touched(&[m]).far, "near": !is_target(m) && (leads.contains(m.name.as_str()) && changed.is_none_or(|c| !c.open || c.how == "read") || changed.is_none_or(|c| near(c, &touched(&[m])))), "odd": !is_target(m) && (is_other(&m.name, m.own) || odd.contains(m.name.as_str())) });
            if m.params.is_some() {
                match listed(m) {
                    Ok(p) => v["params"] = p.into(),
                    Err(why) if why == LARGE && nested != NESTED[NESTED.len() - 1] => return Err(why),
                    Err(why) => v["why"] = why.into(),
                }
            }
            if m.how != "set" {
                let (at, class) = m.from;
                kinds.steps.set(0);
                let env = kinds.generic(at, class.type_parameters.as_deref(), &Env::new(), 0);
                kinds.tied.set(false);
                let (mut given, backs) = kinds.gives(at, m.types, m.gives.of, &m.gives.found, m.gives.body, &env);
                with_one(&mut given);
                // `go: () => void = () => ++this.n` gives nothing that anybody looks at.
                if let Some(t) = m.gives.whole
                    && let Ok(v_type) = kinds.of(at, t, &env, 0)
                    && v_type["k"] == "function"
                {
                    v["back"] = asked_for(&v_type["of"]).into();
                }
                v["tied"] = kinds.tied.get().into();
                v["gives"] = given.into_iter().map(|(path, params)| json!({ "back": backs.get(&path.join(".")), "path": path, "params": params })).collect();
            }
            members.push(v);
        }
        let mut hows: Vec<_> = all.iter().filter(|m| is_target(m) && std::ptr::eq(m.from.1, class)).map(|m| m.how).collect();
        hows.sort();
        let uses = all.iter().filter(|m| is_target(m)).flat_map(|m| m.uses.iter().cloned()).collect();
        let steady = all.iter().map(|m| m.name.clone()).filter(|n| !others.contains(n)).collect();
        let fields: HashSet<String> = all.iter().filter(|m| m.how == "read").map(|m| m.name.clone()).collect();
        let (mut touched, mut next) = (HashSet::new(), vec![target.to_string()]);
        while let Some(n) = next.pop() {
            for used in all.iter().filter(|m| m.name == n).flat_map(|m| &m.uses) {
                if touched.insert(used.clone()) {
                    next.push(used.clone());
                }
            }
        }
        touched.insert(target.into());
        Ok(Session { made, types: kinds.types()?, members, target: hows, object, basic: self.of_language(at, name), inner: self.private_fields(at, name), iterates: self.iterates(at, name), own, uses, steady, fields, touched, maker: (changed.is_none_or(|c| near(c, &made_of)), made_of.far) })
    }
}

impl Session {
    pub fn size(&self) -> usize {
        // Of many methods, each run uses only a few.
        self.made.iter().chain([&self.types]).map(|v| parts(v, PARTS)).sum::<usize>() + self.members.iter().map(|m| parts(&m["params"], PARTS)).sum::<usize>() / 4
    }

    /// Whether a getter has become a field, or a field a getter. Both are read in the same way.
    pub fn another_way(&self, now: &Session) -> bool {
        matches!((&self.target[..], &now.target[..]), (["get"], ["read"]) | (["read"], ["get"]))
    }

    /// What both versions can be asked for.
    pub fn both(&self, now: &Session, at: usize, class: &str, found: &Types) -> Result<Value, Why> {
        if self.target != now.target && !self.another_way(now) || self.own != now.own {
            return Err("it is another part of the class now".into());
        }
        // Another object of the same class can be made.
        fn own(v: &mut Value, class: &Value) {
            if v["class"] == *class {
                *v = json!({ "k": "own" });
            } else if v["k"] == "or" {
                v["of"].as_array_mut().into_iter().flatten().for_each(|v| own(v, class));
            } else if v["k"] == "list" {
                own(&mut v["of"], class);
            }
        }
        let class = json!([at, class]);
        // Those that may matter, but cannot be called in the same way in both versions.
        let mut gone = vec![];
        let mut members = vec![];
        let said = |m: &Value| m["label"].as_str().or(m["name"].as_str()).unwrap_or_default().to_string();
        for a in &self.members {
            // Whoever reads a field does not see that it is a getter now.
            let seen = |m: &Value| m["how"] == "read" || m["how"] == "get";
            let Some(b) = now.members.iter().find(|b| ["name", "own"].iter().all(|k| a[*k] == b[*k]) && (a["how"] == b["how"] || seen(a) && seen(b))) else { continue };
            let mut m = b.clone();
            if a["how"] != b["how"] {
                m["how"] = "read".into();
            }
            for k in ["odd", "leads", "near", "far", "opens"] {
                m[k] = (a[k] == true || b[k] == true).into();
            }
            m["open"] = (a["open"] == true && b["open"] == true).into();
            if let Some(why) = [a, b].iter().find_map(|m| m["why"].as_str()) {
                match m["target"] == true && m["open"] == true {
                    true => return Err(why.into()),
                    false => {
                        if m["near"] == true && m["open"] == true {
                            gone.push(json!(format!("it may depend on `{}`, which is not tried: {why}", said(&m))));
                        }
                        continue;
                    }
                }
            }
            if let (Some(was), Some(is)) = (a["params"].as_array(), b["params"].as_array()) {
                match agreed(was.clone(), is.clone(), found) {
                    Ok(mut all) => {
                        all.iter_mut().for_each(|p| own(&mut p["type"], &class));
                        m["params"] = all.into();
                    }
                    Err(why) if m["target"] == true && m["open"] == true => return Err(why),
                    Err(_) => {
                        if m["near"] == true && m["open"] == true {
                            gone.push(json!(format!("it may depend on `{}`, whose parameters have other types now", said(&m))));
                        }
                        continue;
                    }
                }
            }
            // Those that one of them does not give, or that take something else, are not called.
            let given = a["gives"].as_array().into_iter().flatten().filter_map(|was| {
                let is = b["gives"].as_array()?.iter().find(|g| g["path"] == was["path"])?;
                let list = |g: &Value| g["params"].as_array().cloned().unwrap_or_default();
                let mut params = agreed(list(was), list(is), found).ok()?;
                params.iter_mut().for_each(|p| own(&mut p["type"], &class));
                let back = if was["back"] == is["back"] { is["back"].clone() } else { Value::Null };
                Some(json!({ "path": was["path"], "params": params, "back": back }))
            });
            // Only of these it matters what the functions do that they give. One may have to do
            // with the changed part in only one of the versions.
            m["gives"] = if ["target", "leads", "near"].iter().any(|k| m[*k] == true) { given.collect() } else { json!([]) };
            if m["near"] == true && m["open"] == true && (a["tied"] == true || b["tied"] == true) {
                gone.push(json!(format!("it may depend on a function that `{}` gives, and what that takes depends on what was given before", said(&m))));
            }
            if a["back"] != b["back"] {
                m["back"] = Value::Null;
            }
            members.push(m);
        }
        // If nobody can use it from outside, others may come to it.
        let asked = members.iter().any(|m| m["target"] == true && m["open"] == true && m["how"] != "read");
        let inner = [&self.inner[..], &now.inner].concat();
        // Whether each version of it could stand among the others of the other version.
        let alone = self.uses.union(&now.uses).all(|n| self.steady.contains(n) && now.steady.contains(n));
        // What it did before may be done to a field that is gone, which nobody reads now: that
        // may look like an effect. A new field does no harm, as the old text knows nothing of it.
        let fits = self.touched.iter().all(|n| !self.fields.contains(n) || now.fields.contains(n));
        let always = matches!(self.target[..], ["new" | "read"]) || self.another_way(now);
        let object = self.object && now.object;
        if !object && !members.iter().any(|m| m["own"] == true && m["open"] == true) {
            return Err("nobody outside of the class can make an object of it".into());
        }
        members.retain(|m| m["open"] == true);
        Ok(json!({ "id": class, "object": object, "own": self.own, "basic": self.basic || now.basic, "inner": inner, "iterates": self.iterates && now.iterates, "members": members, "gone": gone, "asked": asked, "always": always, "alone": alone, "fits": fits, "maker": { "name": "constructor", "near": self.maker.0 || now.maker.0, "far": self.maker.1 || now.maker.1 } }))
    }
}
