//! Constant objects and lists such as `const RATES = { gold: 20, silver: 10 }`.
//!
//! `const` only keeps the name: what is inside can still be changed. So a table
//! counts as constant only if it is frozen, or if every use of its name in the
//! file is known to read a single value. Whatever is not recognised as such a
//! use is taken for one that changes the table.

use crate::ast::Kind;
use oxc_ast::ast as js;
use oxc_span::{GetSpan, Span};
use oxc_syntax::operator::{BinaryOperator, UnaryOperator};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Entries that are looked at in one object or list.
const MAX_ENTRIES: usize = 200;

#[derive(Clone, Debug)]
pub(crate) enum Node {
    Int(i64),
    Bool(bool),
    Text(Rc<str>),
    Object(Rc<[(String, Node)]>),
    List(Rc<[Node]>),
    /// `new Set([...])`, which can only be asked with `has`.
    Set(Rc<[Node]>),
    /// Something else. Nothing is proved about it, so it may change.
    Unknown,
}

#[derive(Clone, Debug)]
pub(crate) struct Table {
    pub node: Node,
    /// Neither the table nor an object or list in it can be changed.
    frozen: bool,
    /// Written with `as const` and without another type, so that TypeScript
    /// refuses changes in all files.
    readonly: bool,
    /// It is an `enum`.
    named: bool,
}

impl Table {
    /// TypeScript refuses to change an `enum`, in all files.
    pub fn of_enum(node: Node) -> Table {
        Table { node, frozen: false, readonly: true, named: true }
    }

    /// An item of a list, for code that only reads it.
    pub fn of(node: Node) -> Table {
        Table { node, frozen: true, readonly: true, named: false }
    }
}

impl Node {
    fn is_group(&self) -> bool {
        matches!(self, Node::Object(_) | Node::List(_) | Node::Set(_))
    }

    fn entries(&self) -> Vec<&Node> {
        match self {
            Node::Object(all) => all.iter().map(|e| &e.1).collect(),
            Node::List(all) | Node::Set(all) => all.iter().collect(),
            _ => vec![],
        }
    }

    pub fn entry(&self, name: &str) -> Option<Node> {
        match self {
            Node::Object(all) => all.iter().find(|e| e.0 == name).map(|e| e.1.clone()),
            Node::List(all) if name == "length" => Some(Node::Int(all.len() as i64)),
            Node::List(all) => {
                all.iter().enumerate().find(|(i, _)| i.to_string() == name).map(|e| e.1.clone())
            }
            _ => None,
        }
    }
}

impl Table {
    /// The table that is written down here. `value` knows plain constants, and
    /// `object` says whether `Object` is the one of JavaScript. A variable that
    /// is `typed` can allow changes that `as const` does not.
    pub fn new(e: &js::Expression, object: bool, typed: bool, value: &dyn Fn(&js::Expression) -> Option<Kind>) -> Option<Table> {
        let (node, frozen) = build(e, object, value);
        node.is_group().then(|| {
            let mut table = Table { node, frozen, readonly: false, named: false };
            // `as const` does not keep anybody from adding to a set.
            table.readonly = is_const(e) && !typed && !table.has_set();
            table
        })
    }

    pub fn has_set(&self) -> bool {
        fn has(n: &Node) -> bool {
            matches!(n, Node::Set(_)) || n.entries().into_iter().any(has)
        }
        has(&self.node)
    }

    /// The variable is a `ReadonlySet`, so that TypeScript refuses changes in all files.
    pub fn read_only_set(self, typed: Option<&js::TSType>) -> Table {
        let is = matches!(typed, Some(js::TSType::TSTypeReference(t)) if t.type_name.get_identifier_reference().is_some_and(|id| id.name == "ReadonlySet"));
        Table { readonly: self.readonly || is && matches!(self.node, Node::Set(_)), ..self }
    }

    /// Whether every value in it is known, so that nothing else ran for it.
    pub fn is_known(&self) -> bool {
        fn known(n: &Node) -> bool {
            !matches!(n, Node::Unknown) && n.entries().into_iter().all(known)
        }
        known(&self.node)
    }

    /// Why the table may be different later on, going by one whole file.
    /// `object` is the same as for [`Self::new`].
    pub fn changes(&self, uses: &Uses, object: bool, exported: bool, places: impl Iterator<Item = Span>) -> Option<String> {
        const FREEZE: &str = "wrap it, and every object or list in it, in `Object.freeze(...)`";
        if self.frozen {
            return None;
        }
        let set = self.has_set();
        if exported && !self.readonly && set {
            return Some("other files could change what is inside; leave out `export`, or give a set the type `ReadonlySet<...>`".into());
        }
        if exported && !self.readonly {
            return Some(format!("other files could change what is inside; write `as const` after it, or {FREEZE}"));
        }
        for at in places {
            let reads = |steps: &Vec<Step>| {
                let real = object || !matches!(steps.last(), Some(Step::Names | Step::Entries));
                real && only_reads(&self.node, steps)
            };
            if !uses.harmless.contains(&at) && !uses.reads.get(&at).is_some_and(reads) {
                if self.named {
                    return Some("of an `enum`, only `E.Name` and `E[n]` are supported, for names and numbers that it has; this file uses it in another way".into());
                }
                if set {
                    return Some("this file uses it in a way that could change what is inside; of a set, only `has` is supported here".into());
                }
                return Some(format!("this file uses it in a way that could change what is inside; {FREEZE}"));
            }
        }
        None
    }
}

/// The value, and whether it can never change.
fn build(e: &js::Expression, object: bool, value: &dyn Fn(&js::Expression) -> Option<Kind>) -> (Node, bool) {
    let mut e = e.get_inner_expression();
    let mut frozen = false;
    if let js::Expression::CallExpression(c) = e
        && object
        && !c.optional
        && of_object(&c.callee) == Some("freeze")
        && let [a] = c.arguments.as_slice()
        && let Some(a) = a.as_expression()
    {
        (e, frozen) = (a.get_inner_expression(), true);
    }
    let node = match e {
        js::Expression::ObjectExpression(o) if o.properties.len() <= MAX_ENTRIES => {
            let mut all: Vec<(String, Node)> = vec![];
            for p in &o.properties {
                let js::ObjectPropertyKind::ObjectProperty(p) = p else { return (Node::Unknown, false) };
                let broken = match &p.key {
                    js::PropertyKey::StringLiteral(s) => s.lone_surrogates,
                    // JavaScript writes large numbers and fractions in its own way.
                    js::PropertyKey::NumericLiteral(n) => n.value.fract() != 0.0 || n.value >= 1e9,
                    _ => false,
                };
                let name = p.key.static_name().filter(|n| {
                    p.kind == js::PropertyKind::Init && !p.computed && !broken && n != "__proto__"
                });
                let Some(name) = name.filter(|n| all.iter().all(|e| e.0 != *n)) else {
                    return (Node::Unknown, false);
                };
                let (node, fixed) = build(&p.value, object, value);
                frozen &= fixed;
                all.push((name.to_string(), node));
            }
            Node::Object(all.into())
        }
        js::Expression::ArrayExpression(a) if a.elements.len() <= MAX_ENTRIES => {
            let mut all = vec![];
            for item in &a.elements {
                let Some(item) = item.as_expression() else { return (Node::Unknown, false) };
                let (node, fixed) = build(item, object, value);
                frozen &= fixed;
                all.push(node);
            }
            Node::List(all.into())
        }
        js::Expression::NewExpression(n) if matches!(&n.callee, js::Expression::Identifier(id) if id.name == "Set") => {
            let [a] = n.arguments.as_slice() else { return (Node::Unknown, false) };
            let Some(js::Expression::ArrayExpression(a)) = a.as_expression().map(|a| a.get_inner_expression()) else {
                return (Node::Unknown, false);
            };
            let mut all = vec![];
            for item in a.elements.iter().take(MAX_ENTRIES + 1) {
                let Some(item) = item.as_expression() else { return (Node::Unknown, false) };
                all.push(build(item, object, value).0);
            }
            // `freeze` does not keep anybody from adding to it.
            return match all.len() > MAX_ENTRIES || all.iter().any(Node::is_group) {
                true => (Node::Unknown, false),
                false => (Node::Set(all.into()), false),
            };
        }
        js::Expression::StringLiteral(s) if !s.lone_surrogates => return (Node::Text(s.value.as_str().into()), true),
        e => {
            let node = match value(e) {
                Some(Kind::Int(n)) => Node::Int(n),
                Some(Kind::Bool(b)) => Node::Bool(b),
                Some(Kind::Text(_, s)) => Node::Text(s),
                _ => Node::Unknown,
            };
            return (node, true);
        }
    };
    (node, frozen)
}

/// Whether it ends in `as const`.
pub fn is_const(e: &js::Expression) -> bool {
    match e {
        js::Expression::ParenthesizedExpression(e) => is_const(&e.expression),
        js::Expression::TSSatisfiesExpression(e) => is_const(&e.expression),
        js::Expression::TSAsExpression(e) => e.type_annotation.is_const_type_reference(),
        _ => false,
    }
}

/// The `f` in `Object.f`.
fn of_object<'b>(callee: &'b js::Expression) -> Option<&'b str> {
    match callee {
        js::Expression::StaticMemberExpression(m) if !m.optional => match &m.object {
            js::Expression::Identifier(id) if id.name == "Object" => Some(m.property.name.as_str()),
            _ => None,
        },
        _ => None,
    }
}

/// `"a" + "b"`.
fn joined(e: &js::Expression) -> Option<String> {
    match e.get_inner_expression() {
        js::Expression::StringLiteral(s) => Some(s.value.to_string()),
        js::Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => Some(joined(&b.left)? + &joined(&b.right)?),
        _ => None,
    }
}

/// Names for the object that has all global names.
const GLOBAL: [&str; 4] = ["globalThis", "global", "window", "self"];

/// Names in the global object with which a part of `Object` or `Array` can be replaced.
fn leads_on(name: &str) -> bool {
    is_builtin(name) || GLOBAL.contains(&name) || ["eval", "Function", "Reflect"].contains(&name)
}

/// Names that every object has. As a global name, two of them lead to what all
/// objects share.
pub(crate) const OF_ALL: [&str; 12] = [
    "constructor", "__proto__", "toString", "toLocaleString", "valueOf", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
    "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__",
];

/// Functions of `Object`, `Array`, `Set`, `String`, `Number` and `Boolean` that neither give
/// these out nor change them, as `Object.valueOf()` does.
fn keeps(name: &str) -> bool {
    [
        "keys", "values", "entries", "assign", "freeze", "is", "fromEntries", "create", "hasOwn", "isFrozen", "seal", "isSealed", "preventExtensions", "isExtensible",
        "defineProperty", "defineProperties", "getOwnPropertyNames", "getOwnPropertyDescriptor", "getOwnPropertyDescriptors", "getOwnPropertySymbols", "groupBy",
        "isArray", "from", "of", "fromAsync", "fromCharCode", "fromCodePoint", "raw", "isInteger", "isSafeInteger", "isFinite", "isNaN", "parseInt", "parseFloat",
    ]
    .contains(&name)
}

/// What turns values into texts and numbers.
fn converts(name: &str) -> bool {
    matches!(name, "String" | "Number" | "Boolean")
}

fn is_builtin(name: &str) -> bool {
    name == "Object" || name == "Array"
}

/// One step from a table to something in it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Step {
    Entry(String),
    /// Some entry, which one is only known when the code runs.
    Any,
    /// Only the names of the entries are used.
    Names,
    /// The entries are given out, in a new list or one by one.
    Entries,
    /// Like that, for a list only.
    Items,
    /// Whether something is in a set.
    Has,
}

/// How a file uses names, as far as it matters for tables.
#[derive(Default)]
pub(crate) struct Uses {
    /// Where a name is only used to read what these steps lead to.
    reads: HashMap<Span, Vec<Step>>,
    /// In types, and where a name is exported.
    harmless: HashSet<Span>,
    /// Members that are read, but not only for their value.
    barred: HashSet<Span>,
    pub exported: HashSet<String>,
    /// Uses of `Object` and `Array` that leave them as they are.
    plain: HashSet<Span>,
    /// Something in `Object` or `Array` may be replaced.
    pub patched: bool,
    /// Whether something is stored as `x.Set` or `x.has`.
    pub sets: bool,
    /// Whether `String`, `Number` or `Boolean` may be something else.
    pub converts: bool,
    /// Whether somebody gets one of them, and could change their methods. That
    /// changes nothing for `String(n)`.
    pub given: bool,
    /// The same, if these names are not variables of the file.
    pub global: Vec<(String, Span)>,
    /// `X.prototype`, which is fine if `X` is a class or function of the file, or
    /// nothing that the file names.
    pub prototypes: Vec<(String, Span)>,
    /// Classes and functions, by the place of their name.
    pub made: HashSet<Span>,
}

/// Whether nothing that can be changed is given out.
fn only_reads(node: &Node, steps: &[Step]) -> bool {
    let flat = |n: &Node| n.entries().iter().all(|e| !e.is_group());
    let Some((step, rest)) = steps.split_first() else { return !node.is_group() };
    match step {
        // Plain values cannot change, and nothing is proved about unknown ones.
        _ if !node.is_group() => true,
        Step::Has => matches!(node, Node::Set(_)),
        _ if matches!(node, Node::Set(_)) => false,
        Step::Names => true,
        Step::Entries => flat(node),
        Step::Items => matches!(node, Node::List(_)) && flat(node),
        Step::Any => node.entries().iter().all(|e| only_reads(e, rest)),
        Step::Entry(name) => match node.entry(name) {
            Some(e) => only_reads(&e, rest),
            // `LIST[7]` beyond the end is nothing, but `LIST.push` is something.
            None => match node {
                Node::List(_) => name.bytes().all(|b| b.is_ascii_digit()),
                _ => rest.is_empty() && !OF_ALL.contains(&&**name),
            },
        },
    }
}

/// `T.a[k].b`: where `T` is, and the steps after it.
pub(crate) fn chain(e: &js::Expression) -> Option<(Span, Vec<Step>)> {
    let (inside, step) = match e.get_inner_expression() {
        js::Expression::Identifier(id) => return Some((id.span, vec![])),
        js::Expression::StaticMemberExpression(m) if !m.optional => {
            (&m.object, Step::Entry(m.property.name.to_string()))
        }
        js::Expression::ComputedMemberExpression(m) if !m.optional => (&m.object, index(&m.expression)),
        _ => return None,
    };
    let (at, mut steps) = chain(inside)?;
    steps.push(step);
    Some((at, steps))
}

/// What is between the brackets.
pub(crate) fn index(e: &js::Expression) -> Step {
    match e.get_inner_expression() {
        js::Expression::StringLiteral(s) if !s.lone_surrogates => Step::Entry(s.value.to_string()),
        js::Expression::NumericLiteral(n) if n.value.fract() == 0.0 && n.value < 1e9 => {
            Step::Entry((n.value as i64).to_string())
        }
        _ => Step::Any,
    }
}

/// These are called for every such node, before what is in it is visited. The
/// first note about a place counts, so the longest chain wins.
impl Uses {
    fn read(&mut self, e: &js::Expression, last: Option<Step>) {
        if let Some((at, mut steps)) = chain(e) {
            steps.extend(last);
            if !steps.is_empty() {
                self.reads.entry(at).or_insert(steps);
            }
        }
    }

    fn bar(&mut self, e: &js::Expression) {
        self.barred.insert(e.get_inner_expression().span());
    }

    /// Any expression that is not assigned to.
    pub fn expression(&mut self, e: &js::Expression) {
        if !self.barred.contains(&e.get_inner_expression().span()) {
            self.read(e, None);
        }
    }

    /// `Object` and `Array` can be called, compared, and asked for a method that
    /// is called at once. Whoever gets them in another way could replace `freeze`.
    fn plain(&mut self, e: &js::Expression) {
        if let js::Expression::Identifier(id) = e {
            self.plain.insert(id.span);
        }
    }

    pub fn name(&mut self, id: &js::IdentifierReference) {
        // What `eval` runs can use every name.
        let given = is_builtin(&id.name) || id.name == "globalThis";
        self.patched |= given && !self.plain.contains(&id.span) || ["eval", "Function", "Reflect", "constructor", "__proto__"].contains(&&*id.name);
        self.given |= converts(&id.name) && !self.plain.contains(&id.span);
        // Whoever gets the global object can replace everything in it.
        self.global(id, GLOBAL[1..].contains(&&*id.name) && !self.plain.contains(&id.span));
    }

    /// `typeof window` only asks whether it is there.
    pub fn type_of(&mut self, e: &js::Expression) {
        self.plain(e);
    }

    /// A field, wherever it is named. These lead from any object to what all
    /// objects of its kind share.
    pub fn field(&mut self, name: &str) {
        self.patched |= ["constructor", "__proto__", "prototype"].contains(&name);
    }

    /// `x.constructor` that nobody gets, as in `x.constructor === Object`.
    fn only_asked(&mut self, e: &js::Expression) {
        if let js::Expression::StaticMemberExpression(m) = e.without_parentheses() {
            self.plain.insert(m.span);
        }
    }

    pub fn member(&mut self, m: &js::StaticMemberExpression) {
        if m.property.name == "name" {
            self.only_asked(&m.object);
        }
        if !self.plain.contains(&m.span) {
            match &m.object {
                // `Object` and `Array` are noticed by name.
                js::Expression::Identifier(id) if m.property.name == "prototype" => {
                    self.prototypes.push((id.name.to_string(), id.span));
                }
                _ => self.field(&m.property.name),
            }
        }
        if let js::Expression::Identifier(id) = &m.object
            && converts(&id.name)
            && m.property.name != "prototype"
        {
            // `Number.MAX_SAFE_INTEGER`
            self.plain(&m.object);
        }
        if let js::Expression::Identifier(id) = &m.object
            && GLOBAL.contains(&&*id.name)
        {
            self.converts |= converts(&m.property.name);
            self.global(id, leads_on(&m.property.name));
            if id.name != "globalThis" {
                self.plain(&m.object);
            }
        }
        if let js::Expression::Identifier(id) = &m.object
            && id.name == "globalThis"
            && !is_builtin(&m.property.name)
        {
            self.name_in_global(&m.property.name);
            self.plain(&m.object);
        }
    }

    /// `x[...]`, where the name in the brackets may only be known later.
    pub fn computed(&mut self, m: &js::ComputedMemberExpression) {
        if let js::Expression::Identifier(id) = &m.object
            && GLOBAL.contains(&&*id.name)
        {
            self.converts |= !matches!(&m.expression, js::Expression::StringLiteral(s) if !converts(&s.value));
            self.global(id, !matches!(&m.expression, js::Expression::StringLiteral(s) if !leads_on(&s.value)));
            if id.name != "globalThis" {
                self.plain(&m.object);
            }
        }
    }

    fn global(&mut self, id: &js::IdentifierReference, patches: bool) {
        if patches {
            self.global.push((id.name.to_string(), id.span));
        }
    }

    fn name_in_global(&mut self, name: &str) {
        self.patched |= ["eval", "Function", "Reflect", "globalThis"].contains(&name);
    }

    pub fn new_object(&mut self, n: &js::NewExpression) {
        self.plain(&n.callee);
    }

    pub fn binary(&mut self, b: &js::BinaryExpression) {
        use BinaryOperator as Op;
        if b.operator == Op::Addition
            && let Some(text) = joined(&b.left).zip(joined(&b.right))
        {
            self.field(&(text.0 + &text.1));
        }
        if matches!(b.operator, Op::Instanceof | Op::StrictEquality | Op::StrictInequality) {
            for e in [&b.left, &b.right] {
                self.plain(e);
                self.only_asked(e);
            }
        }
    }

    pub fn call(&mut self, c: &js::CallExpression) {
        self.patched |= matches!(of_object(&c.callee), Some("getPrototypeOf" | "setPrototypeOf"));
        self.plain(&c.callee);
        if let js::Expression::StaticMemberExpression(m) = &c.callee {
            let builtin = matches!(&m.object, js::Expression::Identifier(id) if is_builtin(&id.name) || converts(&id.name) || id.name == "Set" || id.name == "Map");
            if !builtin || !m.optional && keeps(&m.property.name) {
                self.plain(&m.object);
            }
            // `list.map(Number)`. Should `map` be a function of the file instead, what
            // it does to `prototype` or `toString` is noticed there.
            if ["map", "flatMap", "filter", "some", "every", "find", "findIndex", "findLast", "findLastIndex"].contains(&m.property.name.as_str())
                && let Some(a @ js::Expression::Identifier(id)) = c.arguments.first().and_then(|a| a.as_expression())
                && converts(&id.name)
            {
                self.plain(a);
            }
            // `Array.prototype.slice.call(x)`
            if ["call", "apply"].contains(&m.property.name.as_str())
                && let js::Expression::StaticMemberExpression(m) = &m.object
                && let js::Expression::StaticMemberExpression(m) = &m.object
                && m.property.name == "prototype"
            {
                self.plain(&m.object);
            }
        }
        if let Some(name) = of_object(&c.callee)
            && let [a] = c.arguments.as_slice()
            && let Some(a) = a.as_expression()
        {
            match name {
                "keys" => self.read(a, Some(Step::Names)),
                "values" | "entries" => self.read(a, Some(Step::Entries)),
                _ => {}
            }
        }
        if let js::Expression::StaticMemberExpression(m) = &c.callee
            && ["indexOf", "lastIndexOf", "includes", "join"].contains(&m.property.name.as_str())
        {
            self.read(&m.object, Some(Step::Items));
        }
        if let js::Expression::StaticMemberExpression(m) = &c.callee
            && m.property.name == "has"
        {
            self.read(&m.object, Some(Step::Has));
        }
        // The third argument of the function would be the list itself. An object can
        // have a method with such a name that changes it.
        if let js::Expression::StaticMemberExpression(m) = &c.callee
            && ["some", "every"].contains(&m.property.name.as_str())
            && let [f] = c.arguments.as_slice()
            && let Some(js::Expression::ArrowFunctionExpression(f)) = f.as_expression().map(|f| f.get_inner_expression())
            && f.params.items.len() < 3
            && f.params.rest.is_none()
        {
            self.read(&m.object, Some(Step::Items));
        }
        // A method gets the object that it is called on.
        self.bar(&c.callee);
    }

    pub fn tag(&mut self, t: &js::TaggedTemplateExpression) {
        self.bar(&t.tag);
    }

    pub fn unary(&mut self, u: &js::UnaryExpression) {
        if u.operator == UnaryOperator::Delete {
            self.bar(&u.argument);
        }
    }

    pub fn for_of(&mut self, f: &js::ForOfStatement) {
        self.read(&f.right, Some(Step::Items));
    }

    pub fn target(&mut self, t: &js::SimpleAssignmentTarget) {
        if let Some(e) = t.get_expression() {
            self.bar(e);
        }
        // `x.Object = ...` and `x.freeze = ...`, whatever `x` is.
        let inner = t.get_expression().and_then(|e| e.get_inner_expression().as_member_expression());
        if let Some(name) = t.as_member_expression().or(inner).and_then(|m| m.static_property_name()) {
            self.patched |= ["Object", "freeze"].contains(&name);
            self.sets |= ["Set", "Map", "has", "get"].contains(&name);
            self.converts |= converts(name);
            self.given |= name == "toString";
        }
    }

    pub fn export(&mut self, s: &js::ExportSpecifier) {
        if let js::ModuleExportName::IdentifierReference(id) = &s.local {
            self.exported.insert(id.name.to_string());
            self.harmless.insert(id.span);
        }
    }

    /// Whether this use of `Set` leaves it as it is, as `new Set(...)` does.
    pub fn is_plain(&self, at: Span) -> bool {
        self.plain.contains(&at) || self.harmless.contains(&at)
    }

    /// These uses are in a type.
    pub fn types(&mut self, places: impl Iterator<Item = Span>) {
        self.harmless.extend(places);
    }
}
