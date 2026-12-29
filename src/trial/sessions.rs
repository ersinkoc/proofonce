//! Methods of classes. An object is made and asked for this and that, as a program would
//! do it, and among the calls is the one that has changed.

use super::*;
use crate::changed::{field_function, part};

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
    /// Other parts of the object that it uses.
    uses: HashSet<String>,
    touches: Touches,
}

/// What a part of a class has to do with, to know whether two of them can matter to each other.
#[derive(Default, Clone)]
struct Touches {
    /// Names of the class itself and of those above it.
    own: Vec<String>,
    /// Parts of the object, or of the class.
    parts: HashSet<String>,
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
}

impl<'a> Visit<'a> for Touches {
    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        self.kept |= self.deep > 0 && self.is_own(&m.object);
        match self.is_own(&m.object) {
            // From there it may come to all of the class.
            true if m.property.name == "constructor" => self.all = true,
            true => _ = self.parts.insert(m.property.name.to_string()),
            false => {
                self.others.insert(m.property.name.to_string());
                walk::walk_static_member_expression(self, m);
            }
        }
    }

    fn visit_private_field_expression(&mut self, m: &PrivateFieldExpression<'a>) {
        self.kept |= self.deep > 0;
        self.parts.insert(format!("#{}", m.field.name));
        if !self.is_own(&m.object) {
            walk::walk_private_field_expression(self, m);
        }
    }

    fn visit_variable_declarator(&mut self, d: &VariableDeclarator<'a>) {
        // `const { a, b } = this`.
        if let (BindingPattern::ObjectPattern(o), Some(e)) = (&d.id, &d.init)
            && self.is_own(e)
            && o.rest.is_none()
            && o.properties.iter().all(|p| p.key.static_name().is_some())
        {
            self.kept |= self.deep > 0;
            self.parts.extend(o.properties.iter().filter_map(|p| p.key.static_name()).map(|n| n.to_string()));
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
        walk::walk_call_expression(self, c);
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
    for e in c.body.body.iter().filter(|e| part(e).is_some_and(|p| p.0 == target)) {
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

impl<'a> View<'a> {
    /// All files as they are, but with these parts of a class as they are written in `old`.
    pub(super) fn with_parts(&self, old: &View, at: usize, class: &str, parts: &[&str]) -> Option<View<'a>> {
        let (was, now) = (old.class(at, class)?, self.class(at, class)?);
        let (from, text) = (old.files[at].text?, self.files[at].text?);
        let spans = |c: &Class, name: &str| c.body.body.iter().filter(|e| part(e).is_some_and(|p| p.0 == name)).map(|e| e.span()).collect::<Vec<_>>();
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

    fn class(&self, at: usize, name: &str) -> Option<&'a Class<'a>> {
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
            let add = |name: String, own, how, hidden: bool, params, types, (uses, touches): (Uses, Touches), out: &mut Vec<Member<'a, 'a>>| {
                // What is written further down goes before what is above.
                if !out[..before].iter().any(|m| m.name == name && m.own == own) {
                    let open = !hidden && !name.starts_with(['_', '#']);
                    out.push(Member { name, own, how, open, hidden, from: (at, class), params, types, uses: uses.0, touches });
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
                                        add(id.name.to_string(), false, "read", hidden(p.accessibility), None, None, Default::default(), &mut out);
                                    }
                                }
                                "new"
                            }
                            MethodDefinitionKind::Method => "call",
                            MethodDefinitionKind::Get => "get",
                            MethodDefinitionKind::Set => "set",
                        };
                        add(name, own, how, hidden(m.accessibility), Some(&m.value.params), m.value.type_parameters.as_deref(), uses, &mut out);
                    }
                    ClassElement::PropertyDefinition(p) if !p.declare => match field_function(p) {
                        Some(Expression::FunctionExpression(f)) => add(name, own, "call", hidden(p.accessibility), Some(&f.params), f.type_parameters.as_deref(), uses, &mut out),
                        Some(Expression::ArrowFunctionExpression(f)) => add(name, own, "call", hidden(p.accessibility), Some(&f.params), f.type_parameters.as_deref(), uses, &mut out),
                        _ => add(name, own, "read", hidden(p.accessibility), None, None, uses, &mut out),
                    },
                    _ => {}
                }
            }
            next = self.parent(&(at, name));
        }
        out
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
        let found = all.iter().find(|m| m.name == target && std::ptr::eq(m.from.1, class));
        let own = found.is_some_and(|m| m.own);
        let maker = all.iter().find(|m| m.how == "new");
        let object = !class.r#abstract && maker.is_none_or(|m| !m.hidden);
        if class.r#abstract && !own {
            return Err("it belongs to an abstract class".into());
        }
        let kinds = Kinds { view: self, nested, open: RefCell::default(), wanted: RefCell::default(), steps: Cell::new(0), copied: Cell::new(0) };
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
            kinds.list(at, m.params.expect("it is a function"), &env, &|_, _| None)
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
        let (leads, odd) = (reach(&|n| n == target), reach(&|n| n != target && others.contains(n)));
        // Whether one of these may see what the other one does, or change what it sees. It is no
        // only if that is plain. Methods that anybody can call are asked on their own.
        let basic = self.of_language(at, name);
        let mut classes = vec![(at, name.to_string())];
        while classes.len() < 20
            && let Some(up) = self.parent(&classes[classes.len() - 1])
        {
            classes.push(up);
        }
        let mut needed = BTreeMap::new();
        self.need((at, name), at, name, &mut needed)?;
        let far: HashSet<Name> = needed.into_iter().flat_map(|(i, n)| n.far.into_keys().map(move |n| (i, n))).collect();
        let touched = |from: &[&Member]| {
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
                    if m.how != "call" {
                        out.parts.insert(n.clone());
                    }
                    // What a field holds may do anything if it is called.
                    out.kept |= m.touches.kept;
                    out.all |= m.touches.all || m.touches.called.iter().any(|c| all.iter().any(|o| o.name == *c && matches!(o.how, "read" | "get")));
                    names.extend(m.touches.names.iter().map(|n| (m.from.0, n.clone())));
                    next.extend(m.touches.parts.iter().cloned());
                    out.far |= m.touches.far;
                    others.extend(m.touches.others.iter().cloned());
                    next.extend(hidden(&m.touches.others));
                }
                // Something that a `Map` or a list has itself, or that nobody has declared.
                if !found {
                    out.parts.insert(if basic { "*".into() } else { n });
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
            out.parts.extend(others.into_iter().filter(|o| all.iter().any(|m| m.name == *o && m.how != "call")));
            out
        };
        // Making an object also gives the fields their values.
        let making: Vec<&Member> = all.iter().filter(|m| m.how == "new" || m.how == "read" && !m.own).collect();
        let made_of = touched(&making);
        let near = |a: &Member, b: &Touches| {
            let a = touched(&[a]);
            let shared = |x: &Touches, y: &Touches| !x.names.is_disjoint(&made_of.names) && !y.parts.is_empty();
            b.all || (made_of.kept || made_of.all) && !b.parts.is_empty() || a.all && !(b.parts.is_empty() && b.names.is_empty()) || !a.parts.is_disjoint(&b.parts) || !a.names.is_disjoint(&b.names) || shared(&a, b) || shared(b, &a)
        };
        let changed = found.or_else(|| all.iter().find(|m| m.name == target));
        let (made, object) = match maker {
            Some(m) if object => match listed(m) {
                Ok(made) => (made, true),
                // The class itself can be asked all the same.
                Err(why) if own && why != LARGE => (vec![], false),
                Err(why) => return Err(why),
            },
            _ => (vec![], object),
        };
        let mut members = vec![];
        for m in all.iter().filter(|m| (m.open || m.name == target) && m.how != "new") {
            let mut v = json!({ "name": m.name, "own": m.own, "how": m.how, "open": m.open, "target": m.name == target, "leads": leads.contains(m.name.as_str()), "far": touched(&[m]).far, "near": m.name != target && (leads.contains(m.name.as_str()) && changed.is_none_or(|c| !c.open || c.how == "read") || changed.is_none_or(|c| near(c, &touched(&[m])))), "odd": m.name != target && (others.contains(&m.name) || odd.contains(m.name.as_str())) });
            if m.params.is_some() {
                match listed(m) {
                    Ok(p) => v["params"] = p.into(),
                    Err(why) if why == LARGE && nested != NESTED[NESTED.len() - 1] => return Err(why),
                    Err(why) => v["why"] = why.into(),
                }
            }
            members.push(v);
        }
        let mut hows: Vec<_> = all.iter().filter(|m| m.name == target && std::ptr::eq(m.from.1, class)).map(|m| m.how).collect();
        hows.sort();
        let uses = all.iter().filter(|m| m.name == target).flat_map(|m| m.uses.iter().cloned()).collect();
        let steady = all.iter().map(|m| m.name.clone()).filter(|n| !others.contains(n)).collect();
        Ok(Session { made, types: kinds.types()?, members, target: hows, object, basic: self.of_language(at, name), inner: self.private_fields(at, name), iterates: self.iterates(at, name), own, uses, steady, maker: (changed.is_none_or(|c| near(c, &made_of)), made_of.far) })
    }
}

impl Session {
    pub fn size(&self) -> usize {
        // Of many methods, each run uses only a few.
        self.made.iter().chain([&self.types]).map(|v| parts(v, PARTS)).sum::<usize>() + self.members.iter().map(|m| parts(m, PARTS)).sum::<usize>() / 4
    }

    /// What both versions can be asked for.
    pub fn both(&self, now: &Session, at: usize, class: &str, found: &Types) -> Result<Value, Why> {
        if self.target != now.target || self.own != now.own {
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
        let mut members = vec![];
        for a in &self.members {
            let Some(b) = now.members.iter().find(|b| ["name", "own", "how"].iter().all(|k| a[*k] == b[*k])) else { continue };
            let mut m = b.clone();
            for k in ["odd", "leads", "near", "far"] {
                m[k] = (a[k] == true || b[k] == true).into();
            }
            m["open"] = (a["open"] == true && b["open"] == true).into();
            if let Some(why) = [a, b].iter().find_map(|m| m["why"].as_str()) {
                match m["target"] == true && m["open"] == true {
                    true => return Err(why.into()),
                    false => continue,
                }
            }
            if let (Some(was), Some(is)) = (a["params"].as_array(), b["params"].as_array()) {
                match agreed(was.clone(), is.clone(), found) {
                    Ok(mut all) => {
                        all.iter_mut().for_each(|p| own(&mut p["type"], &class));
                        m["params"] = all.into();
                    }
                    Err(why) if m["target"] == true && m["open"] == true => return Err(why),
                    Err(_) => continue,
                }
            }
            members.push(m);
        }
        // If nobody can use it from outside, others may come to it.
        let asked = members.iter().any(|m| m["target"] == true && m["open"] == true && m["how"] != "read");
        let inner = [&self.inner[..], &now.inner].concat();
        // Whether each version of it could stand among the others of the other version.
        let alone = self.uses.union(&now.uses).all(|n| self.steady.contains(n) && now.steady.contains(n));
        let always = matches!(self.target[..], ["new" | "read"]);
        let object = self.object && now.object;
        if !object && !members.iter().any(|m| m["own"] == true && m["open"] == true) {
            return Err("nobody outside of the class can make an object of it".into());
        }
        members.retain(|m| m["open"] == true);
        Ok(json!({ "id": class, "object": object, "own": self.own, "basic": self.basic || now.basic, "inner": inner, "iterates": self.iterates && now.iterates, "members": members, "asked": asked, "always": always, "alone": alone, "maker": { "name": "constructor", "near": self.maker.0 || now.maker.0, "far": self.maker.1 || now.maker.1 } }))
    }
}
