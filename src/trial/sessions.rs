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
        let mut next = Some((at, name.to_string()));
        for _ in 0..20 {
            let Some((at, name)) = next.take() else { break };
            let Some(class) = self.class(at, &name) else { break };
            let before = out.len();
            let add = |name: String, own, how, hidden: bool, params, types, uses: Uses, out: &mut Vec<Member<'a, 'a>>| {
                // What is written further down goes before what is above.
                if !out[..before].iter().any(|m| m.name == name && m.own == own) {
                    let open = !hidden && !name.starts_with(['_', '#']);
                    out.push(Member { name, own, how, open, hidden, from: (at, class), params, types, uses: uses.0 });
                }
            };
            let hidden = |a: Option<TSAccessibility>| matches!(a, Some(TSAccessibility::Private | TSAccessibility::Protected));
            for e in &class.body.body {
                let Some((name, own)) = part(e) else { continue };
                let mut uses = Uses::default();
                uses.visit_class_element(e);
                match e {
                    ClassElement::MethodDefinition(m) if m.value.body.is_some() => {
                        let how = match m.kind {
                            MethodDefinitionKind::Constructor => {
                                // `constructor(public name: string)` makes a field.
                                for p in m.value.params.items.iter().filter(|p| p.accessibility.is_some() || p.readonly) {
                                    if let Some(id) = p.pattern.get_binding_identifier() {
                                        add(id.name.to_string(), false, "read", hidden(p.accessibility), None, None, Uses::default(), &mut out);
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
            let mut v = json!({ "name": m.name, "own": m.own, "how": m.how, "open": m.open, "target": m.name == target, "leads": leads.contains(m.name.as_str()), "odd": m.name != target && (others.contains(&m.name) || odd.contains(m.name.as_str())) });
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
        Ok(Session { made, types: kinds.types()?, members, target: hows, object, basic: self.of_language(at, name), inner: self.private_fields(at, name), iterates: self.iterates(at, name), own, uses, steady })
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
            for k in ["odd", "leads"] {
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
        Ok(json!({ "id": class, "object": object, "own": self.own, "basic": self.basic || now.basic, "inner": inner, "iterates": self.iterates && now.iterates, "members": members, "asked": asked, "always": always, "alone": alone }))
    }
}
