//! Writes JSX as calls of `__jsx`, which Node can read. Components are not run: only
//! which one it is, and what it is given, takes part in the comparison.

use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_span::{GetSpan, Span};
use serde_json::Value;
use std::collections::{HashMap, HashSet};

/// What a tag stands for.
pub enum Tag {
    /// A component of the project or of a package, by its name. `true` if the name after
    /// the first dot is in that.
    Named(String, bool),
    /// Something that is only known when it runs, such as `const Icon = item.icon`.
    Value,
    Fragment,
}

/// The source of a piece, with all JSX in it rewritten, and with other names for some of
/// the things that are declared outside of it.
pub fn rewritten(text: &str, span: Span, visit: &dyn Fn(&mut Rewrite), names: Names, tag: &Tagged) -> Result<String, String> {
    let mut r = Rewrite { text, tag, names, edits: vec![], why: None };
    visit(&mut r);
    match r.why {
        Some(why) => Err(why),
        None => Ok(r.source(span)),
    }
}

/// Says what a tag is, by its first name and those after the dots.
type Tagged<'t> = dyn Fn(&str, &[&str]) -> Result<Tag, String> + 't;

/// Other names for some, and where those stand that mean something outside.
type Names<'t> = (&'t HashMap<String, String>, &'t HashSet<u32>);

pub struct Rewrite<'t> {
    text: &'t str,
    tag: &'t Tagged<'t>,
    names: Names<'t>,
    edits: Vec<(Span, String)>,
    why: Option<String>,
}

fn quoted(s: &str) -> String {
    // Line ends of these kinds would be fine in a string, but not for every reader.
    Value::from(s).to_string().replace('\u{2028}', "\\u2028").replace('\u{2029}', "\\u2029")
}

impl Rewrite<'_> {
    fn source(&self, span: Span) -> String {
        let (mut out, mut at) = (String::new(), span.start);
        let mut edits: Vec<_> = self.edits.iter().collect();
        edits.sort_by_key(|e| e.0.start);
        for (s, new) in edits {
            out += &self.text[at as usize..s.start as usize];
            out += new;
            at = s.end;
        }
        out + &self.text[at as usize..span.end as usize]
    }

    fn renamed(&self, name: &str, at: Span) -> Option<String> {
        self.names.0.get(name).filter(|_| self.names.1.contains(&at.start)).cloned()
    }

    fn refuse(&mut self, why: String) {
        self.why.get_or_insert(why);
    }

    /// An expression inside of JSX, which may hold more of it.
    fn inner(&mut self, e: &Expression) -> String {
        let mut r = Rewrite { text: self.text, tag: self.tag, names: self.names, edits: vec![], why: None };
        r.visit_expression(e);
        if let Some(why) = r.why.take() {
            self.refuse(why);
        }
        format!("({})", r.source(e.span()))
    }

    fn container(&mut self, c: &JSXExpressionContainer) -> Option<String> {
        c.expression.as_expression().map(|e| self.inner(e))
    }

    fn plain(&mut self, s: &str) -> String {
        match decoded(s) {
            Ok(s) => quoted(&s),
            Err(name) => {
                self.refuse(format!("it uses the character `&{name};`"));
                String::new()
            }
        }
    }

    fn named(&mut self, root: &str, rest: &[&str]) -> String {
        match (self.tag)(root, rest) {
            Ok(Tag::Named(name, spent)) => format!("[{}]", quoted(&[&[name.as_str()], &rest[spent as usize..]].concat().join("."))),
            Ok(Tag::Value) => [&[root], rest].concat().join("."),
            Ok(Tag::Fragment) => "null".into(),
            Err(why) => {
                self.refuse(why);
                String::new()
            }
        }
    }

    fn element(&mut self, e: &JSXElement) -> String {
        let name = &e.opening_element.name;
        let tag = match name {
            JSXElementName::Identifier(id) => quoted(&id.name),
            JSXElementName::NamespacedName(n) => quoted(&format!("{}:{}", n.namespace.name, n.name.name)),
            JSXElementName::IdentifierReference(id) => self.named(&id.name, &[]),
            JSXElementName::MemberExpression(m) => match root(m) {
                Some(id) => {
                    let mut rest = vec![];
                    parts(m, &mut rest);
                    self.named(&id.name, &rest)
                }
                None => {
                    self.refuse("it uses `this`".into());
                    String::new()
                }
            },
            JSXElementName::ThisExpression(_) => {
                self.refuse("it uses `this`".into());
                String::new()
            }
        };
        let mut props = vec![];
        for a in &e.opening_element.attributes {
            match a {
                JSXAttributeItem::SpreadAttribute(s) => props.push(format!("...{}", self.inner(&s.argument))),
                JSXAttributeItem::Attribute(a) => {
                    let name = match &a.name {
                        JSXAttributeName::Identifier(id) => id.name.to_string(),
                        JSXAttributeName::NamespacedName(n) => format!("{}:{}", n.namespace.name, n.name.name),
                    };
                    let value = match &a.value {
                        None => "true".into(),
                        Some(JSXAttributeValue::StringLiteral(s)) => self.plain(&one_line(&s.value)),
                        Some(JSXAttributeValue::ExpressionContainer(c)) => self.container(c).unwrap_or("undefined".into()),
                        Some(JSXAttributeValue::Element(e)) => self.element(e),
                        Some(JSXAttributeValue::Fragment(f)) => self.fragment(&f.children),
                    };
                    props.push(format!("[{}]: {value}", quoted(&name)));
                }
            }
        }
        let children = self.children(&e.children);
        format!(" __jsx({tag}, {{ {} }}, {children})", props.join(", "))
    }

    fn fragment(&mut self, children: &[JSXChild]) -> String {
        format!(" __jsx(null, {{}}, {})", self.children(children))
    }

    fn children(&mut self, all: &[JSXChild]) -> String {
        let mut out = vec![];
        for c in all {
            match c {
                JSXChild::Text(t) => {
                    if let Some(t) = trimmed(&t.value) {
                        out.push(self.plain(&t));
                    }
                }
                JSXChild::Element(e) => out.push(self.element(e)),
                JSXChild::Fragment(f) => out.push(self.fragment(&f.children)),
                JSXChild::ExpressionContainer(c) => out.extend(self.container(c)),
                JSXChild::Spread(s) => out.push(format!("...{}", self.inner(&s.expression))),
            }
        }
        format!("[{}]", out.join(", "))
    }
}

/// The first name of `Menu.Item.Label`.
pub fn root<'b, 'a>(m: &'b JSXMemberExpression<'a>) -> Option<&'b IdentifierReference<'a>> {
    match &m.object {
        JSXMemberExpressionObject::IdentifierReference(id) => Some(id),
        JSXMemberExpressionObject::MemberExpression(m) => root(m),
        JSXMemberExpressionObject::ThisExpression(_) => None,
    }
}

/// The names after the first one.
fn parts<'b>(m: &'b JSXMemberExpression, out: &mut Vec<&'b str>) {
    if let JSXMemberExpressionObject::MemberExpression(m) = &m.object {
        parts(m, out);
    }
    out.push(m.property.name.as_str());
}

impl<'a> Visit<'a> for Rewrite<'_> {
    fn visit_jsx_element(&mut self, e: &JSXElement<'a>) {
        let new = self.element(e);
        self.edits.push((e.span, new));
    }

    fn visit_jsx_fragment(&mut self, f: &JSXFragment<'a>) {
        let new = self.fragment(&f.children);
        self.edits.push((f.span, new));
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if let Some(new) = self.renamed(&id.name, id.span) {
            self.edits.push((id.span, new));
        }
    }

    fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
        if let Some(new) = self.renamed(&id.name, id.span) {
            self.edits.push((id.span, new));
        }
    }

    fn visit_binding_property(&mut self, p: &BindingProperty<'a>) {
        if let (true, Some(id)) = (p.shorthand, p.value.get_binding_identifier())
            && self.renamed(&id.name, id.span).is_some()
        {
            self.edits.push((Span::empty(p.span.start), format!("{}: ", id.name)));
        }
        if p.computed {
            self.visit_property_key(&p.key);
        }
        self.visit_binding_pattern(&p.value);
    }

    // `{ a }` is `{ a: b }` then.
    fn visit_object_property(&mut self, p: &ObjectProperty<'a>) {
        match &p.value {
            Expression::Identifier(id) if p.shorthand => {
                if let Some(new) = self.renamed(&id.name, id.span) {
                    self.edits.push((p.span, format!("{}: {new}", id.name)));
                }
            }
            _ => walk::walk_object_property(self, p),
        }
    }

    fn visit_assignment_target_property_identifier(&mut self, p: &AssignmentTargetPropertyIdentifier<'a>) {
        if self.renamed(&p.binding.name, p.binding.span).is_some() {
            self.refuse("it uses files that import each other".into());
        }
        walk::walk_assignment_target_property_identifier(self, p);
    }

    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
    fn visit_ts_type_parameter_instantiation(&mut self, _: &TSTypeParameterInstantiation<'a>) {}
    fn visit_ts_type_parameter_declaration(&mut self, _: &TSTypeParameterDeclaration<'a>) {}
    fn visit_ts_class_implements(&mut self, _: &TSClassImplements<'a>) {}
}

/// Text between tags: lines are trimmed and joined with one space, empty ones are dropped.
fn trimmed(text: &str) -> Option<String> {
    let text = text.replace("\r\n", "\n").replace('\r', "\n");
    let lines: Vec<&str> = text.split('\n').collect();
    let blank = |c: char| c == ' ' || c == '\t';
    let kept: Vec<&str> = lines
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let l = if i > 0 { l.trim_start_matches(blank) } else { l };
            if i + 1 < lines.len() { l.trim_end_matches(blank) } else { l }
        })
        .filter(|l| !l.is_empty())
        .collect();
    (!kept.is_empty()).then(|| kept.join(" "))
}

/// A line end in the text of an attribute counts as a space, with all space after it.
fn one_line(text: &str) -> String {
    let mut lines = text.split('\n').map(|l| l.strip_suffix('\r').unwrap_or(l));
    let first = lines.next().unwrap_or_default().to_string();
    lines.fold(first, |out, l| out + " " + l.trim_start())
}

/// With `&amp;` and the like as the characters they stand for. An unknown name is the error.
fn decoded(text: &str) -> Result<String, String> {
    let (mut out, mut rest) = (String::new(), text);
    while let Some(at) = rest.find('&') {
        out += &rest[..at];
        rest = &rest[at + 1..];
        let name = rest.find(';').map(|end| &rest[..end]).filter(|n| !n.is_empty() && n.len() < 12 && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '#'));
        // Without a `;` it is only an `&`.
        let Some(name) = name else {
            out.push('&');
            continue;
        };
        let number = match name.strip_prefix('#') {
            Some(n) => match n.strip_prefix(['x', 'X']) {
                Some(n) => u32::from_str_radix(n, 16).ok(),
                None => n.parse().ok(),
            },
            None => NAMES.iter().find(|n| n.0 == name).map(|n| n.1 as u32).or_else(|| Some(LATIN.split(' ').position(|n| n == name)? as u32 + 160)),
        };
        out.push(number.and_then(char::from_u32).ok_or(name)?);
        rest = &rest[name.len() + 1..];
    }
    Ok(out + rest)
}

/// From 160 on, in this order.
const LATIN: &str = "nbsp iexcl cent pound curren yen brvbar sect uml copy ordf laquo not shy reg macr deg plusmn sup2 sup3 acute micro para middot cedil sup1 ordm raquo frac14 frac12 frac34 iquest \
Agrave Aacute Acirc Atilde Auml Aring AElig Ccedil Egrave Eacute Ecirc Euml Igrave Iacute Icirc Iuml ETH Ntilde Ograve Oacute Ocirc Otilde Ouml times Oslash Ugrave Uacute Ucirc Uuml Yacute THORN szlig \
agrave aacute acirc atilde auml aring aelig ccedil egrave eacute ecirc euml igrave iacute icirc iuml eth ntilde ograve oacute ocirc otilde ouml divide oslash ugrave uacute ucirc uuml yacute thorn yuml";

const NAMES: [(&str, char); 32] = [
    ("amp", '&'), ("lt", '<'), ("gt", '>'), ("quot", '"'), ("apos", '\''), ("trade", '™'), ("mdash", '—'), ("ndash", '–'),
    ("hellip", '…'), ("bull", '•'), ("ensp", '\u{2002}'), ("emsp", '\u{2003}'), ("thinsp", '\u{2009}'), ("zwnj", '\u{200c}'), ("zwj", '\u{200d}'), ("minus", '−'), ("ne", '≠'), ("le", '≤'), ("ge", '≥'), ("infin", '∞'), ("lsaquo", '‹'), ("rsaquo", '›'), ("lsquo", '‘'), ("rsquo", '’'),
    ("ldquo", '“'), ("rdquo", '”'), ("larr", '←'), ("rarr", '→'), ("uarr", '↑'), ("darr", '↓'), ("euro", '€'), ("check", '✓'),
];

#[cfg(test)]
mod tests {
    use super::{decoded, trimmed};

    #[test]
    fn text_between_tags() {
        assert_eq!(trimmed("\n   \n  ").as_deref(), None);
        assert_eq!(trimmed(" ").as_deref(), Some(" "));
        assert_eq!(trimmed("a \n    b  c\n ").as_deref(), Some("a b  c"));
        assert_eq!(trimmed(" a\r\n b ").as_deref(), Some(" a b "));
    }

    #[test]
    fn characters_with_names() {
        assert_eq!(decoded("a &amp; b &#39;c&#x27; &lt").as_deref(), Ok("a & b 'c' &lt"));
        assert_eq!(decoded("Q&A; no"), Err("A".into()));
        assert_eq!(decoded("&amp;lt;").as_deref(), Ok("&lt;"));
        assert_eq!(decoded("&eacute;&nbsp;&times;&yuml;&zwnj;").as_deref(), Ok("é\u{a0}×ÿ\u{200c}"));
    }
}
