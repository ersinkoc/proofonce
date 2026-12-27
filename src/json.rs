//! Output for programs, coding agents above all. Fields may be added; existing
//! ones only change together with `schema`.

use crate::explain::{self, Shown, position};
use crate::{Applied, Checked};
use proofonce::add::Added;
use proofonce::ast::*;
use proofonce::front::Diag;
use proofonce::interp;
use proofonce::repair::{Edit, Repairs};
use proofonce::types::shown;
use proofonce::verify::{Problem, Verdict};
use serde_json::{Map, Value, json};

pub const SCHEMA: u32 = 3;

pub fn error(src: &str, d: &Diag) -> Value {
    // An empty span stands for the file as a whole.
    let place = (d.span != Span::default()).then(|| position(src, d.span));
    json!({ "line": place.map(|p| p.0), "column": place.map(|p| p.1), "message": d.msg })
}

pub fn added(a: &Added) -> Value {
    let done = a.done.iter().map(|(name, lines)| json!({ "name": name, "lines": lines }));
    let skipped = a.skipped.iter().map(|(name, why)| json!({ "name": name, "reason": why }));
    json!({
        "functions": done.collect::<Vec<_>>(),
        "left_alone": skipped.collect::<Vec<_>>(),
        "whole_numbers_unclear": a.unclear,
        // To be named together with the file, if their numbers are whole too.
        "whole_numbers_unclear_in": a.unclear_in.iter().map(|p| shown(p)).collect::<Vec<_>>(),
        "types_changed_in": a.others.iter().map(|o| shown(&o.0)).collect::<Vec<_>>(),
    })
}

pub fn function(c: &Checked) -> Value {
    let f = &c.prog.funcs[c.index];
    let r = c.report;
    let seen_failing = r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_)));
    let status = match r.feasible {
        _ if r.ok() => "proved",
        Some(false) => "contradictory_requires",
        _ if seen_failing => "refuted",
        _ => "not_proved",
    };
    let drafts = f.ensures.iter().filter(|e| e.draft);
    let mut out = json!({
        "name": f.name,
        "line": position(c.src, f.name_span).0,
        "status": status,
        "requires_can_be_met": r.feasible,
        // If so, everything here describes the code after it.
        "fix_applied": matches!(c.applied, Applied::Yes),
        "problems": r.problems.iter().map(|p| problem(c, p)).collect::<Vec<_>>(),
        "fixes": c.fixes.map(|r| fixes(c.src, r)),
        "missing_invariants": c.invariants.map(|e| e.iter().map(|e| insertion(c.src, e)).collect::<Vec<_>>()),
        "found_about_loops": explain::found(c.prog, f).into_iter().map(|(at, text)| json!({ "line": position(c.src, at).0, "text": text })).collect::<Vec<_>>(),
        "unconfirmed_drafts": drafts.map(|e| explain::text(c.src, e.pred.span)).collect::<Vec<_>>(),
        "says_nothing_about_result": f.ensures.is_empty(),
        "also_satisfied_by": explain::trivial(c.prog, f, r),
        "unreachable_lines": r.dead.iter().map(|d| position(c.src, *d).0).collect::<Vec<_>>(),
    });
    if c.strict {
        out["too_weak"] = json!(explain::too_weak(f, r));
    }
    out
}

fn problem(c: &Checked, p: &Problem) -> Value {
    let f = &c.prog.funcs[c.index];
    let kind = match p.fail {
        Fail::Missing => "missing_value",
        Fail::Place | Fail::Upto => "no_such_item",
        Fail::DivByZero => "division_by_zero",
        Fail::Overflow => "unsafe_integer",
        Fail::Repeat => "repeated_less_than_0_times",
        Fail::Round => "inexact_rounding",
        Fail::CallRequires(..) => "requires_of_callee",
        Fail::CallThrows(..) => "throws_of_callee",
        Fail::Same => "not_the_same",
        Fail::NotThrown(_) => "returns_despite_throws",
        Fail::Ensures(n) if f.ensures[n].draft => "draft",
        Fail::Ensures(_) => "ensures",
        Fail::Assert => "assert",
        Fail::Throw => "reachable_throw",
        Fail::MissingReturn => "missing_return",
        Fail::InvariantInit => "invariant_at_start",
        Fail::InvariantStep => "invariant_after_iteration",
        Fail::DecreasesNegative => "decreases_negative",
        Fail::DecreasesStep => "decreases_not_smaller",
    };
    let args = |args: &[interp::Value]| values(explain::arguments(c.prog, c.index, args));
    let evidence = match &p.verdict {
        Verdict::Refuted(a) => json!({
            "type": "counterexample",
            "arguments": args(a),
            "returned": explain::returned(c.prog, c.index, a).map(value),
        }),
        Verdict::Suspect { args: a, state, survived } => json!({
            "type": "not_ruled_out",
            "arguments": args(a),
            "loop_state": values(explain::state(c.prog, f, state)),
            "runs_fine_with_these_arguments": survived,
        }),
        Verdict::Unknown | Verdict::Proved => json!({ "type": "undecided" }),
    };
    let (line, column) = position(c.src, p.span);
    json!({
        "kind": kind,
        "line": line,
        "column": column,
        "message": explain::problem(c.src, c.prog, c.index, p),
        "evidence": evidence,
    })
}

fn fixes(src: &str, r: &Repairs) -> Value {
    let best = r.body.first().map(|f| f.kept);
    let body = r.body.iter().take_while(|f| Some(f.kept) == best).take(3).map(|f| {
        let (remove, add) = explain::diff(src, &f.edit);
        json!({
            "line": position(src, f.edit.span).0,
            "remove": remove,
            "add": add,
            "same_result_on": f.kept.0,
            "of_inputs_that_worked": f.kept.1,
        })
    });
    json!({
        "body": body.collect::<Vec<_>>(),
        "contract_does_not_say_which": r.ambiguous,
        "narrower_requires": r.requires.as_ref().map(|(_, cond, callers)| json!({
            "condition": cond,
            "breaks_callers": callers,
        })),
    })
}

fn insertion(src: &str, e: &Edit) -> Value {
    let (line, column) = position(src, e.span);
    json!({ "line": line, "column": column, "insert": e.text.trim() })
}

pub fn values(vars: Vec<(String, Shown)>) -> Value {
    // A call without it is the same, and JSON has no `undefined`.
    let vars = vars.into_iter().filter(|v| !matches!(v.1, Shown::Missing(Absent::Undefined)));
    Value::Object(vars.map(|(name, x)| (name, value(x))).collect::<Map<_, _>>())
}

pub fn value(x: Shown) -> Value {
    match x {
        Shown::Missing(_) => Value::Null,
        Shown::Bool(x) => json!(x),
        Shown::Text(x) => json!(x),
        // A string would look like the value itself.
        Shown::Source(x) => json!({ "only_described": x }),
        Shown::Object(fields) if crate::explain::all_items(&fields) => fields.into_iter().map(|f| value(f.1)).collect(),
        Shown::Object(fields) => values(fields),
        Shown::List(items) => items.into_iter().map(value).collect(),
        // JSON has nothing for these.
        x @ Shown::Keyed(..) => {
            fn known(x: &Shown) -> bool {
                match x {
                    Shown::Source(_) => false,
                    Shown::Object(all) => all.iter().all(|f| known(&f.1)),
                    Shown::List(all) | Shown::Keyed(_, all) => all.iter().all(known),
                    _ => true,
                }
            }
            let name = if known(&x) { "code" } else { "only_described" };
            json!({ name: crate::explain::written(&x) })
        }
        // A string would look like a text.
        Shown::Int(x) => match i64::try_from(x) {
            Ok(x) => json!(x),
            Err(_) => json!({ "too_large_for_json": x.to_string() }),
        },
    }
}
