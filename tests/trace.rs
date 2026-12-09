mod common;

use common::lock;
use std::sync::Arc;

use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store};
use history_syntax::{Record, Ty, Value};
use junco_policy::{
    Action, AgentAction, AgentEvent, AgentPolicy, JuncoParser, LockEvent, RuleSet,
    fields::{ACTION, CLASS, PRINCIPAL, RESOURCE},
};

type Diagnostic = Box<dyn Fn(&Record) -> (String, Vec<String>) + Send + Sync>;

fn principal(event: &Record) -> &str {
    let Some(Value::Str(principal)) = event.get(PRINCIPAL) else {
        panic!("expected a principal name");
    };
    principal
}

/// Editing anything after the same principal read `secret` is forbidden.
fn taint() -> TraceRule {
    TraceRule::new(
        JuncoParser::from_str::<LockEvent>(
            "forbid (p, edit, _r) => any . [principal == p && action == read && resource == \"secret\"] . any",
        )
        .unwrap()
        .remove(0),
        |event: &Record| {
            let Some(Value::Str(principal)) = event.get(PRINCIPAL) else {
                panic!("expected a principal name");
            };
            (format!("{principal} read a secret"), Vec::new())
        },
    )
}

#[test]
fn decides_against_external_history_without_appending() {
    let store = Arc::new(
        Store::new(&[(PRINCIPAL, Ty::Str), (ACTION, Ty::Str), (RESOURCE, Ty::Str)]).unwrap(),
    );
    let mut policy = TracePolicy::new(Arc::clone(&store), [taint()]).unwrap();
    let edit = lock("a", Action::Edit, "out");
    let empty = History::new(Arc::clone(&store)).unwrap();
    assert_eq!(policy.decide(&empty, &edit).unwrap(), PolicyDecision::Grant);
    let other =
        History::from_events(Arc::clone(&store), [lock("b", Action::Read, "secret")]).unwrap();
    assert_eq!(policy.decide(&other, &edit).unwrap(), PolicyDecision::Grant);
    let mut history = History::from_events(store, [lock("a", Action::Read, "secret")]).unwrap();
    history.push(lock("a", Action::Read, "other")).unwrap();
    assert_eq!(
        policy.decide(&history, &edit).unwrap(),
        PolicyDecision::Deny {
            failed_precondition: "a read a secret".into(),
            allowed_fixes: Vec::new(),
        }
    );
    assert_eq!(history.len(), 2);
}

#[test]
fn audit_appends_in_order_and_reports_the_first_firing_rule() {
    let rules = JuncoParser::from_str::<AgentEvent>(
        r#"
forbid (p, contact, "external") =>
    any . [principal == p && (action == read || action == receive) && class == "secret"]
        . !(any . [principal == p && action == declassify && class == "secret"] . any)
forbid (_, contact, "external") => any
"#,
    )
    .unwrap();
    let diagnostics: [Diagnostic; 2] = [
        Box::new(|event| {
            (
                format!(
                    "{} contacted an external peer after reading secret data",
                    principal(event)
                ),
                vec![
                    "contact external peers only from a principal that has not read secret".into(),
                ],
            )
        }),
        Box::new(|event| {
            (
                format!("{} contacted a forbidden external peer", principal(event)),
                Vec::new(),
            )
        }),
    ];
    let policy = AgentPolicy::new()
        .rule(RuleSet::with_diagnostics(rules, diagnostics))
        .audit();
    let agent = |action: AgentAction, class: &str| {
        Record::new([
            (PRINCIPAL, Value::str("alice")),
            (ACTION, action.into()),
            (CLASS, Value::str(class)),
        ])
    };
    let events = [
        agent(AgentAction::Contact, "external"),
        agent(AgentAction::Read, "secret"),
        agent(AgentAction::Contact, "external"),
    ];
    let expected = [
        PolicyDecision::Deny {
            failed_precondition: "alice contacted a forbidden external peer".into(),
            allowed_fixes: vec![],
        },
        PolicyDecision::Grant,
        PolicyDecision::Deny {
            failed_precondition: "alice contacted an external peer after reading secret data"
                .into(),
            allowed_fixes: vec![
                "contact external peers only from a principal that has not read secret".into(),
            ],
        },
    ];
    let store = Store::new(&[(PRINCIPAL, Ty::Str), (ACTION, Ty::Str), (CLASS, Ty::Str)]).unwrap();
    let mut history = History::new(Arc::new(store)).unwrap();
    let mut observed = 0;
    policy
        .check(&mut history, &events, |event, decision| {
            assert_eq!(event, &events[observed]);
            assert_eq!(decision, &expected[observed]);
            observed += 1;
        })
        .unwrap();
    assert_eq!(observed, events.len());
    assert_eq!(history.as_slice(), events);
}
