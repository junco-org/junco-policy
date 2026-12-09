mod common;

use common::lock;
use std::sync::Arc;

use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Ty,
    Value,
};
use junco_policy::{
    Action, AgentAction, AgentPolicy, AgentRule,
    fields::{ACTION, CLASS, PRINCIPAL, RESOURCE},
};

/// Editing anything after the same principal read `secret` is forbidden.
fn taint() -> TraceRule {
    let read_secret = TestExpr::and([
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(PRINCIPAL, Pattern::variable("p")),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(ACTION, Pattern::constant(Action::Read)),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::constant("secret")),
        ),
    ]);
    TraceRule::new(
        Rule::new(
            RuleMode::Forbid,
            Head::new([
                (PRINCIPAL, Pattern::variable("p")),
                (ACTION, Pattern::constant(Action::Edit)),
                (RESOURCE, Pattern::variable("r")),
            ]),
            RegexExpr::concat([
                RegexExpr::all(),
                RegexExpr::test(read_secret),
                RegexExpr::all(),
            ]),
        ),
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
    let external = Value::str("external");
    let policy = AgentPolicy::new()
        .rule(AgentRule::no_contact_after_read(
            Value::str("secret"),
            std::slice::from_ref(&external),
        ))
        .rule(AgentRule::no_network(external))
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
