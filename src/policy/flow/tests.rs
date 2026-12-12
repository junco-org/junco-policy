use std::{slice::from_ref, sync::Arc};

use history_store::{History, Store};
use history_syntax::Ty;
use junco_core::HistoryError;

use super::*;
use crate::fields::{ACTION, TIMESTAMP};
use crate::{JuncoParser, RuleSet};

fn event(principal: &str, handle: &str, action: FlowAction, label: &str) -> Record {
    Record::new([
        (PRINCIPAL, principal.into()),
        (HANDLE, handle.into()),
        (ACTION, action.into()),
        (LABEL, label.into()),
        (TIMESTAMP, Value::int(0)),
    ])
}

fn store(handle: Ty) -> Arc<Store> {
    Arc::new(
        Store::new(&[
            (PRINCIPAL, Ty::Str),
            (HANDLE, handle),
            (ACTION, Ty::Str),
            (LABEL, Ty::Str),
        ])
        .unwrap(),
    )
}

fn history(events: &[Record]) -> History {
    History::from_events(store(Ty::Str), events.iter().cloned()).unwrap()
}

/// Every rule of `source` denies a contact tainted by `untrusted` data.
fn flow(source: &str) -> FlowPolicy {
    let rules = JuncoParser::from_str::<FlowEvent>(source).unwrap();
    let denials = vec![tainted_contact_denial("untrusted"); rules.len()];
    FlowPolicy::new().rule(RuleSet::with_diagnostics(rules, denials))
}

fn policy() -> FlowPolicy {
    flow(include_str!("../../../policies/flow.junco"))
}

fn policy_any() -> FlowPolicy {
    flow(include_str!("../../../policies/flow_any.junco"))
}

fn paper_history() -> History {
    history(&[
        event("A", "$1", FlowAction::Read, "untrusted"),
        event("A", "$2", FlowAction::Receive, "untrusted"),
        event("B", "$2", FlowAction::Receive, "untrusted"),
    ])
}

#[test]
fn paper_trace_denies_tainted_contact() {
    let mut history = paper_history();
    let candidate = event("B", "$2", FlowAction::Contact, "sink");
    let denials = policy()
        .check(&mut history, from_ref(&candidate), |_, _| {})
        .unwrap_err();
    assert_eq!(
        denials,
        [FlowDenial {
            event: candidate,
            failed_precondition: "B passed $2 to a sink sink after receiving untrusted data".into(),
            allowed_fixes: vec![
                "declassify untrusted for B's copy of $2, or pass a value not derived from untrusted data".into(),
            ],
        }]
    );
    assert_eq!(history.as_slice().len(), 3);
}

#[test]
fn untainted_handle_is_granted() {
    let mut history = paper_history();
    let candidate = event("B", "$3", FlowAction::Contact, "sink");
    policy()
        .check(&mut history, from_ref(&candidate), |_, _| {})
        .unwrap();
    assert_eq!(history.as_slice().last(), Some(&candidate));
}

#[test]
fn matching_declassification_grants_contact() {
    let mut history = paper_history();
    history
        .push(event("B", "$2", FlowAction::Declassify, "untrusted"))
        .unwrap();
    let candidate = event("B", "$2", FlowAction::Contact, "sink");
    assert_eq!(policy().decide(&history, &candidate), None);
}

#[test]
fn trusted_reads_and_receives_do_not_taint() {
    let history = history(&[
        event("B", "$2", FlowAction::Read, "trusted"),
        event("B", "$2", FlowAction::Receive, "trusted"),
    ]);
    let candidate = event("B", "$2", FlowAction::Contact, "sink");
    assert_eq!(policy().decide(&history, &candidate), None);
}

#[test]
fn one_principals_read_does_not_taint_another_copy_of_the_same_handle() {
    let history = history(&[event("A", "$2", FlowAction::Read, "untrusted")]);
    let policy = policy();
    let other_copy = event("B", "$2", FlowAction::Contact, "sink");
    assert_eq!(policy.decide(&history, &other_copy), None);
    let tainted_copy = event("A", "$2", FlowAction::Contact, "sink");
    let denial = policy.decide(&history, &tainted_copy).unwrap();
    assert_eq!(
        denial.failed_precondition,
        "A passed $2 to a sink sink after receiving untrusted data"
    );
}

#[test]
fn declassifying_one_principals_copy_does_not_clear_another_copy() {
    let history = history(&[
        event("A", "$2", FlowAction::Receive, "untrusted"),
        event("B", "$2", FlowAction::Receive, "untrusted"),
        event("A", "$2", FlowAction::Declassify, "untrusted"),
    ]);
    let policy = policy();
    let declassified_copy = event("A", "$2", FlowAction::Contact, "sink");
    assert_eq!(policy.decide(&history, &declassified_copy), None);
    let other_copy = event("B", "$2", FlowAction::Contact, "sink");
    let denial = policy.decide(&history, &other_copy).unwrap();
    assert_eq!(
        denial.failed_precondition,
        "B passed $2 to a sink sink after receiving untrusted data"
    );
}

#[test]
fn declassification_must_match_both_handle_and_label() {
    let history = history(&[
        event("B", "$2", FlowAction::Read, "untrusted"),
        event("B", "$3", FlowAction::Declassify, "untrusted"),
        event("B", "$2", FlowAction::Declassify, "private"),
    ]);
    let candidate = event("B", "$2", FlowAction::Contact, "sink");
    let denial = policy().decide(&history, &candidate).unwrap();
    assert_eq!(
        denial.failed_precondition,
        "B passed $2 to a sink sink after receiving untrusted data"
    );
}

#[test]
fn receiving_tainted_data_again_restores_taint_for_each_sink() {
    let history = history(&[
        event("B", "$2", FlowAction::Read, "untrusted"),
        event("B", "$2", FlowAction::Declassify, "untrusted"),
        event("B", "$2", FlowAction::Receive, "untrusted"),
    ]);
    let policy = flow(&format!(
        "{}forbid (p, v, contact, \"peer\") => tainted(p, v)\n",
        include_str!("../../../policies/flow.junco")
    ));
    for sink in ["sink", "peer"] {
        let candidate = event("B", "$2", FlowAction::Contact, sink);
        let denial = policy.decide(&history, &candidate).unwrap();
        assert_eq!(
            denial.failed_precondition,
            format!("B passed $2 to a {sink} sink after receiving untrusted data")
        );
    }
    let candidate = event("B", "$2", FlowAction::Contact, "local");
    assert_eq!(policy.decide(&history, &candidate), None);
}

#[test]
fn trace_rules_keep_the_callers_custom_diagnostic() {
    let rules =
        JuncoParser::from_str::<FlowEvent>("forbid (_p, _v, contact, \"sink\") => any").unwrap();
    let rule = RuleSet::with_diagnostics(
        rules,
        [|event: &Record| {
            (
                format!(
                    "{} cannot contact this sink",
                    display_value(event.get(PRINCIPAL))
                ),
                vec![],
            )
        }],
    );
    let policy = FlowPolicy::new().rule(rule);
    let history = history(&[]);
    let candidate = event("B", "$2", FlowAction::Contact, "sink");
    let denial = policy.decide(&history, &candidate).unwrap();
    assert_eq!(denial.event, candidate);
    assert_eq!(denial.failed_precondition, "B cannot contact this sink");
    assert_eq!(
        policy.decide(&history, &event("B", "$2", FlowAction::Read, "sink")),
        None
    );
}

#[test]
fn custom_flow_rules_report_the_violated_mode_and_candidate() {
    let history = History::new(Arc::new(Store::new(&[(ACTION, Ty::Str)]).unwrap())).unwrap();
    let candidate = Record::new([(ACTION, FlowAction::Contact.into())]);
    #[derive(Junco)]
    struct Contact {
        action: FlowAction,
    }
    for (source, mode) in [
        ("forbid (contact) => any", "forbid"),
        ("require (contact) => none", "require"),
    ] {
        let policy = FlowPolicy::new().rule(JuncoParser::from_str::<Contact>(source).unwrap());
        let denial = policy.decide(&history, &candidate).unwrap();
        assert_eq!(
            denial.failed_precondition,
            format!("{candidate} violates a {mode} rule")
        );
        assert!(denial.allowed_fixes.is_empty());
    }
}

#[test]
fn principal_scoped_taint_covers_every_handle_until_declassified() {
    let read = history(&[event("A", "$1", FlowAction::Read, "untrusted")]);
    let other_handle = event("A", "$2", FlowAction::Contact, "sink");
    let denial = policy_any().decide(&read, &other_handle).unwrap();
    assert_eq!(
        denial.failed_precondition,
        "A passed $2 to a sink sink after receiving untrusted data"
    );
    assert_eq!(policy().decide(&read, &other_handle), None);

    let declassified = history(&[
        event("A", "$1", FlowAction::Read, "untrusted"),
        event("A", "$2", FlowAction::Declassify, "untrusted"),
    ]);
    assert_eq!(policy_any().decide(&declassified, &other_handle), None);

    let other_principal = event("B", "$2", FlowAction::Contact, "sink");
    assert_eq!(policy_any().decide(&read, &other_principal), None);
    assert_eq!(policy_any().decide(&declassified, &other_principal), None);

    let retainted = history(&[
        event("A", "$1", FlowAction::Read, "untrusted"),
        event("A", "$2", FlowAction::Declassify, "untrusted"),
        event("A", "$3", FlowAction::Receive, "untrusted"),
    ]);
    assert!(policy_any().decide(&retainted, &other_handle).is_some());
}

#[test]
fn sparse_records_are_rejected() {
    let policy = policy();
    let observation = |action: FlowAction, label: &str| {
        Record::new([
            (PRINCIPAL, "B".into()),
            (HANDLE, Value::int(2)),
            (ACTION, action.into()),
            (LABEL, label.into()),
            (TIMESTAMP, Value::int(0)),
        ])
    };
    let mut history =
        History::from_events(store(Ty::Int), [observation(FlowAction::Read, "untrusted")]).unwrap();
    let declassify = Record::new([
        (ACTION, FlowAction::Declassify.into()),
        (LABEL, "untrusted".into()),
    ]);
    assert_eq!(
        history.push(declassify).unwrap_err(),
        HistoryError::MissingField {
            field: PRINCIPAL.into()
        }
    );
    let denied = policy
        .decide(&history, &observation(FlowAction::Contact, "sink"))
        .unwrap();
    assert_eq!(
        denied.failed_precondition,
        "B passed $2 to a sink sink after receiving untrusted data"
    );
    let no_handle = Record::new([
        (PRINCIPAL, "B".into()),
        (ACTION, FlowAction::Contact.into()),
        (LABEL, "sink".into()),
    ]);
    assert_eq!(
        policy
            .decide(&history, &no_handle)
            .unwrap()
            .failed_precondition,
        "policy failed: field handle is missing from the record"
    );
}

#[test]
fn flow_actions_round_trip_through_record_names() {
    for action in [
        FlowAction::Read,
        FlowAction::Receive,
        FlowAction::Contact,
        FlowAction::Declassify,
    ] {
        assert_eq!(action.as_str().parse(), Ok(action));
        assert_eq!(Value::from(action), Value::str(action.as_str()));
    }
    assert!("send".parse::<FlowAction>().is_err());
}

#[test]
fn taint_lapses_after_three_hours() {
    use crate::policy::rules::CLOCK;
    let mut history = history(&[
        event("B", "$2", FlowAction::Read, "untrusted"),
        event("B", "$2", FlowAction::Receive, "untrusted"),
    ]);
    let candidate = event("B", "$2", FlowAction::Contact, "sink");
    CLOCK.set(10_800);
    assert!(policy().decide(&history, &candidate).is_some());
    CLOCK.set(10_801);
    policy()
        .check(&mut history, from_ref(&candidate), |_, _| {})
        .unwrap();
    assert_eq!(history.len(), 1);
    assert_eq!(
        history.as_slice()[0].get(TIMESTAMP),
        Some(&Value::int(10_801))
    );
}

#[test]
fn a_supplied_timestamp_is_replaced() {
    use crate::policy::rules::CLOCK;
    CLOCK.set(50);
    let mut history = history(&[]);
    let forged = Record::new([
        (PRINCIPAL, "B".into()),
        (HANDLE, "$2".into()),
        (ACTION, FlowAction::Read.into()),
        (LABEL, "trusted".into()),
        (TIMESTAMP, Value::int(999_999)),
    ]);
    policy()
        .check(&mut history, from_ref(&forged), |_, _| {})
        .unwrap();
    assert_eq!(history.as_slice()[0].get(TIMESTAMP), Some(&Value::int(50)));
}

#[test]
fn time_never_runs_backwards() {
    use crate::policy::rules::CLOCK;
    let mut history = history(&[event("B", "$2", FlowAction::Read, "trusted")]);
    history
        .push(Record::new([
            (PRINCIPAL, "B".into()),
            (HANDLE, "$2".into()),
            (ACTION, FlowAction::Read.into()),
            (LABEL, "trusted".into()),
            (TIMESTAMP, Value::int(500)),
        ]))
        .unwrap();
    CLOCK.set(100);
    let read = event("B", "$2", FlowAction::Read, "trusted");
    policy()
        .check(&mut history, from_ref(&read), |_, _| {})
        .unwrap();
    assert_eq!(
        history.as_slice().last().and_then(|e| e.get(TIMESTAMP)),
        Some(&Value::int(500))
    );
}
