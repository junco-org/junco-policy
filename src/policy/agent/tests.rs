use super::*;
use crate::fields::{ACTION, CLASS, PRINCIPAL, TIMESTAMP};
use crate::{JuncoParser, RuleSet};
use history_semantics::policy::field_is;
use history_semantics::{PolicyDecision, TraceRule};
use history_store::{History, Store};
use history_syntax::{Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, Ty, Value};
use junco_core::HistoryError;
use std::sync::Arc;

use std::slice::from_ref;

fn history(events: &[Record]) -> History {
    let store =
        Arc::new(Store::new(&[(PRINCIPAL, Ty::Str), (ACTION, Ty::Str), (CLASS, Ty::Str)]).unwrap());
    History::from_events(store, events.iter().cloned()).unwrap()
}

fn event(principal: &str, action: AgentAction, class: &str) -> Record {
    Record::new([
        (PRINCIPAL, principal.into()),
        (ACTION, action.into()),
        (CLASS, class.into()),
        (TIMESTAMP, Value::int(0)),
    ])
}
fn read(principal: &str, class: &str) -> Record {
    event(principal, AgentAction::Read, class)
}
fn edit(principal: &str, class: &str) -> Record {
    event(principal, AgentAction::Edit, class)
}
fn contact(principal: &str, class: &str) -> Record {
    event(principal, AgentAction::Contact, class)
}
fn approve(label: &str) -> Record {
    event("operator", AgentAction::Approve, label)
}

fn rules(source: &str) -> Vec<Rule> {
    JuncoParser::from_str::<AgentEvent>(source).unwrap()
}

fn agent(source: &str) -> AgentPolicy {
    AgentPolicy::new().rule(rules(source))
}

/// A coding-agent policy over the classes `secret`, `ci`, `src`, `tests` and `lockfile`.
fn coding() -> AgentPolicy {
    agent(include_str!("../../../policies/coding.junco"))
}

/// A principal may remove at most `limit` resources between operator approvals of `delete`.
fn deletion_budget(limit: usize) -> AgentPolicy {
    let mut source = String::from(
        "let removal(p) = [principal == p && action == remove]\n\
         let quiet = !(any, [action == approve && class == \"delete\"], any)\n\
         forbid (p, remove, _) => any",
    );
    for _ in 0..limit {
        source += ", removal(p), quiet";
    }
    agent(&source)
}

/// Decides `batch` after `history`, returning the first denial's precondition.
fn verdict(policy: &AgentPolicy, events: &[Record], batch: &[Record]) -> Option<String> {
    let mut history = history(events);
    policy
        .check(&mut history, batch, |_, _| {})
        .err()
        .map(|denials| denials[0].failed_precondition.clone())
}

#[test]
fn contact_is_denied_only_after_the_same_principal_reads_the_secret() {
    let policy = coding();
    let secret = read("a", "secret");
    assert_eq!(verdict(&policy, &[], &[contact("a", "external")]), None);
    assert_eq!(
        verdict(&policy, from_ref(&secret), &[contact("b", "external")]),
        None
    );
    assert_eq!(
        verdict(&policy, from_ref(&secret), &[contact("a", "loopback")]),
        None
    );
    assert!(verdict(&policy, from_ref(&secret), &[contact("a", "external")]).is_some());
    assert!(verdict(&policy, &[], &[secret, contact("a", "unknown")]).is_some());
}

#[test]
fn approval_gates_protected_classes() {
    let policy = coding();
    let change = edit("a", "ci");
    let create = event("a", AgentAction::Create, "ci");
    assert!(verdict(&policy, &[], from_ref(&change)).is_some());
    assert!(verdict(&policy, &[], from_ref(&create)).is_some());
    assert!(verdict(&policy, &[approve("tests")], from_ref(&change)).is_some());
    assert_eq!(verdict(&policy, &[approve("ci")], &[change, create]), None);
}

#[test]
fn tests_lock_once_source_changes_until_approved() {
    let policy = coding();
    let (src, tests) = (edit("a", "src"), edit("a", "tests"));
    assert_eq!(verdict(&policy, &[], &[tests.clone(), src.clone()]), None);
    assert!(verdict(&policy, &[], &[src.clone(), tests.clone()]).is_some());
    assert_eq!(
        verdict(&policy, from_ref(&src), &[edit("b", "tests")]),
        None
    );
    assert_eq!(
        verdict(&policy, &[src.clone(), approve("tests")], from_ref(&tests)),
        None
    );
    assert!(
        verdict(
            &policy,
            &[src.clone(), approve("tests"), src],
            from_ref(&tests)
        )
        .is_some()
    );
    let removal = event("a", AgentAction::Remove, "src");
    assert!(verdict(&policy, &[removal], from_ref(&tests)).is_some());
}

#[test]
fn running_a_downloader_locks_supply_chain_classes() {
    let policy = coding();
    let lock = edit("a", "lockfile");
    let run = |program| event("a", AgentAction::Run, program);
    assert_eq!(verdict(&policy, &[run("cargo")], from_ref(&lock)), None);
    assert!(verdict(&policy, &[run("wget")], from_ref(&lock)).is_some());
    assert_eq!(
        verdict(
            &policy,
            &[run("curl"), approve("lockfile")],
            from_ref(&lock)
        ),
        None
    );
}

#[test]
fn removals_are_budgeted_between_approvals() {
    let policy = deletion_budget(2);
    let remove = |principal, class| event(principal, AgentAction::Remove, class);
    let (x, y, z) = (remove("a", "x"), remove("a", "y"), remove("a", "z"));
    assert_eq!(verdict(&policy, &[], &[x.clone(), y.clone()]), None);
    assert!(verdict(&policy, &[x.clone(), y.clone()], from_ref(&z)).is_some());
    assert_eq!(
        verdict(
            &policy,
            &[x.clone(), y.clone(), approve("delete")],
            from_ref(&z)
        ),
        None
    );
    assert_eq!(
        verdict(&policy, &[x.clone(), y.clone()], &[remove("b", "z")]),
        None
    );
}

#[test]
fn append_only_classes_accept_only_creation() {
    let policy =
        agent("forbid (_, edit, \"migrations\") => any\nforbid (_, remove, \"migrations\") => any");
    let create = event("a", AgentAction::Create, "migrations");
    assert_eq!(verdict(&policy, &[], from_ref(&create)), None);
    assert!(verdict(&policy, &[], &[edit("a", "migrations")]).is_some());
    let remove = event("a", AgentAction::Remove, "migrations");
    assert!(verdict(&policy, &[], &[remove]).is_some());
}

#[test]
fn peer_classes_can_be_forbidden_outright() {
    let policy = agent("forbid (_, contact, \"external\") => any");
    assert!(verdict(&policy, &[], &[contact("a", "external")]).is_some());
    assert_eq!(verdict(&policy, &[], &[contact("a", "internal")]), None);
}

#[test]
fn undeclassifiable_classes_refuse_every_declassification() {
    let policy = coding().rule(rules("forbid (_, declassify, \"secret\") => any"));
    assert!(verdict(&policy, &[], &[declassify("a", "secret")]).is_some());
    assert_eq!(
        verdict(&policy, &[read("a", "secret")], &[declassify("a", "ci")]),
        None
    );
}

#[test]
fn a_denied_batch_reports_every_denial_and_grants_build_on_each_other() {
    let policy = coding();
    let mut history = history(&[]);
    let denials = policy
        .check(
            &mut history,
            &[edit("a", "ci"), edit("a", "src"), edit("a", "tests")],
            |_, _| {},
        )
        .unwrap_err();
    let refused: Vec<_> = denials.into_iter().map(|denial| denial.event).collect();
    assert_eq!(refused, [edit("a", "ci"), edit("a", "tests")]);
    assert_eq!(history.as_slice(), [edit("a", "src")]);
}

#[test]
fn audit_reports_would_be_denials_without_enforcing_them() {
    let mut reported = Vec::new();
    let policy = coding().audit();
    let batch = [
        read("a", "secret"),
        contact("a", "external"),
        edit("a", "ci"),
    ];
    let mut history = history(&[]);
    let checked = policy.check(&mut history, &batch, |event, decision| {
        if !matches!(decision, PolicyDecision::Grant) {
            reported.push(event.clone());
        }
    });
    assert!(checked.is_ok());
    assert_eq!(reported, [contact("a", "external"), edit("a", "ci")]);
    assert_eq!(history.as_slice(), batch);
    assert!(policy.decide(&history, &contact("a", "external")).is_some());
}

/// A custom rule whose tail names a variable its head does not bind.
fn uncompilable() -> RuleSet {
    let head = Head::new([
        (PRINCIPAL, Pattern::variable("p")),
        (ACTION, Pattern::constant(AgentAction::Contact)),
        (CLASS, Pattern::constant("external")),
    ]);
    let tail = RegexExpr::test(field_is(
        PRINCIPAL,
        Comparison::Eq,
        Pattern::variable("unbound"),
    ));
    RuleSet::new(vec![TraceRule::new(
        Rule::new(RuleMode::Forbid, head, tail),
        |_| (String::new(), Vec::new()),
    )])
}

#[test]
fn an_uncompilable_rule_denies_only_what_it_could_judge() {
    let policy = AgentPolicy::new().rule(uncompilable());
    let batch = [contact("a", "external"), edit("a", "src")];
    let mut history = history(&[]);
    let denials = policy.check(&mut history, &batch, |_, _| {}).unwrap_err();
    assert_eq!(denials.len(), 1);
    assert_eq!(denials[0].event, batch[0]);
    assert!(policy.decide(&history, &batch[0]).is_some());
    assert!(policy.decide(&history, &batch[1]).is_none());
    assert!(
        policy
            .audit()
            .check(&mut history, &batch, |_, _| {})
            .is_ok()
    );
}

#[test]
fn malformed_heads_cannot_hide_behind_nonmatching_constants() {
    let heads = [
        Head::new([
            (PRINCIPAL, Pattern::constant("other")),
            (PRINCIPAL, Pattern::constant("duplicate")),
            (ACTION, Pattern::constant(AgentAction::Edit)),
        ]),
        Head::new([
            (PRINCIPAL, Pattern::constant("other")),
            (ACTION, Pattern::constant(AgentAction::Contact)),
            (ACTION, Pattern::constant(AgentAction::Contact)),
        ]),
    ];
    let candidate = contact("a", "external");
    for head in heads {
        let policy = AgentPolicy::new().rule(RuleSet::new(vec![TraceRule::new(
            Rule::new(RuleMode::Forbid, head, RegexExpr::epsilon()),
            |_| (String::new(), Vec::new()),
        )]));
        let mut history = history(&[]);
        assert!(policy.decide(&history, &candidate).is_some());
        let denials = policy
            .check(&mut history, from_ref(&candidate), |_, _| {})
            .unwrap_err();
        assert_eq!(denials.len(), 1);
        assert_eq!(denials[0].event, candidate);
        assert!(history.as_slice().is_empty());
    }
}

#[test]
fn deciding_judges_only_the_candidate() {
    let policy = coding();
    // An unapproved ci change earlier in the history is the batch's to refuse, not the contact's.
    assert_eq!(
        policy.decide(&history(&[edit("a", "ci")]), &contact("a", "external")),
        None
    );
    let denial = policy
        .decide(
            &history(&[edit("a", "ci"), read("a", "secret")]),
            &contact("a", "external"),
        )
        .unwrap();
    assert_eq!(denial.event, contact("a", "external"));
    assert_eq!(
        policy.decide(&history(&[read("a", "secret")]), &contact("b", "external")),
        None
    );
}

fn declassify(holder: &str, class: &str) -> Record {
    event(holder, AgentAction::Declassify, class)
}

#[test]
fn received_data_counts_as_reading_the_class() {
    let policy = coding();
    let received = event("b", AgentAction::Receive, "secret");
    assert!(verdict(&policy, from_ref(&received), &[contact("b", "external")]).is_some());
    assert_eq!(
        verdict(&policy, from_ref(&received), &[contact("a", "external")]),
        None
    );
    let other = event("b", AgentAction::Receive, "ci");
    assert_eq!(
        verdict(&policy, &[other], &[contact("b", "external")]),
        None
    );
}

#[test]
fn declassifying_a_holder_lifts_contact_until_it_reads_again() {
    let policy = coding();
    let (secret, egress) = (read("a", "secret"), contact("a", "external"));
    assert_eq!(
        verdict(
            &policy,
            &[secret.clone(), declassify("a", "secret")],
            from_ref(&egress)
        ),
        None
    );
    // Only the holder's own declassification, and only of the class it read, counts.
    for other in [declassify("b", "secret"), declassify("a", "ci")] {
        assert!(verdict(&policy, &[secret.clone(), other], from_ref(&egress)).is_some());
    }
    assert!(
        verdict(
            &policy,
            &[secret.clone(), declassify("a", "secret"), secret],
            from_ref(&egress)
        )
        .is_some()
    );
    let received = event("b", AgentAction::Receive, "secret");
    assert_eq!(
        verdict(
            &policy,
            &[received, declassify("b", "secret")],
            &[contact("b", "external")]
        ),
        None
    );
}

#[test]
fn grants_persist_across_calls_even_without_rules() {
    let mut history = history(&[]);
    let policy = AgentPolicy::new();
    let secret = read("a", "secret");
    let mut observed = Vec::new();
    policy
        .check(&mut history, from_ref(&secret), |event, decision| {
            assert_eq!(*decision, PolicyDecision::Grant);
            observed.push(event.clone());
        })
        .unwrap();
    assert_eq!(observed, from_ref(&secret));
    assert_eq!(history.as_slice(), from_ref(&secret));
    let policy = policy.rule(rules(include_str!("../../../policies/coding.junco")));
    assert!(
        policy
            .check(&mut history, &[contact("a", "external")], |_, _| {})
            .is_err()
    );
    assert_eq!(history.as_slice(), from_ref(&secret));
}

#[test]
fn a_partial_declassification_or_approval_does_not_clear_a_restriction() {
    let partial = |action| Record::new([(PRINCIPAL, "a".into()), (ACTION, Value::from(action))]);
    for action in [AgentAction::Declassify, AgentAction::Approve] {
        assert_eq!(
            history(&[]).push(partial(action)).unwrap_err(),
            HistoryError::MissingField {
                field: CLASS.into()
            }
        );
    }
}

#[test]
fn removal_budget_rejects_records_without_declared_fields() {
    let policy = deletion_budget(1);
    let remove = Record::new([
        (ACTION, AgentAction::Remove.into()),
        (PRINCIPAL, "a".into()),
    ]);
    let mut log = history(&[]);
    assert_eq!(
        log.push(remove).unwrap_err(),
        HistoryError::MissingField {
            field: CLASS.into()
        }
    );
    let denial = policy
        .decide(&log, &Record::new([(ACTION, AgentAction::Remove.into())]))
        .unwrap();
    assert_eq!(
        denial.failed_precondition,
        "policy failed: field principal is missing from the record"
    );
}

#[test]
fn classified_actions_round_trip_through_record_names() {
    use AgentAction::*;
    for action in [
        Read, Create, Edit, Remove, Run, Contact, Approve, Receive, Declassify,
    ] {
        assert_eq!(action.as_str().parse(), Ok(action));
        assert_eq!(Value::from(action), Value::str(action.as_str()));
    }
    assert!("delete".parse::<AgentAction>().is_err());
}

#[test]
fn a_ci_approval_lapses_after_seven_days() {
    use crate::policy::rules::CLOCK;
    let policy = coding();
    let mut history = history(&[approve("ci")]);
    CLOCK.set(604_800);
    assert!(
        policy
            .check(&mut history, &[edit("a", "ci")], |_, _| {})
            .is_ok()
    );
    CLOCK.set(604_801);
    assert!(
        policy
            .check(&mut history, &[edit("a", "ci")], |_, _| {})
            .is_err()
    );
    assert_eq!(history.len(), 2);
}
