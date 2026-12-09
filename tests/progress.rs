//! Public contracts of record payloads and retained history progress.

mod common;

use common::lock;
use history_semantics::{Decision, PolicyDecision, Validator};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Ty, Value,
};
use junco_core::{HistoryError, Request};
use junco_policy::{
    Action, LockPolicy,
    fields::{ACTION, PRINCIPAL, RESOURCE},
};
use std::sync::Arc;

const ALICE: i64 = 1;
const BOB: i64 = 2;
const A: i64 = 1;
const B: i64 = 2;
const OPERATIONS: [Action; 4] = [Action::Read, Action::Edit, Action::Release, Action::Remove];
const LOCK: [(&str, Ty); 3] = [(PRINCIPAL, Ty::Int), (ACTION, Ty::Str), (RESOURCE, Ty::Int)];

/// A fresh policy with no warm cursors: the reference every retained decision must match.
fn cold(history: &History, candidate: &Record) -> PolicyDecision {
    LockPolicy::new(Arc::clone(history.store()))
        .unwrap()
        .decide(history, candidate)
        .unwrap()
}

fn action_is(action: Action) -> TestExpr {
    TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(ACTION, Pattern::constant(action)),
    )
}

/// Head matching every `Release` candidate, binding its principal `actor` and resource `doc`.
fn release_head() -> Head {
    Head::new([
        (PRINCIPAL, Pattern::variable("actor")),
        (ACTION, Pattern::constant(Action::Release)),
        (RESOURCE, Pattern::variable("doc")),
    ])
}

/// `All · T · All`.
fn contains(test: TestExpr) -> RegexExpr {
    RegexExpr::concat([RegexExpr::all(), RegexExpr::test(test), RegexExpr::all()])
}

/// Release requires an earlier edit of the same resource by the same principal.
fn prior_edit() -> Rule {
    let same_edit = TestExpr::and([
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(PRINCIPAL, Pattern::variable("actor")),
        ),
        action_is(Action::Edit),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::variable("doc")),
        ),
    ]);
    Rule::new(RuleMode::Require, release_head(), contains(same_edit))
}

fn validator_with(store: Arc<Store>, rules: &[Rule]) -> Validator {
    let mut builder = Validator::builder(store);
    for rule in rules {
        builder.add_rule(rule.clone()).expect("test rule compiles");
    }
    builder.finish().unwrap()
}

/// First violated mode of `candidate` after uncached replay of `history` by a fresh validator.
fn fresh(rules: &[Rule], history: &[Record], candidate: &Record) -> Option<RuleMode> {
    let mut validator = validator_with(Arc::new(Store::new(&LOCK).unwrap()), rules);
    for event in history {
        assert!(
            validator
                .check(Request::new(event.clone(), ()))
                .unwrap()
                .is_grant(),
            "fresh replay regrants committed history"
        );
    }
    mode(
        validator
            .check(Request::new(candidate.clone(), ()))
            .unwrap(),
    )
}

fn mode<M>(decision: Decision<M>) -> Option<RuleMode> {
    match decision {
        Decision::Grant(_) => None,
        Decision::Denied(denial) => Some(denial.mode),
    }
}

/// Checks `candidate` with the retained validator and asserts the fresh-replay verdict and mode.
fn check_matches_fresh(
    validator: &mut Validator,
    rules: &[Rule],
    candidate: Record,
) -> Option<RuleMode> {
    let expected = fresh(rules, validator.history(), &candidate);
    let retained = mode(validator.check(Request::new(candidate, ())).unwrap());
    assert_eq!(retained, expected);
    retained
}

fn payload(actor: i64, action: Action, doc: i64, payload: impl Into<Value>) -> Record {
    Record::new([
        (PRINCIPAL, Value::int(actor)),
        (ACTION, action.into()),
        (RESOURCE, Value::int(doc)),
        ("payload", payload.into()),
    ])
}

#[test]
fn rules_use_named_fields_and_history_keeps_full_payloads() {
    let rules = [prior_edit()];
    let mut validator = validator_with(Arc::new(Store::new(&LOCK).unwrap()), &rules);
    let alice = payload(ALICE, Action::Release, A, "probe");
    let bob = payload(BOB, Action::Release, A, "probe");
    let other_doc = payload(ALICE, Action::Release, B, "probe");
    let events = [
        payload(BOB, Action::Read, A, "read"),
        payload(BOB, Action::Remove, A, "approval"),
        payload(ALICE, Action::Edit, A, "edit"),
    ];
    assert!(!validator.permits(&alice).unwrap());
    for event in &events {
        assert!(
            validator
                .check(Request::new(event.clone(), ()))
                .unwrap()
                .is_grant()
        );
    }
    assert_eq!(validator.history(), events);
    assert!(validator.permits(&alice).unwrap());
    assert!(!validator.permits(&bob).unwrap());
    assert!(!validator.permits(&other_doc).unwrap());
    for candidate in [&alice, &bob, &other_doc] {
        assert_eq!(
            validator.permits(candidate).unwrap(),
            fresh(&rules, validator.history(), candidate).is_none()
        );
    }
}

#[test]
fn cached_residual_advances_at_every_appended_event() {
    // Probe-only head; `a · All · b` with a = Read, b = Edit, x = Remove.
    let probe_actor = 99i64;
    let probe_doc = 99i64;
    let rules = [Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, Pattern::constant(probe_actor)),
            (ACTION, Pattern::constant(Action::Release)),
            (RESOURCE, Pattern::constant(probe_doc)),
        ]),
        RegexExpr::concat([
            RegexExpr::test(action_is(Action::Read)),
            RegexExpr::all(),
            RegexExpr::test(action_is(Action::Edit)),
        ]),
    )];
    let candidate = lock(probe_actor, Action::Release, probe_doc);
    let word = [
        Action::Read,
        Action::Edit,
        Action::Edit,
        Action::Remove,
        Action::Edit,
    ];
    let expected = [false, false, true, true, false, true];

    let mut validator = validator_with(Arc::new(Store::new(&LOCK).unwrap()), &rules);
    for (split, expected) in expected.into_iter().enumerate() {
        for pass in ["first", "repeat"] {
            assert_eq!(
                validator.permits(&candidate).unwrap(),
                expected,
                "{pass} prefix {split}"
            );
        }
        assert_eq!(
            fresh(&rules, validator.history(), &candidate).is_none(),
            expected
        );
        if let Some(&action) = word.get(split) {
            assert!(
                validator
                    .check(Request::new(lock(ALICE, action, A), ()))
                    .unwrap()
                    .is_grant()
            );
        }
    }
    assert_eq!(validator.history().len(), 5);
}

#[test]
fn rollback_then_same_length_append_does_not_leak_a_warmed_grant() {
    let rules = [prior_edit()];
    let release = lock(ALICE, Action::Release, A);
    let mut validator = validator_with(Arc::new(Store::new(&LOCK).unwrap()), &rules);

    let before = validator.checkpoint();
    assert!(
        validator
            .check(Request::new(lock(ALICE, Action::Edit, A), ()))
            .unwrap()
            .is_grant()
    );
    assert!(validator.permits(&release).unwrap());
    assert!(validator.permits(&release).unwrap());

    validator.rollback(before).unwrap();
    assert!(
        validator
            .check(Request::new(lock(BOB, Action::Edit, B), ()))
            .unwrap()
            .is_grant()
    );
    assert_eq!(validator.history().len(), 1);
    assert!(!validator.permits(&release).unwrap());
    assert!(fresh(&rules, validator.history(), &release).is_some());
}

#[test]
fn owners_and_replacements_keep_separate_progress() {
    let store = Arc::new(Store::new(&LOCK).unwrap());
    let policy = LockPolicy::new(Arc::clone(&store)).unwrap();
    let release = lock(ALICE, Action::Release, A);

    // Two clones of one empty owner share length and revision but never progress.
    let empty = History::new(Arc::clone(&store)).unwrap();
    let mut first = empty.try_clone().unwrap();
    let mut second = empty.try_clone().unwrap();
    first.push(lock(ALICE, Action::Edit, A)).unwrap();
    second.push(lock(BOB, Action::Edit, A)).unwrap();
    assert_eq!(
        policy.decide(&first, &release).unwrap(),
        PolicyDecision::Grant
    );
    assert_eq!(
        policy.decide(&first, &release).unwrap(),
        PolicyDecision::Grant
    );
    let denied = policy.decide(&second, &release).unwrap();
    assert_ne!(denied, PolicyDecision::Grant);
    assert_eq!(denied, cold(&second, &release));

    // Truncate-and-reappend replaces a warmed branch on one owner.
    let mut owner = History::from_events(store, [lock(ALICE, Action::Edit, A)]).unwrap();
    assert_eq!(
        policy.decide(&owner, &release).unwrap(),
        PolicyDecision::Grant
    );
    assert_eq!(
        policy.decide(&owner, &release).unwrap(),
        PolicyDecision::Grant
    );
    owner.truncate(0).unwrap();
    owner.push(lock(BOB, Action::Edit, A)).unwrap();
    let replaced = policy.decide(&owner, &release).unwrap();
    assert_ne!(replaced, PolicyDecision::Grant);
    assert_eq!(replaced, cold(&owner, &release));
}

#[test]
fn foreign_and_future_checkpoints_are_rejected_before_mutation() {
    let events = [lock(ALICE, Action::Read, A), lock(BOB, Action::Read, B)];
    let store = Arc::new(Store::new(&LOCK).unwrap());
    let mut owner = History::from_events(Arc::clone(&store), events.iter().cloned()).unwrap();
    let other = History::from_events(store, events.iter().cloned()).unwrap();
    let foreign = other.checkpoint();
    assert_eq!(
        owner.rollback(foreign),
        Err(HistoryError::WrongCheckpointOwner)
    );
    assert_eq!(owner.as_slice(), events);

    let clone_checkpoint = owner.try_clone().unwrap().checkpoint();
    assert_eq!(
        owner.rollback(clone_checkpoint),
        Err(HistoryError::WrongCheckpointOwner)
    );
    assert_eq!(owner.as_slice(), events);

    let future = owner.checkpoint();
    owner.truncate(1).unwrap();
    assert_eq!(
        owner.rollback(future),
        Err(HistoryError::CheckpointBeyondHistory)
    );
    assert_eq!(owner.as_slice(), &events[..1]);

    owner.truncate(5).unwrap();
    assert_eq!(owner.as_slice(), &events[..1]);

    // Validators delegate to their owner; denials never append.
    let rules = [prior_edit()];
    let store = Arc::new(Store::new(&LOCK).unwrap());
    let mut validator = validator_with(Arc::clone(&store), &rules);
    let mut stranger = validator_with(store, &rules);
    assert!(
        stranger
            .check(Request::new(lock(BOB, Action::Read, B), ()))
            .unwrap()
            .is_grant()
    );
    let stranger_checkpoint = stranger.checkpoint();
    assert_eq!(
        validator.rollback(stranger_checkpoint),
        Err(HistoryError::WrongCheckpointOwner)
    );
    for _ in 0..2 {
        let denied = validator
            .check(Request::new(lock(ALICE, Action::Release, A), ()))
            .unwrap();
        assert_eq!(mode(denied), Some(RuleMode::Require));
        assert!(validator.history().is_empty());
    }
}

#[cfg(feature = "test-util")]
#[test]
fn evicted_cursor_rereads_history_and_keeps_its_verdict() {
    let rules = [prior_edit()];
    let mut validator = validator_with(Arc::new(Store::new(&LOCK).unwrap()), &rules);
    assert!(
        validator
            .check(Request::new(payload(ALICE, Action::Edit, A, 0), ()))
            .unwrap()
            .is_grant()
    );

    let alice = lock(ALICE, Action::Release, A);
    assert!(validator.permits(&alice).unwrap());
    validator.reset_work_events();
    assert!(validator.permits(&alice).unwrap());
    assert_eq!(validator.work_events(), 0, "a warm cursor reads no history");

    for actor in 100..116 {
        assert!(!validator.permits(&lock(actor, Action::Release, A)).unwrap());
    }
    validator.reset_work_events();
    assert!(validator.permits(&alice).unwrap());
    assert_eq!(
        validator.work_events(),
        1,
        "an evicted cursor refolds history"
    );
    validator.reset_work_events();
    assert!(validator.permits(&alice).unwrap());
    assert_eq!(validator.work_events(), 0, "a warm cursor reads no history");
    assert!(fresh(&rules, validator.history(), &alice).is_none());
    assert_eq!(validator.history().len(), 1);

    // Opposite verdicts after append and after rollback.
    let bob = lock(BOB, Action::Release, A);
    assert!(!validator.permits(&bob).unwrap());
    let before = validator.checkpoint();
    assert!(
        validator
            .check(Request::new(payload(BOB, Action::Edit, A, 1), ()))
            .unwrap()
            .is_grant()
    );
    assert!(validator.permits(&bob).unwrap());
    assert!(fresh(&rules, validator.history(), &bob).is_none());
    validator.rollback(before).unwrap();
    assert!(!validator.permits(&bob).unwrap());
    assert!(fresh(&rules, validator.history(), &bob).is_some());
}

#[test]
fn alternating_bindings_and_owners_change_work_never_verdicts() {
    // Forbid repeating an identical operation; the head binds the action, so every distinct
    // action and resource is a distinct cursor key.
    let same_operation = TestExpr::and([
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(PRINCIPAL, Pattern::variable("actor")),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(ACTION, Pattern::variable("operation")),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::variable("doc")),
        ),
    ]);
    let rules = [Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("actor")),
            (ACTION, Pattern::variable("operation")),
            (RESOURCE, Pattern::variable("doc")),
        ]),
        contains(same_operation),
    )];
    let store = Arc::new(Store::new(&LOCK).unwrap());
    let mut validator = validator_with(Arc::clone(&store), &rules);
    // Nine distinct (operation, doc) pairs, so every seed is granted.
    for index in 0..9i64 {
        let event = lock(ALICE, OPERATIONS[index as usize % 4], index % 3);
        assert!(validator.check(Request::new(event, ())).unwrap().is_grant());
    }
    for _ in 0..2 {
        for index in 0..40i64 {
            let candidate = lock(ALICE, OPERATIONS[index as usize % 4], index % 6);
            assert_eq!(
                validator.permits(&candidate).unwrap(),
                fresh(&rules, validator.history(), &candidate).is_none(),
                "{candidate:?}"
            );
        }
    }

    let policy = LockPolicy::new(Arc::clone(&store)).unwrap();
    let owners = [
        History::from_events(Arc::clone(&store), [lock(ALICE, Action::Edit, A)]).unwrap(),
        History::from_events(Arc::clone(&store), [lock(BOB, Action::Edit, A)]).unwrap(),
        History::new(store).unwrap(),
    ];
    for _ in 0..2 {
        for index in 0..30i64 {
            let owner = &owners[index as usize % owners.len()];
            let candidate = lock(index % 20, Action::Release, index % 2 + 1);
            assert_eq!(
                policy.decide(owner, &candidate).unwrap(),
                cold(owner, &candidate)
            );
        }
    }
}

#[test]
fn lagging_rules_resume_independently_after_rollback() {
    let rules = [
        Rule::new(
            RuleMode::Require,
            release_head(),
            contains(action_is(Action::Edit)),
        ),
        Rule::new(
            RuleMode::Forbid,
            release_head(),
            contains(action_is(Action::Remove)),
        ),
    ];
    let release = lock(ALICE, Action::Release, A);
    let mut validator = validator_with(Arc::new(Store::new(&LOCK).unwrap()), &rules);
    let empty = validator.checkpoint();

    assert_eq!(
        check_matches_fresh(&mut validator, &rules, lock(ALICE, Action::Edit, A)),
        None
    );
    assert_eq!(
        check_matches_fresh(&mut validator, &rules, release.clone()),
        None
    );

    validator.rollback(empty).unwrap();
    assert_eq!(
        check_matches_fresh(&mut validator, &rules, release.clone()),
        Some(RuleMode::Require)
    );

    assert_eq!(
        check_matches_fresh(&mut validator, &rules, lock(ALICE, Action::Remove, A)),
        None
    );
    assert_eq!(
        check_matches_fresh(&mut validator, &rules, lock(ALICE, Action::Edit, A)),
        None
    );
    assert_eq!(
        check_matches_fresh(&mut validator, &rules, release),
        Some(RuleMode::Forbid)
    );
}

#[cfg(feature = "test-util")]
#[test]
fn warm_permits_read_no_history_and_one_append_reads_one_event() {
    let rules = [Rule::new(
        RuleMode::Require,
        release_head(),
        RegexExpr::star(RegexExpr::test(action_is(Action::Read))),
    )];
    let mut validator = validator_with(Arc::new(Store::new(&LOCK).unwrap()), &rules);
    for sequence in 0..4_096 {
        let event = payload(sequence % 7, Action::Read, sequence % 5, sequence);
        assert!(validator.check(Request::new(event, ())).unwrap().is_grant());
    }
    let candidate = lock(ALICE, Action::Release, A);

    validator.reset_work_events();
    assert!(validator.permits(&candidate).unwrap());
    assert_eq!(validator.work_events(), 4_096);
    validator.reset_work_events();
    for _ in 0..3 {
        validator.reset_work_events();
        assert!(validator.permits(&candidate).unwrap());
        assert_eq!(
            validator.work_events(),
            0,
            "unchanged history is not replayed"
        );
    }

    let before = validator.checkpoint();
    assert!(
        validator
            .check(Request::new(payload(BOB, Action::Read, B, 4_096), ()))
            .unwrap()
            .is_grant()
    );
    validator.reset_work_events();
    assert!(validator.permits(&candidate).unwrap());
    assert_eq!(
        validator.work_events(),
        1,
        "one append folds exactly one event"
    );
    validator.reset_work_events();
    assert!(validator.permits(&candidate).unwrap());
    assert_eq!(validator.work_events(), 0);

    assert!(
        validator
            .check(Request::new(payload(BOB, Action::Edit, B, 4_097), ()))
            .unwrap()
            .is_grant()
    );
    validator.reset_work_events();
    assert!(!validator.permits(&candidate).unwrap());
    assert_eq!(
        validator.work_events(),
        1,
        "rejecting append folds exactly one event"
    );
    validator.rollback(before).unwrap();
    let expected = fresh(&rules, validator.history(), &candidate).is_none();
    assert!(expected);
    assert_eq!(validator.permits(&candidate).unwrap(), expected);
}
