//! The lock table, checked against an independent claim-state oracle.

use std::sync::Arc;

use history_semantics::PolicyDecision;
use history_store::{History, Store};
use history_syntax::{Record, Ty, Value};
use junco_core::HistoryError;

use super::LockPolicy;
use crate::Action;
use crate::fields::{ACTION, PRINCIPAL, RESOURCE};

const ACTIONS: [Action; 4] = [Action::Read, Action::Edit, Action::Release, Action::Remove];

/// A fresh policy with no warm cursors: the reference every retained decision must match.
fn cold(history: &History, candidate: &Record) -> PolicyDecision {
    LockPolicy::new(Arc::clone(history.store()))
        .unwrap()
        .decide(history, candidate)
        .unwrap()
}

const ME: &str = "self";
const OTHER: &str = "other";
const X: &str = "src/x";
const Y: &str = "src/y";

fn store() -> Arc<Store> {
    Arc::new(Store::new(&[(PRINCIPAL, Ty::Str), (ACTION, Ty::Str), (RESOURCE, Ty::Str)]).unwrap())
}

fn event(who: &str, action: Action, path: &str) -> Record {
    Record::new([
        (PRINCIPAL, Value::str(who)),
        (ACTION, action.into()),
        (RESOURCE, Value::str(path)),
    ])
}

fn on_x(who: &str, action: Action) -> Record {
    event(who, action, X)
}

/// Which principal, if any, holds a claim, seen from the acting principal "self".
#[derive(Clone, Copy, Debug, PartialEq)]
enum Holder {
    Nobody,
    Myself,
    Another,
}

impl Holder {
    fn who(self) -> Option<&'static str> {
        match self {
            Self::Nobody => None,
            Self::Myself => Some(ME),
            Self::Another => Some(OTHER),
        }
    }
}

/// A history leaving `owner` owning and `reader` last reading `src/x`.
fn history(owner: Holder, reader: Holder) -> History {
    History::from_events(
        store(),
        [
            reader.who().map(|reader| on_x(reader, Action::Read)),
            owner.who().map(|owner| on_x(owner, Action::Edit)),
        ]
        .into_iter()
        .flatten(),
    )
    .unwrap()
}

/// `None` grants; `Some(true)` is an owner denial, `Some(false)` a reader denial.
fn oracle(owner: Holder, reader: Holder, action: Action) -> Option<bool> {
    let owner_blocks = owner == Holder::Another && action != Action::Read;
    let reader_blocks =
        reader == Holder::Another && matches!(action, Action::Edit | Action::Remove);
    if owner_blocks {
        Some(true)
    } else if reader_blocks {
        Some(false)
    } else {
        None
    }
}

fn verdict(decision: PolicyDecision) -> Option<bool> {
    match decision {
        PolicyDecision::Grant => None,
        PolicyDecision::Deny {
            failed_precondition,
            ..
        } => Some(failed_precondition.contains(" is owned by ")),
    }
}

#[test]
fn lock_policy_matches_the_claim_table_exhaustively() {
    let holders = [Holder::Nobody, Holder::Myself, Holder::Another];
    for owner in holders {
        for reader in holders {
            let history = history(owner, reader);
            for action in ACTIONS {
                assert_eq!(
                    verdict(cold(&history, &on_x(ME, action))),
                    oracle(owner, reader, action),
                    "owner={owner:?} reader={reader:?} action={action}",
                );
            }
        }
    }
}

fn grants(history: &History, principal: &str, action: Action) -> bool {
    cold(history, &on_x(principal, action)) == PolicyDecision::Grant
}

#[test]
fn release_clears_only_ownership_and_remove_clears_both_claims() {
    let read_then_edit = || [on_x(OTHER, Action::Read), on_x(OTHER, Action::Edit)];

    let mut released = History::from_events(store(), read_then_edit()).unwrap();
    released.push(on_x(OTHER, Action::Release)).unwrap();
    // The owner is gone, but the reader claim survives a release.
    assert!(grants(&released, ME, Action::Release));
    assert!(!grants(&released, ME, Action::Edit));
    assert!(!grants(&released, ME, Action::Remove));

    let mut removed = History::from_events(store(), read_then_edit()).unwrap();
    removed.push(on_x(OTHER, Action::Remove)).unwrap();
    // Recreating a removed name needs no read of a missing file.
    assert!(grants(&removed, ME, Action::Edit));
    assert!(grants(&removed, ME, Action::Remove));

    // A release then a fresh edit reacquires ownership.
    released.push(on_x(OTHER, Action::Edit)).unwrap();
    assert!(!grants(&released, ME, Action::Release));
    // Claims on another resource never interfere.
    assert_eq!(
        cold(&released, &event(ME, Action::Edit, Y)),
        PolicyDecision::Grant
    );
}

#[test]
fn foreign_edits_require_a_fresh_read_even_after_release() {
    for prefix in [
        vec![
            on_x(ME, Action::Read),
            on_x(OTHER, Action::Edit),
            on_x(OTHER, Action::Release),
        ],
        // A policy-legal interleaving: self reads while other owns the file,
        // then other edits again before releasing it.
        vec![
            on_x(OTHER, Action::Edit),
            on_x(ME, Action::Read),
            on_x(OTHER, Action::Read),
            on_x(OTHER, Action::Edit),
            on_x(OTHER, Action::Release),
            on_x(ME, Action::Release),
        ],
    ] {
        let store = store();
        let policy = LockPolicy::new(store.clone()).unwrap();
        let mut history = History::from_events(store, prefix).unwrap();
        for action in [Action::Edit, Action::Remove] {
            let PolicyDecision::Deny { allowed_fixes, .. } =
                policy.decide(&history, &on_x(ME, action)).unwrap()
            else {
                panic!("stale {action} granted over {history:?}");
            };
            assert_eq!(allowed_fixes, vec!["self read src/x"]);
        }

        let read = on_x(ME, Action::Read);
        assert_eq!(
            policy.decide(&history, &read).unwrap(),
            PolicyDecision::Grant
        );
        history.push(read).unwrap();
        for action in [Action::Edit, Action::Remove] {
            assert_eq!(
                policy.decide(&history, &on_x(ME, action)).unwrap(),
                PolicyDecision::Grant,
            );
        }
        history.push(on_x(ME, Action::Edit)).unwrap();
        history.push(on_x(ME, Action::Release)).unwrap();
        assert_eq!(
            policy.decide(&history, &on_x(ME, Action::Edit)).unwrap(),
            PolicyDecision::Grant,
        );
    }
}

#[test]
fn retained_policy_matches_cold_decisions_across_history_updates() {
    let store = store();
    let policy = LockPolicy::new(store.clone()).unwrap();
    let mut history = History::new(store).unwrap();
    let candidates = [
        on_x(ME, Action::Edit),
        on_x(OTHER, Action::Release),
        on_x(OTHER, Action::Read),
        on_x(ME, Action::Release),
        on_x(ME, Action::Edit),
        on_x(OTHER, Action::Edit),
        on_x(OTHER, Action::Remove),
        on_x(ME, Action::Read),
        on_x(ME, Action::Remove),
        on_x(OTHER, Action::Edit),
    ];

    for candidate in candidates {
        let expected = cold(&history, &candidate);
        let actual = policy.decide(&history, &candidate).unwrap();
        assert_eq!(actual, expected);
        if actual == PolicyDecision::Grant {
            history.push(candidate).unwrap();
        }
    }
}

#[test]
fn truncation_refolds_the_claim_table() {
    let store = store();
    let policy = LockPolicy::new(store.clone()).unwrap();
    let mut history =
        History::from_events(store, [on_x(ME, Action::Read), on_x(OTHER, Action::Edit)]).unwrap();
    let edit = on_x(ME, Action::Edit);
    let owned = policy.decide(&history, &edit).unwrap();
    assert_eq!(owned, cold(&history, &edit));
    assert!(
        matches!(&owned, PolicyDecision::Deny { failed_precondition, .. }
        if failed_precondition.starts_with("src/x is owned by other;"))
    );

    // Same id and length, new revision: a table that trusted its `consumed` index would still
    // name self as the last reader.
    history.truncate(1).unwrap();
    history.push(on_x(OTHER, Action::Read)).unwrap();
    let read = policy.decide(&history, &edit).unwrap();
    assert_eq!(read, cold(&history, &edit));
    assert!(
        matches!(&read, PolicyDecision::Deny { failed_precondition, .. }
        if failed_precondition.starts_with("src/x was last read by other;"))
    );
}

#[test]
fn alternating_histories_refold_the_claim_table() {
    let store = store();
    let policy = LockPolicy::new(store.clone()).unwrap();
    let owned = History::from_events(store.clone(), [on_x(OTHER, Action::Edit)]).unwrap();
    let read =
        History::from_events(store, [on_x(ME, Action::Edit), on_x(OTHER, Action::Read)]).unwrap();
    let edit = on_x(ME, Action::Edit);
    for history in [&owned, &read, &owned, &read] {
        assert_eq!(policy.decide(history, &edit).unwrap(), cold(history, &edit));
    }
}

/// Asserts the literal `src/x` outcomes for self after self's edit and other's read: self owns
/// it, so release grants, but other's read claim blocks the edit. Runs twice so the second pass
/// decides on warm progress cursors.
fn assert_x_owner_and_reader(policy: &LockPolicy, history: &History) {
    for _ in 0..2 {
        assert_eq!(
            policy.decide(history, &on_x(ME, Action::Release)).unwrap(),
            PolicyDecision::Grant,
            "{history:?}",
        );
        let PolicyDecision::Deny { allowed_fixes, .. } =
            policy.decide(history, &on_x(ME, Action::Edit)).unwrap()
        else {
            panic!("{history:?}")
        };
        assert_eq!(allowed_fixes, ["self read src/x"], "{history:?}");
    }
}

#[test]
fn other_resource_changes_preserve_owner_and_reader() {
    let store = store();
    let policy = LockPolicy::new(store.clone()).unwrap();
    let mut history =
        History::from_events(store, [on_x(ME, Action::Edit), on_x(OTHER, Action::Read)]).unwrap();
    assert_x_owner_and_reader(&policy, &history);

    for (who, action) in [
        (ME, Action::Read),
        (OTHER, Action::Read),
        (OTHER, Action::Edit),
        (OTHER, Action::Release),
        (OTHER, Action::Remove),
    ] {
        let candidate = event(who, action, Y);
        assert_eq!(
            policy.decide(&history, &candidate).unwrap(),
            PolicyDecision::Grant,
            "{candidate:?} over {history:?}",
        );
        history.push(candidate).unwrap();
        assert_x_owner_and_reader(&policy, &history);
    }
}

#[test]
fn retained_policy_rejects_a_foreign_store_without_mutating_history() {
    let policy = LockPolicy::new(store()).unwrap();
    let history = History::from_events(store(), [on_x(OTHER, Action::Edit)]).unwrap();
    assert_eq!(
        policy.decide(&history, &on_x(ME, Action::Read)),
        Err(HistoryError::WrongHistoryOwner),
    );
    assert_eq!(history.as_slice(), &[on_x(OTHER, Action::Edit)]);
    assert_eq!(
        cold(&history, &on_x(ME, Action::Read)),
        PolicyDecision::Grant,
    );
}

#[test]
fn partial_records_are_rejected_and_leave_claims_intact() {
    let store = store();
    let policy = LockPolicy::new(store.clone()).unwrap();
    let mut history = History::from_events(store, [on_x(OTHER, Action::Edit)]).unwrap();
    let edit = on_x(ME, Action::Edit);
    for (partial, missing) in [
        (Record::new([(RESOURCE, Value::str(X))]), PRINCIPAL),
        (
            Record::new([(ACTION, Action::Release.into()), (RESOURCE, Value::str(X))]),
            PRINCIPAL,
        ),
        (
            Record::new([
                (ACTION, Action::Remove.into()),
                (PRINCIPAL, Value::str(OTHER)),
            ]),
            RESOURCE,
        ),
    ] {
        let error = HistoryError::MissingField {
            field: missing.to_owned(),
        };
        assert_eq!(policy.decide(&history, &partial), Err(error.clone()));
        assert_eq!(history.push(partial).unwrap_err(), error);
        let PolicyDecision::Deny {
            failed_precondition,
            allowed_fixes,
        } = policy.decide(&history, &edit).unwrap()
        else {
            panic!("a partial operation cleared the lock");
        };
        assert!(failed_precondition.starts_with("src/x is owned by other;"));
        assert_eq!(allowed_fixes, ["other release src/x"]);
    }
    let malformed = Record::new([(ACTION, Value::int(0))]);
    assert_eq!(
        policy.decide(&history, &malformed),
        Err(HistoryError::FieldType {
            field: ACTION.to_owned(),
            expected: Ty::Str,
            found: Ty::Int,
        })
    );
}
