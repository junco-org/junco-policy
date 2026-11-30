#[path = "common/limit_scenario.rs"]
mod scenario;

use history_semantics::Validator;
use history_store::{History, Store, StoreLimits};
use junco_core::{
    CompileError, HistoryError, Request,
    limits::{LimitError, Limits},
};
use junco_policy::Action;
use scenario::{prior_edit_rule, record};
use std::sync::Arc;

fn store(rlimit: u64) -> Arc<Store> {
    Arc::new(
        Store::with_limits(
            3,
            StoreLimits {
                rlimit: Some(rlimit),
                mlimit: None,
            },
        )
        .unwrap(),
    )
}

fn exhausted(limit: u64) -> LimitError {
    LimitError::ResourceLimitExceeded { used: limit, limit }
}

#[test]
fn publication_and_work_checkpoints_share_eight_units() {
    let mut meter = store(8).limiter();
    for _ in 0..7 {
        meter.checkpoint().unwrap();
    }
    meter.publication_checkpoint().unwrap();
    assert_eq!(meter.checkpoint(), Err(exhausted(8)));
    assert_eq!(meter.publication_checkpoint(), Err(exhausted(8)));
}

#[test]
fn compilation_consumes_the_call_budget() {
    for limit in [1, 8] {
        let mut builder = Validator::builder(store(limit));
        assert_eq!(
            builder.add_rule(prior_edit_rule()).err(),
            Some(CompileError::Runtime(HistoryError::Limit(exhausted(limit))))
        );
    }
}

#[test]
fn individual_appends_get_fresh_budgets_but_bulk_operations_share_one() {
    let store = store(8);
    let read = record(0, Action::Read, 0);
    let mut history = History::new(store.clone()).unwrap();
    for _ in 0..8 {
        history.push(read.clone()).unwrap();
    }
    assert_eq!(history.try_clone().unwrap().len(), 8);
    history.push(read.clone()).unwrap();
    let error = HistoryError::Limit(exhausted(8));
    assert_eq!(history.try_clone().err(), Some(error.clone()));
    assert_eq!(
        History::from_events(store, std::iter::repeat_n(read, 9)).err(),
        Some(error)
    );
}

#[test]
fn release_replay_obeys_the_call_budget() {
    const SMALL: u64 = 4096;
    let read = record(0, Action::Read, 0);
    let release = record(0, Action::Release, 0);
    for (count, limit, expected) in [
        (64, 1_000, Ok(false)),
        (SMALL + 1, SMALL, Err(HistoryError::Limit(exhausted(SMALL)))),
        (SMALL + 1, 1_000_000, Ok(false)),
    ] {
        let mut builder = Validator::builder(store(limit));
        builder.add_rule(prior_edit_rule()).unwrap();
        let mut validator = builder.finish().unwrap();
        // Reads miss the rule head. The first release must replay every read to rule out an edit.
        for _ in 0..count {
            assert!(
                validator
                    .check(Request::new(read.clone(), ()))
                    .unwrap()
                    .is_grant()
            );
        }
        assert_eq!(validator.permits(&release), expected);
        assert_eq!(
            validator
                .check(Request::new(release.clone(), ()))
                .map(|decision| decision.is_grant()),
            expected
        );
    }
}
