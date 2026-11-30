//! Positive and negative cases for each phase metered by a store's per-call work limit.

#[path = "common/limit_scenario.rs"]
mod scenario;

use history_semantics::{PolicyDecision, TracePolicy, TraceRule, Validator};
use history_store::{History, Store, StoreLimits};
use history_syntax::Record;
use junco_core::{
    CompileError, HistoryError, Request,
    limits::{LimitError, Limits},
};
use junco_policy::{Action, LockPolicy};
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

fn limit(limit: u64) -> HistoryError {
    HistoryError::Limit(exhausted(limit))
}

fn trace_rule() -> TraceRule {
    TraceRule::new(prior_edit_rule(), |_: &Record| {
        ("needs a prior edit".to_owned(), Vec::new())
    })
}

fn reads(store: Arc<Store>, count: usize) -> History {
    let mut history = History::new(store).unwrap();
    for _ in 0..count {
        history.push(record(0, Action::Read, 0)).unwrap();
    }
    history
}

#[test]
fn meter_ok_eight_units_admit_eight_checkpoints() {
    let s = store(8);
    let mut meter = s.limiter();
    for _ in 0..7 {
        meter.checkpoint().unwrap();
    }
    meter.publication_checkpoint().unwrap();
    assert_eq!(meter.checkpoint(), Err(exhausted(8)));

    let mut again = s.limiter();
    for _ in 0..8 {
        again.checkpoint().unwrap();
    }
}

#[test]
fn meter_err_ninth_checkpoint_of_either_kind() {
    let s = store(8);
    let mut meter = s.limiter();
    for _ in 0..8 {
        meter.checkpoint().unwrap();
    }
    assert_eq!(meter.checkpoint(), Err(exhausted(8)));
    assert_eq!(meter.publication_checkpoint(), Err(exhausted(8)));
    assert_eq!(meter.checkpoint(), Err(exhausted(8)));
    assert_eq!(s.limiter().checkpoint(), Ok(()));
}

#[test]
fn compile_ok_rules_within_the_budget() {
    let s = store(1_000_000);
    let release = record(0, Action::Release, 0);
    let mut builder = Validator::builder(s.clone());
    builder.add_rule(prior_edit_rule()).unwrap();
    let mut validator = builder.finish().unwrap();
    assert_eq!(validator.permits(&release), Ok(false));

    let mut policy = TracePolicy::new(s.clone(), [trace_rule()]).unwrap();
    let empty = History::new(s.clone()).unwrap();
    assert_eq!(
        policy.decide(&empty, &release),
        Ok(PolicyDecision::Deny {
            failed_precondition: "needs a prior edit".into(),
            allowed_fixes: Vec::new(),
        })
    );
    LockPolicy::new(s).unwrap();
}

#[test]
fn compile_err_rules_past_the_budget() {
    let release = record(0, Action::Release, 0);
    for limit in [1, 8] {
        let s = store(limit);
        let mut builder = Validator::builder(s.clone());
        let error = || CompileError::Runtime(HistoryError::Limit(exhausted(limit)));
        assert_eq!(builder.add_rule(prior_edit_rule()).err(), Some(error()));
        assert_eq!(
            TracePolicy::new(s.clone(), [trace_rule()]).err(),
            Some(error())
        );
        assert_eq!(LockPolicy::new(s).err(), Some(error()));

        let mut validator = builder.finish().unwrap();
        assert!(
            validator
                .check(Request::new(release.clone(), ()))
                .unwrap()
                .is_grant()
        );
        assert_eq!(validator.history().len(), 1);
    }
}

#[test]
fn append_ok_each_push_and_bulk_operation_within_its_budget() {
    let s = store(8);
    let read = record(0, Action::Read, 0);
    let mut history = reads(s.clone(), 8);
    assert_eq!(history.try_clone().unwrap().len(), 8);
    for _ in 0..56 {
        history.push(read.clone()).unwrap();
    }
    assert_eq!(history.len(), 64);
    assert_eq!(
        History::from_events(s, std::iter::repeat_n(read, 8))
            .unwrap()
            .len(),
        8
    );
}

#[test]
fn append_err_bulk_operations_past_one_budget() {
    let s = store(8);
    let read = record(0, Action::Read, 0);
    let mut history = reads(s.clone(), 9);
    let bytes = s.history_bytes();
    let revision = history.numeric().revision();
    let marker = history.checkpoint();
    assert_eq!(history.try_clone().err(), Some(limit(8)));
    assert_eq!(
        History::from_events(s.clone(), std::iter::repeat_n(read.clone(), 9)).err(),
        Some(limit(8))
    );
    assert_eq!(history.len(), 9);
    assert!(history.as_slice().iter().all(|e| e == &read));
    assert_eq!(history.numeric().revision(), revision);
    assert_eq!(history.checkpoint(), marker);
    assert_eq!(s.history_bytes(), bytes);

    history.push(read.clone()).unwrap();
    assert_eq!(history.len(), 10);
    assert_eq!(History::from_events(s, [read]).unwrap().len(), 1);
}

#[test]
fn scan_ok_replay_within_the_budget() {
    let read = record(0, Action::Read, 0);
    let release = record(0, Action::Release, 0);
    for (count, budget) in [(64, 1_000), (4097, 1_000_000)] {
        let s = store(budget);
        let edit = record(0, Action::Edit, 0);
        let mut builder = Validator::builder(s.clone());
        builder.add_rule(prior_edit_rule()).unwrap();
        let mut validator = builder.finish().unwrap();
        for _ in 0..count {
            assert!(
                validator
                    .check(Request::new(read.clone(), ()))
                    .unwrap()
                    .is_grant()
            );
        }
        assert_eq!(validator.permits(&release), Ok(false));
        assert!(
            !validator
                .check(Request::new(release.clone(), ()))
                .unwrap()
                .is_grant()
        );
        assert_eq!(validator.history().len(), count);
        assert!(
            validator
                .check(Request::new(edit.clone(), ()))
                .unwrap()
                .is_grant()
        );
        assert_eq!(validator.permits(&release), Ok(true));

        let mut policy = TracePolicy::new(s.clone(), [trace_rule()]).unwrap();
        let mut history = reads(s, count);
        assert_eq!(
            policy.decide(&history, &release),
            Ok(PolicyDecision::Deny {
                failed_precondition: "needs a prior edit".into(),
                allowed_fixes: Vec::new(),
            })
        );
        history.push(edit).unwrap();
        assert_eq!(policy.decide(&history, &release), Ok(PolicyDecision::Grant));
    }
}

#[test]
fn scan_err_replay_past_the_budget() {
    const SMALL: u64 = 4096;
    let s = store(SMALL);
    let read = record(0, Action::Read, 0);
    let release = record(0, Action::Release, 0);
    let mut builder = Validator::builder(s.clone());
    builder.add_rule(prior_edit_rule()).unwrap();
    let mut validator = builder.finish().unwrap();
    // Reads miss the rule head. The first release must replay every read to rule out an edit.
    for _ in 0..=SMALL {
        assert!(
            validator
                .check(Request::new(read.clone(), ()))
                .unwrap()
                .is_grant()
        );
    }
    let marker = validator.checkpoint();
    assert_eq!(validator.permits(&release), Err(limit(SMALL)));
    assert_eq!(
        validator.check(Request::new(release.clone(), ())).err(),
        Some(limit(SMALL))
    );
    assert_eq!(validator.history().len(), 4097);
    assert_eq!(validator.checkpoint(), marker);
    assert!(
        validator
            .check(Request::new(read.clone(), ()))
            .unwrap()
            .is_grant()
    );
    assert_eq!(validator.history().len(), 4098);

    let mut policy = TracePolicy::new(s.clone(), [trace_rule()]).unwrap();
    let history = reads(s, 4097);
    assert_eq!(policy.decide(&history, &release), Err(limit(SMALL)));
    assert_eq!(policy.decide(&history, &read), Ok(PolicyDecision::Grant));
}
