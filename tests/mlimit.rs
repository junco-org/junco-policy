//! Positive and negative cases for both halves of a store's memory limit.

#[path = "common/limit_scenario.rs"]
mod scenario;

use history_semantics::Validator;
use history_store::{History, Store, StoreLimits, graph::GRAPH_ARENA_BYTES};
use history_syntax::{Record, Rule, Ty, Value};
use junco_core::{
    CompileError, HistoryError, Request,
    limits::{LimitError, Limits},
};
use junco_policy::{
    Action, JuncoParser, LockEvent,
    fields::{ACTION, PRINCIPAL, RESOURCE},
};
use scenario::{prior_edit_rule, record};
use std::sync::Arc;

const LOCK: [(&str, Ty); 3] = [(PRINCIPAL, Ty::Int), (ACTION, Ty::Str), (RESOURCE, Ty::Int)];
const PROBE: [(&str, Ty); 1] = [("value", Ty::Str)];

fn limited(fields: &[(&str, Ty)], mlimit: usize) -> Arc<Store> {
    Arc::new(
        Store::with_limits(
            fields,
            StoreLimits {
                mlimit: Some(mlimit),
                rlimit: None,
            },
        )
        .unwrap(),
    )
}

fn interned_bytes(value: &Value) -> usize {
    value.to_bytes().len() + 24
}

// The interner is process-wide per arity; each test must be first to use its prefix.
fn unique(prefix: &str, i: usize) -> Record {
    Record::new([("value", Value::str(format!("{prefix}-{i:03}")))])
}

/// Names no field, so it also serves the one-field probe store.
fn any_rule() -> Rule {
    JuncoParser::from_str::<LockEvent<i64, i64>>("require (_, _, _) => any")
        .unwrap()
        .remove(0)
}

fn over(usage: usize, limit: usize) -> HistoryError {
    HistoryError::Limit(LimitError::MemoryLimitExceeded {
        usage: usage as u64,
        limit: limit as u64,
    })
}

#[test]
fn history_ok_growth_past_the_budget_never_fails() {
    let budget = 32 * 1024;
    let store = limited(&LOCK, 2 * budget);
    let mut history = History::new(store.clone()).unwrap();
    let read = |i: usize| record((i % 17) as i64, Action::Read, 0);
    history.push(read(0)).unwrap();
    let row_bytes = store.history_bytes();
    for i in 1..1000 {
        history.push(read(i)).unwrap();
        assert_eq!(store.history_bytes(), row_bytes * history.len());
        assert!(store.history_bytes() <= budget);
    }
    assert!(history.len() < 1000);
    assert!(history.len() >= (budget * 3 / 4) / row_bytes);
    for (i, event) in (1000 - history.len()..1000).zip(history.as_slice()) {
        assert_eq!(event, &read(i));
    }
    let sibling = history.try_clone().unwrap();
    let sibling_bytes = sibling.len() * row_bytes;
    assert_eq!(store.history_bytes(), 2 * sibling_bytes);
    let sibling_last = sibling.as_slice().last().unwrap().clone();
    history.push(read(0)).unwrap();
    assert_eq!(
        store.history_bytes(),
        sibling_bytes + history.len() * row_bytes
    );
    assert_eq!(sibling.as_slice().last(), Some(&sibling_last));
    history.truncate(0).unwrap();
    assert_eq!(store.history_bytes(), sibling_bytes);
    drop((history, sibling));
    assert_eq!(store.history_bytes(), 0);

    let control = Arc::new(Store::new(&LOCK).unwrap());
    let mut history = History::new(control.clone()).unwrap();
    for i in 0..1000 {
        history.push(read(i)).unwrap();
    }
    assert_eq!(history.len(), 1000);
    assert_eq!(control.history_bytes(), 1000 * row_bytes);
}

#[test]
fn history_err_rollback_to_an_evicted_checkpoint() {
    let budget = 32 * 1024;
    let store = limited(&LOCK, 2 * budget);
    let mut history = History::new(store.clone()).unwrap();
    let read = |i: usize| record((i % 17) as i64, Action::Read, 0);
    history.push(read(0)).unwrap();
    let row_bytes = store.history_bytes();
    for i in 1..10 {
        history.push(read(i)).unwrap();
    }
    let early = history.checkpoint();
    for i in 10..1000 {
        history.push(read(i)).unwrap();
    }
    let snapshot = |h: &History| {
        (
            h.len(),
            store.history_bytes(),
            h.numeric().revision(),
            h.as_slice().last().cloned(),
        )
    };
    let before = snapshot(&history);
    assert_eq!(
        history.rollback(early),
        Err(HistoryError::CheckpointEvicted)
    );
    assert_eq!(snapshot(&history), before);
    // The marker immediately before a pressure-triggering append is still reachable.
    for i in 1000.. {
        let last = history.checkpoint();
        let old_len = history.len();
        history.push(read(i)).unwrap();
        if history.len() <= old_len {
            let retained = history.len();
            history.rollback(last).unwrap();
            assert_eq!(history.len(), retained - 1);
            assert_eq!(history.as_slice().last(), Some(&read(i - 1)));
            break;
        }
        assert!(i < 1000 + budget / row_bytes);
    }
}

#[test]
fn history_ok_validator_grants_keep_flowing_past_the_budget() {
    let memory = 2 * history_store::graph::GRAPH_ARENA_BYTES + 64 * 1024;
    let store = Arc::new(
        Store::with_limits(
            &LOCK,
            StoreLimits {
                mlimit: Some(memory),
                rlimit: None,
            },
        )
        .unwrap(),
    );
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(prior_edit_rule()).unwrap();
    let mut validator = builder.finish().unwrap();
    assert!(
        validator
            .check(Request::new(record(0, Action::Edit, 0), ()))
            .unwrap()
            .is_grant()
    );
    let release = record(0, Action::Release, 0);
    assert!(validator.permits(&release).unwrap());
    let marker = validator.checkpoint();
    let read = record(0, Action::Read, 0);
    let count = memory / 2 / store.history_bytes() + 2;
    for _ in 0..count {
        assert!(
            validator
                .check(Request::new(read.clone(), ()))
                .unwrap()
                .is_grant()
        );
        assert!(store.history_bytes() <= memory - memory / 2);
    }
    assert_eq!(
        validator.rollback(marker),
        Err(HistoryError::CheckpointEvicted)
    );
    assert!(!validator.permits(&release).unwrap());
    drop(validator);
    assert_eq!(store.history_bytes(), 0);
}

#[test]
fn history_err_failed_append_does_not_evict() {
    struct RejectMemory;
    impl Limits for RejectMemory {
        fn checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
            Ok(())
        }
        fn enforce_memory(&mut self) -> Result<(), LimitError> {
            Err(LimitError::MemoryLimitExceeded { usage: 1, limit: 0 })
        }
    }

    let store = Arc::new(
        Store::with_limits(
            &LOCK,
            StoreLimits {
                mlimit: Some(600),
                rlimit: None,
            },
        )
        .unwrap(),
    );
    let read = record(0, Action::Read, 0);
    let mut history = History::from_events(store.clone(), [read.clone()]).unwrap();
    let bytes = store.history_bytes();
    assert!(bytes <= 300 && bytes * 2 > 300);
    let revision = history.numeric().revision();
    let marker = history.checkpoint();
    let failed = history.push_with(
        read.clone(),
        &mut RejectMemory,
        &mut junco_core::observation::ObservationWorld,
    );
    assert!(matches!(failed, Err(HistoryError::Limit(_))));
    assert_eq!(history.as_slice(), &[read]);
    assert_eq!(history.numeric().revision(), revision);
    assert_eq!(history.checkpoint(), marker);
    assert_eq!(store.history_bytes(), bytes);
}

#[test]
fn history_ok_oversized_row_is_retained() {
    let charge = Value::int(0).to_bytes().len() + 24;
    let store = limited(&[("x", Ty::Int)], 4 * charge);
    let row = Record::new([("x", Value::int(0))]);
    let history = History::from_events(store.clone(), [row.clone(), row.clone()]).unwrap();
    assert_eq!(history.as_slice(), &[row]);
    assert!(store.history_bytes() > 2 * charge);
    drop(history);
    assert_eq!(store.history_bytes(), 0);
}

#[test]
fn interner_ok_values_within_the_graph_budget() {
    let charge = interned_bytes(&Value::str("mlimit-fits-000"));
    let n = 8;
    let store = limited(&PROBE, 2 * n * charge);
    let mut validator = Validator::builder(store.clone()).finish().unwrap();
    for i in 0..n {
        assert_eq!(validator.permits(&unique("mlimit-fits", i)), Ok(true));
        assert_eq!(store.graph_bytes(), (i + 1) * charge);
    }
    assert_eq!(validator.permits(&unique("mlimit-fits", 0)), Ok(true));
    assert_eq!(store.graph_bytes(), n * charge);
    assert_eq!(store.history_bytes(), 0);
}

#[test]
fn interner_err_values_past_the_graph_budget() {
    let charge = interned_bytes(&Value::str("mlimit-full-000"));
    let n = 8;
    let store = limited(&PROBE, 2 * n * charge);
    let mut validator = Validator::builder(store.clone()).finish().unwrap();
    for i in 0..n {
        assert_eq!(validator.permits(&unique("mlimit-full", i)), Ok(true));
    }
    let error = over((n + 1) * charge, n * charge);
    assert_eq!(
        validator.permits(&unique("mlimit-full", n)),
        Err(error.clone())
    );
    assert_eq!(store.graph_bytes(), n * charge);
    assert_eq!(validator.permits(&unique("mlimit-full", 0)), Ok(true));
    assert!(
        validator
            .check(Request::new(unique("mlimit-full", 1), ()))
            .unwrap()
            .is_grant()
    );
    assert_eq!(validator.history().len(), 1);
    assert_eq!(
        validator
            .check(Request::new(unique("mlimit-full", n), ()))
            .err(),
        Some(error)
    );
    assert_eq!(validator.history().len(), 1);
    assert_eq!(store.graph_bytes(), n * charge);
}

#[test]
fn arena_ok_one_rule_fits_the_graph_budget() {
    let charge = interned_bytes(&Value::str("mlimit-arena-000"));
    let store = limited(&PROBE, 2 * (GRAPH_ARENA_BYTES + charge));
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(any_rule()).unwrap();
    assert_eq!(store.graph_bytes(), GRAPH_ARENA_BYTES);
    let mut validator = builder.finish().unwrap();
    assert!(
        validator
            .check(Request::new(unique("mlimit-arena", 0), ()))
            .unwrap()
            .is_grant()
    );
    drop(validator);
    assert_eq!(store.graph_bytes(), charge);
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(any_rule()).unwrap();
    assert_eq!(store.graph_bytes(), GRAPH_ARENA_BYTES + charge);
}

#[test]
fn arena_err_rules_past_the_graph_budget() {
    let store = limited(&PROBE, 2 * GRAPH_ARENA_BYTES);
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(any_rule()).unwrap();
    assert_eq!(
        builder.add_rule(any_rule()).err(),
        Some(CompileError::Runtime(over(
            2 * GRAPH_ARENA_BYTES,
            GRAPH_ARENA_BYTES
        )))
    );
    assert_eq!(store.graph_bytes(), GRAPH_ARENA_BYTES);
    builder.finish().unwrap();

    let store = limited(&PROBE, GRAPH_ARENA_BYTES);
    assert_eq!(
        Validator::builder(store.clone()).add_rule(any_rule()).err(),
        Some(CompileError::Runtime(over(
            GRAPH_ARENA_BYTES,
            GRAPH_ARENA_BYTES / 2
        )))
    );
    assert_eq!(store.graph_bytes(), 0);
}

#[test]
fn shared_err_rules_and_values_past_the_graph_budget() {
    let charge = interned_bytes(&Value::str("mlimit-shared-000"));
    let budget = GRAPH_ARENA_BYTES + 2 * charge;
    let store = limited(&PROBE, 2 * budget);
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(any_rule()).unwrap();
    let mut validator = builder.finish().unwrap();
    assert_eq!(store.graph_bytes(), GRAPH_ARENA_BYTES);
    let request = |i| Request::new(unique("mlimit-shared", i), ());
    for i in 0..2 {
        assert!(validator.check(request(i)).unwrap().is_grant());
    }
    assert_eq!(store.graph_bytes(), budget);
    assert_eq!(
        validator.check(request(2)).err(),
        Some(over(budget + charge, budget))
    );
    assert_eq!(store.graph_bytes(), budget);
    assert_eq!(validator.history().len(), 2);
    assert!(validator.check(request(0)).unwrap().is_grant());
    assert_eq!(validator.history().len(), 3);
    drop(validator);
    assert_eq!(store.graph_bytes(), 2 * charge);
}
