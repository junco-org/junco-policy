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

#[test]
fn graph_reservations_compete_and_return_on_drop() {
    use history_store::graph::GRAPH_ARENA_BYTES;
    use history_syntax::{Head, Pattern, RegexExpr, Rule, RuleMode};

    let rule = || {
        Rule::new(
            RuleMode::Require,
            Head::new([] as [(&str, Pattern); 0]),
            RegexExpr::all(),
        )
    };
    let store = Arc::new(
        Store::with_limits(
            1,
            StoreLimits {
                mlimit: Some(2 * GRAPH_ARENA_BYTES),
                rlimit: None,
            },
        )
        .unwrap(),
    );
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(rule()).unwrap();
    assert_eq!(store.graph_bytes(), GRAPH_ARENA_BYTES);
    assert_eq!(
        builder.add_rule(rule()).err(),
        Some(CompileError::Runtime(HistoryError::Limit(
            LimitError::MemoryLimitExceeded {
                usage: 2 * GRAPH_ARENA_BYTES as u64,
                limit: GRAPH_ARENA_BYTES as u64,
            }
        )))
    );
    assert_eq!(store.graph_bytes(), GRAPH_ARENA_BYTES);
    drop(builder);
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(rule()).unwrap();
    drop(builder.finish().unwrap());
    assert_eq!(store.graph_bytes(), 0);
}

#[test]
fn history_pressure_sheds_oldest_records_and_preserves_absolute_checkpoints() {
    let budget = 32 * 1024;
    let store = Arc::new(
        Store::with_limits(
            3,
            StoreLimits {
                mlimit: Some(2 * budget),
                rlimit: None,
            },
        )
        .unwrap(),
    );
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
        assert_eq!(store.history_bytes(), row_bytes * history.len());
        assert!(store.history_bytes() <= budget);
    }
    assert!(history.len() >= (budget * 3 / 4) / row_bytes);
    assert_eq!(
        history.rollback(early),
        Err(HistoryError::CheckpointEvicted)
    );
    for (i, event) in (1000 - history.len()..1000).zip(history.as_slice()) {
        assert_eq!(event, &read(i));
    }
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
}

#[test]
fn eviction_invalidates_a_warm_rule_cursor() {
    let memory = 2 * history_store::graph::GRAPH_ARENA_BYTES + 64 * 1024;
    let store = Arc::new(
        Store::with_limits(
            3,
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
fn failed_append_under_pressure_does_not_evict() {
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
            3,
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
fn oversized_row_is_retained_even_when_it_cannot_fit() {
    let store = Arc::new(
        Store::with_limits(
            1,
            StoreLimits {
                mlimit: Some(1),
                rlimit: None,
            },
        )
        .unwrap(),
    );
    let empty = history_syntax::Record::new([] as [(&str, history_syntax::Value); 0]);
    let history = History::from_events(store.clone(), [empty.clone(), empty.clone()]).unwrap();
    assert_eq!(history.as_slice(), &[empty]);
    assert!(store.history_bytes() > 1);
    drop(history);
    assert_eq!(store.history_bytes(), 0);
}
