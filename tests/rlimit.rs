//! Store rlimit boundaries for constructing one rule and matching one rule against one event.

#[path = "common/limit_scenario.rs"]
mod scenario;

use history_semantics::{PolicyDecision, TracePolicy, TraceRule, Validator};
use history_store::{History, Store, StoreLimits};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Ty,
};
use junco_core::{CompileError, HistoryError, Request, limits::LimitError};
use junco_policy::{
    Action, LockPolicy,
    fields::{ACTION, PRINCIPAL, RESOURCE},
};
use scenario::{prior_edit_rule, record};
use std::sync::Arc;

fn store(rlimit: u64) -> Arc<Store> {
    Arc::new(
        Store::with_limits(
            &[(PRINCIPAL, Ty::Int), (ACTION, Ty::Str), (RESOURCE, Ty::Int)],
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

fn read_rule(mode: RuleMode) -> Rule {
    let read = TestExpr::and([
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(PRINCIPAL, Pattern::constant(0)),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(ACTION, Pattern::constant(Action::Read)),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::constant(0)),
        ),
    ]);
    Rule::new(
        mode,
        Head::new([(ACTION, Pattern::constant(Action::Release))]),
        RegexExpr::test(read),
    )
}

fn read_trace_rule(mode: RuleMode, failure: &'static str) -> TraceRule {
    TraceRule::new(read_rule(mode), move |_: &Record| {
        (failure.into(), Vec::new())
    })
}

fn check_grants(validator: &mut Validator, event: Record) -> bool {
    validator.check(Request::new(event, ())).unwrap().is_grant()
}

#[test]
fn compile_ok_four_constructors_per_rule() {
    let s = store(4);
    let release = record(0, Action::Release, 0);
    let mut builder = Validator::builder(s.clone());
    builder.add_rule(prior_edit_rule()).unwrap();
    let mut validator = builder.finish().unwrap();
    assert_eq!(validator.permits(&release), Ok(false));

    let mut policy = TracePolicy::new(s.clone(), [trace_rule(), trace_rule()]).unwrap();
    let empty = History::new(s).unwrap();
    assert_eq!(
        policy.decide(&empty, &release),
        Ok(PolicyDecision::Deny {
            failed_precondition: "needs a prior edit".into(),
            allowed_fixes: Vec::new(),
        })
    );
    LockPolicy::new(store(1_000_000)).unwrap();
}

#[test]
fn compile_err_four_constructors_exceed_three() {
    let s = store(3);
    let mut builder = Validator::builder(s.clone());
    assert_eq!(
        builder.add_rule(prior_edit_rule()).err(),
        Some(CompileError::Runtime(limit(3)))
    );
    assert_eq!(
        TracePolicy::new(s, [trace_rule()]).err(),
        Some(CompileError::Runtime(limit(3)))
    );

    let mut validator = builder.finish().unwrap();
    let release = record(0, Action::Release, 0);
    assert!(check_grants(&mut validator, release.clone()));
    assert_eq!(validator.history(), &[release]);
}

#[test]
fn compile_err_smart_constructors_exceed_one() {
    // Flatten and lower see one regex; graph construction calls connective and from_test.
    assert_eq!(
        Validator::builder(store(1)).add_rule(read_rule(RuleMode::Require)).err(),
        Some(CompileError::Runtime(limit(1)))
    );
    Validator::builder(store(2)).add_rule(read_rule(RuleMode::Require)).unwrap();
}

#[test]
fn compile_err_zero_rejects_a_leaf() {
    let leaf = || {
        Rule::new(
            RuleMode::Forbid,
            Head::new([(ACTION, Pattern::constant(Action::Release))]),
            RegexExpr::epsilon(),
        )
    };
    let zero = store(0);
    let mut builder = Validator::builder(zero.clone());
    assert_eq!(
        builder.add_rule(leaf()).err(),
        Some(CompileError::Runtime(limit(0)))
    );
    assert_eq!(
        LockPolicy::new(zero).err(),
        Some(CompileError::Runtime(limit(0)))
    );
    Validator::builder(store(1)).add_rule(leaf()).unwrap();

    let mut validator = builder.finish().unwrap();
    let release = record(0, Action::Release, 0);
    assert!(check_grants(&mut validator, release.clone()));
    assert_eq!(validator.history(), &[release]);
}

#[test]
fn match_ok_long_replay_resets_for_each_event() {
    const READS: usize = 4_097;
    let s = store(64);
    let read = record(0, Action::Read, 0);
    let edit = record(0, Action::Edit, 0);
    let release = record(0, Action::Release, 0);
    let mut builder = Validator::builder(s.clone());
    builder.add_rule(prior_edit_rule()).unwrap();
    let mut validator = builder.finish().unwrap();
    for _ in 0..READS {
        assert!(check_grants(&mut validator, read.clone()));
    }
    assert_eq!(validator.permits(&release), Ok(false));
    assert!(!check_grants(&mut validator, release.clone()));
    assert_eq!(validator.history().len(), READS);
    assert!(check_grants(&mut validator, edit.clone()));
    assert!(check_grants(&mut validator, release.clone()));

    let mut policy = TracePolicy::new(s.clone(), [trace_rule()]).unwrap();
    let mut history = reads(s, READS);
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

#[test]
fn match_ok_limit_at_match_cost_never_exhausts() {
    // Three atomic tests give a static cost of six credits.
    let read = record(0, Action::Read, 0);
    let release = record(0, Action::Release, 0);
    let mut builder = Validator::builder(store(6));
    builder.add_rule(read_rule(RuleMode::Require)).unwrap();
    let mut validator = builder.finish().unwrap();
    assert!(check_grants(&mut validator, read.clone()));
    assert_eq!(validator.permits(&release), Ok(true));
    assert!(check_grants(&mut validator, read));
    assert_eq!(validator.permits(&release), Ok(false));
}

#[test]
fn match_ok_cached_successors_only_pay_for_predicates() {
    let s = store(3);
    let mut policy = TracePolicy::new(
        s.clone(),
        [
            read_trace_rule(RuleMode::Require, "needs a read"),
            read_trace_rule(RuleMode::Forbid, "forbids a read"),
        ],
    )
    .unwrap();
    let history = reads(s, 1);
    let release = record(0, Action::Release, 0);
    assert_eq!(
        policy.decide(&history, &release),
        Ok(PolicyDecision::Deny {
            failed_precondition: "forbids a read".into(),
            allowed_fixes: Vec::new(),
        })
    );
}

#[test]
fn match_err_cache_key_exceeds_one_event_budget() {
    let s = store(2);
    let read = record(0, Action::Read, 0);
    let release = record(0, Action::Release, 0);
    let mut builder = Validator::builder(s.clone());
    builder.add_rule(read_rule(RuleMode::Require)).unwrap();
    let mut validator = builder.finish().unwrap();
    assert!(check_grants(&mut validator, read.clone()));

    let marker = validator.checkpoint();
    assert_eq!(validator.permits(&release), Err(limit(2)));
    assert_eq!(
        validator.check(Request::new(release.clone(), ())).err(),
        Some(limit(2))
    );
    assert_eq!(validator.checkpoint(), marker);
    assert_eq!(validator.history(), std::slice::from_ref(&read));

    let require = read_trace_rule(RuleMode::Require, "needs a read");
    let mut policy = TracePolicy::new(s.clone(), [require]).unwrap();
    let history = reads(s, 1);
    assert_eq!(policy.decide(&history, &release), Err(limit(2)));
    assert_eq!(policy.decide(&history, &read), Ok(PolicyDecision::Grant));
    assert!(check_grants(&mut validator, read));
    assert_eq!(validator.history().len(), 2);
}
