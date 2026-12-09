//! Refund approval: a refund needs a prior covering approval for an account authorized
//! for the approving customer before that approval (the rule from `tests/refund.rs`).
//!
//! Each history holds deterministic noise (authorizations and approvals for other
//! customers, accounts and refunds) plus one matching authorize/approve pair placed early
//! or late. Only the decision of one refund candidate against the unchanged history is
//! timed, with the policy retained across iterations. History construction, rule
//! compilation and the request-only coverage check (`amount <= approved_amount`) are untimed.

use std::hint::black_box;
use std::sync::Arc;
use std::time::Duration;

use criterion::{
    BenchmarkId, Criterion, PlottingBackend, SamplingMode, criterion_group, criterion_main,
};
use history_semantics::TraceRule;
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{RulePolicy, RuleSet};

const LENGTHS: [usize; 3] = [1025, 16385, 65537];

fn test(fields: &[(&str, Pattern)]) -> RegexExpr {
    RegexExpr::test(TestExpr::and(fields.iter().map(|(field, pattern)| {
        TestExpr::atom(Comparison::Eq, AtomPattern::new(*field, pattern.clone()))
    })))
}

fn policy() -> RulePolicy {
    let var = Pattern::variable;
    let rule = Rule::new(
        RuleMode::Require,
        Head::new([
            ("action", Pattern::constant("refund")),
            ("refund_id", var("r")),
            ("account_id", var("acc")),
            ("customer_id", var("c")),
            ("approved_amount", var("a")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            test(&[
                ("action", Pattern::constant("authorize")),
                ("customer_id", var("c")),
                ("account_id", var("acc")),
            ]),
            RegexExpr::all(),
            test(&[
                ("action", Pattern::constant("approve")),
                ("refund_id", var("r")),
                ("customer_id", var("c")),
                ("approved_amount", var("a")),
            ]),
            RegexExpr::all(),
        ]),
    );
    RulePolicy::new().rule(RuleSet::new(vec![TraceRule::new(rule, |event| {
        (
            format!("{event} has no covering prior approval"),
            Vec::new(),
        )
    })]))
}

fn authorize(customer: &str, account: &str) -> Record {
    Record::new([
        ("action", Value::str("authorize")),
        ("customer_id", Value::str(customer)),
        ("account_id", Value::str(account)),
        ("refund_id", Value::str("")),
        ("approved_amount", Value::int(0)),
    ])
}

fn approve(refund: &str, customer: &str, amount: i64) -> Record {
    Record::new([
        ("action", Value::str("approve")),
        ("refund_id", Value::str(refund)),
        ("customer_id", Value::str(customer)),
        ("approved_amount", Value::int(amount)),
        ("account_id", Value::str("")),
    ])
}

fn refund(customer: &str, amount: i64) -> Record {
    Record::new([
        ("action", Value::str("refund")),
        ("refund_id", Value::str("r")),
        ("account_id", Value::str("acc")),
        ("amount", Value::int(amount)),
        ("customer_id", Value::str(customer)),
        ("approved_amount", Value::int(100)),
    ])
}

/// `length` events: noise, with the matching pair at `at` (authorize, approve).
fn history(length: usize, at: usize) -> History {
    let events = (0..length).map(|index| {
        if index == at {
            return authorize("cus", "acc");
        }
        if index == at + 1 {
            return approve("r", "cus", 100);
        }
        let id = format!("{}", index % 97);
        if index % 2 == 0 {
            authorize(&format!("c{id}"), &format!("a{id}"))
        } else {
            approve(&format!("r{id}"), &format!("c{id}"), 100)
        }
    });
    History::from_events(Arc::new(Store::new(&[("action", junco_policy::Ty::Str), ("refund_id", junco_policy::Ty::Str), ("account_id", junco_policy::Ty::Str), ("customer_id", junco_policy::Ty::Str), ("approved_amount", junco_policy::Ty::Int)]).expect("store")), events).expect("history")
}

fn allow(policy: &RulePolicy, history: &History, candidate: &Record) -> bool {
    policy.decide(history, candidate).is_none()
}

fn refund_approval(criterion: &mut Criterion) {
    let policy = policy();
    let mut group = criterion.benchmark_group("refund_approval");
    group.sampling_mode(SamplingMode::Flat);
    group.sample_size(10);
    group.warm_up_time(Duration::from_millis(300));
    group.measurement_time(Duration::from_secs(1));
    for length in LENGTHS {
        for (place, at) in [("early", 0), ("late", length - 2)] {
            let history = history(length, at);
            // Granted: witness names the real approval. Denied: forged customer.
            for (case, candidate, expected) in [
                ("grant", refund("cus", 60), true),
                ("deny_forged_customer", refund("eve", 60), false),
            ] {
                assert_eq!(allow(&policy, &history, &candidate), expected, "{case}");
                group.bench_with_input(
                    BenchmarkId::new(format!("{place}/{case}"), length),
                    &candidate,
                    |bencher, candidate| {
                        bencher.iter(|| black_box(allow(&policy, &history, black_box(candidate))))
                    },
                );
            }
        }
    }
    group.finish();
}

criterion_group! {
    name = benches;
    config = Criterion::default().plotting_backend(PlottingBackend::Plotters);
    targets = refund_approval
}
criterion_main!(benches);
