//! Refund rule from `regorus/examples/history/refund.rego`, over named records.
//!
//! authorize{customer_id, account_id}; approve{refund_id, customer_id, approved_amount};
//! refund{refund_id, account_id, amount} plus the witness {customer_id, approved_amount}.

use std::sync::Arc;

use history_semantics::TraceRule;
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Ty,
    Value,
};
use junco_policy::{RulePolicy, RuleSet};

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

/// Refund `(refund, account, amount)` justified by witness `(customer, approved)`.
fn allow(
    history: &[Record],
    refund: &str,
    account: &str,
    amount: i64,
    customer: &str,
    approved: i64,
) -> bool {
    let store = Store::new(&[
        ("action", Ty::Str),
        ("refund_id", Ty::Str),
        ("account_id", Ty::Str),
        ("customer_id", Ty::Str),
        ("approved_amount", Ty::Int),
    ])
    .unwrap();
    let mut log = History::new(Arc::new(store)).unwrap();
    for event in history {
        log.push(event.clone()).unwrap();
    }
    let request = Record::new([
        ("action", Value::str("refund")),
        ("refund_id", Value::str(refund)),
        ("account_id", Value::str(account)),
        ("amount", Value::int(amount)),
        ("customer_id", Value::str(customer)),
        ("approved_amount", Value::int(approved)),
    ]);
    // Coverage is a request-only check; the history language has only == and !=.
    amount <= approved && policy().decide(&log, &request).is_none()
}

#[test]
fn refund_requires_covering_approval_after_authorization() {
    let ok = [authorize("cus", "acc"), approve("r1", "cus", 100)];
    assert!(allow(&ok, "r1", "acc", 100, "cus", 100), "exact cover");
    assert!(allow(&ok, "r1", "acc", 60, "cus", 100), "partial refund");
    assert!(
        !allow(&ok, "r1", "acc", 101, "cus", 100),
        "amount exceeds approval"
    );
    assert!(
        !allow(&ok, "r1", "acc", 101, "cus", 200),
        "forged approved amount"
    );
    assert!(
        !allow(&ok, "r2", "acc", 10, "cus", 100),
        "approval for another refund"
    );
    assert!(
        !allow(&ok, "r1", "other", 10, "cus", 100),
        "account not authorized"
    );
    assert!(!allow(&[], "r1", "acc", 10, "cus", 100), "empty history");
    let swapped = [authorize("acc", "cus"), approve("r1", "cus", 100)];
    assert!(
        !allow(&swapped, "r1", "acc", 10, "cus", 100),
        "customer_id and account_id are distinct fields"
    );
    let shared = [authorize("x", "x"), approve("x", "x", 100)];
    assert!(
        allow(&shared, "x", "x", 10, "x", 100),
        "equal raw ids in distinct fields"
    );
    let late = [approve("r1", "cus", 100), authorize("cus", "acc")];
    assert!(
        !allow(&late, "r1", "acc", 10, "cus", 100),
        "authorized after approval"
    );
    let other = [authorize("eve", "acc"), approve("r1", "cus", 100)];
    assert!(
        !allow(&other, "r1", "acc", 10, "cus", 100),
        "authorized for another customer"
    );
    assert!(
        !allow(&other, "r1", "acc", 10, "eve", 100),
        "forged customer"
    );
    let noise = [
        authorize("cus", "acc"),
        approve("r9", "cus", 5),
        approve("r1", "cus", 50),
        approve("r1", "cus", 100),
    ];
    assert!(
        allow(&noise, "r1", "acc", 80, "cus", 100),
        "witness picks the covering approval"
    );
    assert!(
        !allow(&noise, "r1", "acc", 80, "cus", 50),
        "smaller approval does not cover"
    );
}
