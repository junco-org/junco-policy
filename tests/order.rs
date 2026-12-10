//! Integer order in rule tails: `>` and its derived `<`, `>=`, `<=` against a head-bound amount.

use std::sync::Arc;

use history_store::{History, Store};
use history_syntax::{Record, Ty, Value};
use junco_core::HistoryError;
use junco_policy::{Junco, JuncoParser, RulePolicy};

#[derive(Junco)]
#[allow(dead_code, reason = "only the record schema is used")]
enum Kind {
    Deposit,
    Withdraw,
}

#[derive(Junco)]
#[allow(dead_code, reason = "only the record schema is used")]
struct Transfer {
    action: Kind,
    amount: i64,
}

/// A withdrawal needs an earlier larger deposit and no earlier smaller withdrawal.
const POLICY: &str = "
require (withdraw, a) => any, [action == deposit && amount > a], any
forbid (withdraw, a) => any, [action == withdraw && amount < a], any
";

/// The same policy with the bounds included: an equal deposit suffices, an equal withdrawal denies.
const INCLUSIVE: &str = "
require (withdraw, a) => any, [action == deposit && amount >= a], any
forbid (withdraw, a) => any, [action == withdraw && amount <= a], any
";

fn transfer(action: &str, amount: i64) -> Record {
    Record::new([
        ("action", Value::str(action)),
        ("amount", Value::int(amount)),
    ])
}

fn log(history: &[Record]) -> History {
    let store = Store::new(&[("action", Ty::Str), ("amount", Ty::Int)]).unwrap();
    let mut log = History::new(Arc::new(store)).unwrap();
    for event in history {
        log.push(event.clone()).unwrap();
    }
    log
}

fn allowed(policy: &str, history: &[Record], amount: i64) -> bool {
    let rules = JuncoParser::from_str::<Transfer>(policy).unwrap();
    let policy = RulePolicy::new().rule(rules);
    policy
        .decide(&log(history), &transfer("withdraw", amount))
        .is_none()
}

#[test]
fn withdrawals_compare_amounts() {
    let deposit = transfer("deposit", 100);
    assert!(allowed(POLICY, std::slice::from_ref(&deposit), 50));
    assert!(!allowed(POLICY, std::slice::from_ref(&deposit), 100));
    let both = [deposit, transfer("withdraw", 30)];
    assert!(!allowed(POLICY, &both, 50));
    assert!(allowed(POLICY, &both, 20));
    let negative = [transfer("deposit", -5)];
    assert!(allowed(POLICY, &negative, -10));
    assert!(!allowed(POLICY, &negative, -5));
}

#[test]
fn inclusive_bounds_admit_equality() {
    let deposit = transfer("deposit", 100);
    assert!(allowed(INCLUSIVE, std::slice::from_ref(&deposit), 100));
    assert!(!allowed(INCLUSIVE, std::slice::from_ref(&deposit), 101));
    let both = [deposit, transfer("withdraw", 30)];
    assert!(!allowed(INCLUSIVE, &both, 30));
    assert!(allowed(INCLUSIVE, &both, 29));
    assert!(!allowed(INCLUSIVE, &both, 31));
}

#[test]
fn minimum_integer_is_rejected() {
    let mut history = log(&[]);
    assert_eq!(
        history.push(transfer("deposit", i64::MIN)),
        Err(HistoryError::IdExhausted { domain: "integer" })
    );
}
