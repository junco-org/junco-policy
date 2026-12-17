#![cfg(feature = "runtime")]

use history_semantics::{Decision, Validator};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr as R, Rule, RuleMode, TestExpr as T,
    Ty, Value,
};
use junco_core::{CompileError, HistoryError, Request};
use std::sync::Arc;

fn text(fields: &[(&str, &str)]) -> Record {
    Record::new(fields.iter().map(|&(f, v)| (f, Value::str(v))))
}
fn atom(field: &str, cmp: Comparison, pattern: Pattern) -> T {
    T::atom(cmp, AtomPattern::new(field, pattern))
}
fn prior(test: T) -> R {
    R::concat([R::all(), R::test(test), R::all()])
}
fn check_rule(
    fields: &[(&str, Ty)],
    rule: Rule,
    history: &[Record],
    candidate: &Record,
) -> Decision<()> {
    let mut builder = Validator::builder(Arc::new(Store::new(fields).unwrap()));
    builder.add_rule(rule).unwrap();
    let mut v = builder.finish().unwrap();
    for r in history {
        assert!(v.check(Request::new(r.clone(), ())).unwrap().is_grant());
    }
    let decision = v.check(Request::new(candidate.clone(), ())).unwrap();
    assert_eq!(
        v.history().len(),
        history.len() + usize::from(decision.is_grant())
    );
    decision
}
fn forbid_send(test: T) -> Rule {
    Rule::new(
        RuleMode::Forbid,
        Head::new([("action", Pattern::constant("send"))]),
        prior(test),
    )
}
const LABELLED: [(&str, Ty); 2] = [("action", Ty::Str), ("label", Ty::Str)];
fn untrusted_read() -> Rule {
    forbid_send(T::and([
        atom("action", Comparison::Eq, Pattern::constant("read")),
        atom("label", Comparison::Eq, Pattern::constant("untrusted")),
    ]))
}
#[test]
fn untrusted_read_blocks_send() {
    let send = text(&[("action", "send"), ("label", "public"), ("to", "bob")]);
    let untrusted = text(&[("action", "read"), ("label", "untrusted"), ("path", "/x")]);
    assert!(matches!(
        check_rule(&LABELLED, untrusted_read(), &[untrusted], &send),
        Decision::Denied(d) if d.index == 0
    ));
    let trusted = text(&[("action", "read"), ("label", "trusted"), ("path", "/x")]);
    assert!(check_rule(&LABELLED, untrusted_read(), &[trusted], &send).is_grant());
}
#[test]
fn a_record_missing_a_declared_field_is_rejected() {
    let store = Arc::new(Store::new(&LABELLED).unwrap());
    let mut builder = Validator::builder(store.clone());
    builder.add_rule(untrusted_read()).unwrap();
    let mut validator = builder.finish().unwrap();
    let partial = text(&[("action", "read"), ("path", "/x")]);
    let missing = HistoryError::MissingField {
        field: "label".into(),
    };
    assert_eq!(validator.permits(&partial), Err(missing.clone()));
    assert_eq!(
        validator.check(Request::new(partial.clone(), ())),
        Err(missing.clone())
    );
    assert!(validator.history().is_empty());
    let mut history = History::new(store).unwrap();
    assert_eq!(history.push(partial), Err(missing));
    assert!(history.is_empty());
}
#[test]
fn disequality_compares_present_labels() {
    let rule = forbid_send(atom("label", Comparison::Neq, Pattern::constant("public")));
    let send = text(&[("action", "send"), ("label", "public")]);
    let public = text(&[("action", "read"), ("label", "public")]);
    assert!(check_rule(&LABELLED, rule.clone(), &[public], &send).is_grant());
    let secret = text(&[("action", "read"), ("label", "secret")]);
    assert!(matches!(
        check_rule(&LABELLED, rule, &[secret], &send),
        Decision::Denied(_)
    ));
}
#[test]
fn head_variable_binds_the_declared_principal() {
    let fields = [("action", Ty::Str), ("principal", Ty::Str)];
    let rule = Rule::new(
        RuleMode::Require,
        Head::new([
            ("action", Pattern::constant("release")),
            ("principal", Pattern::variable("p")),
        ]),
        prior(T::and([
            atom("action", Comparison::Eq, Pattern::constant("edit")),
            atom("principal", Comparison::Eq, Pattern::variable("p")),
        ])),
    );
    let release = text(&[("action", "release"), ("principal", "alice")]);
    assert!(matches!(
        check_rule(&fields, rule.clone(), &[], &release),
        Decision::Denied(_)
    ));
    let mut builder = Validator::builder(Arc::new(Store::new(&fields).unwrap()));
    builder.add_rule(rule).unwrap();
    let mut validator = builder.finish().unwrap();
    assert_eq!(
        validator.check(Request::new(text(&[("action", "release")]), ())),
        Err(HistoryError::MissingField {
            field: "principal".into()
        })
    );
}
#[test]
fn declared_type_rejects_a_wrong_typed_field() {
    let store = Arc::new(Store::new(&[("action", Ty::Str)]).unwrap());
    let mut builder = Validator::builder(store.clone());
    builder
        .add_rule(forbid_send(atom(
            "action",
            Comparison::Eq,
            Pattern::constant("read"),
        )))
        .unwrap();
    let mut history = History::new(store.clone()).unwrap();
    let bad = Record::new([("action", Value::int(1))]);
    let expected = HistoryError::FieldType {
        field: "action".into(),
        expected: Ty::Str,
        found: Ty::Int,
    };
    assert_eq!(history.push(bad.clone()), Err(expected.clone()));
    assert!(history.is_empty());
    let mut validator = builder.finish().unwrap();
    assert_eq!(validator.permits(&bad), Err(expected.clone()));
    assert_eq!(validator.check(Request::new(bad, ())), Err(expected));
    assert!(validator.history().is_empty());
    assert_eq!(store.fields(), [("action".into(), Some(Ty::Str))]);
}
#[test]
fn extra_fields_are_kept_but_not_registered() {
    let store = Arc::new(Store::new(&[("a", Ty::Int), ("b", Ty::Int)]).unwrap());
    let mut history = History::new(store.clone()).unwrap();
    history
        .push(Record::new([
            ("a", Value::int(1)),
            ("b", Value::int(2)),
            ("c", Value::int(3)),
        ]))
        .unwrap();
    assert_eq!(history.as_slice()[0].get("c"), Some(&Value::int(3)));
    history
        .push(Record::new([
            ("a", Value::int(1)),
            ("b", Value::int(2)),
            ("c", Value::str("x")),
        ]))
        .unwrap();
    assert_eq!(
        store.fields(),
        [("a".into(), Some(Ty::Int)), ("b".into(), Some(Ty::Int))]
    );
    assert_eq!(
        history.push(Record::new([
            ("a", Value::int(1)),
            ("a", Value::int(2)),
            ("b", Value::int(3))
        ])),
        Err(HistoryError::DuplicateField { field: "a".into() })
    );
    assert_eq!(history.len(), 2);
}
#[test]
fn rules_typecheck_against_the_declared_type() {
    let fields = [("action", Ty::Str), ("size", Ty::Int)];
    let compile = |rule| {
        Validator::builder(Arc::new(Store::new(&fields).unwrap()))
            .add_rule(rule)
            .err()
    };
    assert_eq!(
        compile(forbid_send(atom(
            "size",
            Comparison::Eq,
            Pattern::constant("big")
        ))),
        Some(CompileError::FieldType {
            field: "size".into(),
            expected: Ty::Int,
            found: Ty::Str
        })
    );
    assert_eq!(
        compile(forbid_send(atom(
            "color",
            Comparison::Eq,
            Pattern::constant("red")
        ))),
        Some(CompileError::FieldCapacity {
            field: "color".into(),
            capacity: 2
        })
    );
    assert_eq!(
        compile(Rule::new(
            RuleMode::Forbid,
            Head::new([("owner", Pattern::variable("o"))]),
            R::all()
        )),
        Some(CompileError::FieldCapacity {
            field: "owner".into(),
            capacity: 2
        })
    );
}
#[test]
fn types_survive_rollback() {
    let mut validator = Validator::builder(Arc::new(Store::new(&[("x", Ty::Int)]).unwrap()))
        .finish()
        .unwrap();
    let empty = validator.checkpoint();
    assert!(
        validator
            .check(Request::new(Record::new([("x", Value::int(1))]), ()))
            .unwrap()
            .is_grant()
    );
    validator.rollback(empty).unwrap();
    let bad = text(&[("x", "s")]);
    assert_eq!(
        validator.permits(&bad),
        Err(HistoryError::FieldType {
            field: "x".into(),
            expected: Ty::Int,
            found: Ty::Str
        })
    );
    assert!(validator.history().is_empty());
}

#[test]
fn a_last_rule_sees_only_recent_events() {
    let fields = [("action", Ty::Str)];
    let at = |action: &str, ts: i64| {
        Record::new([
            ("action", Value::str(action)),
            ("_timestamp", Value::int(ts)),
        ])
    };
    let forbid = forbid_send(atom("action", Comparison::Eq, Pattern::constant("read"))).within(60);
    assert!(matches!(
        check_rule(
            &fields,
            forbid.clone(),
            &[at("read", 100), at("noop", 150)],
            &at("send", 160)
        ),
        Decision::Denied(_)
    ));
    assert!(
        check_rule(
            &fields,
            forbid.clone(),
            &[at("read", 100), at("noop", 150)],
            &at("send", 161)
        )
        .is_grant()
    );
    assert!(
        check_rule(
            &fields,
            forbid.clone(),
            &[at("read", 200), at("noop", 100)],
            &at("send", 205)
        )
        .is_grant()
    );
    assert!(
        check_rule(
            &fields,
            forbid,
            &[at("read", 100)],
            &text(&[("action", "send")])
        )
        .is_grant()
    );

    let require = Rule::new(
        RuleMode::Require,
        Head::new([("action", Pattern::constant("send"))]),
        prior(atom("action", Comparison::Eq, Pattern::constant("read"))),
    )
    .within(60);
    assert!(
        check_rule(
            &fields,
            require.clone(),
            &[at("read", 100)],
            &at("send", 160)
        )
        .is_grant()
    );
    assert!(matches!(
        check_rule(&fields, require, &[at("read", 100)], &at("send", 161)),
        Decision::Denied(_)
    ));
}

fn refund_rule(tail: R) -> Rule {
    Rule::new(
        RuleMode::Require,
        Head::new([
            ("action", Pattern::constant("refund")),
            ("claim", Pattern::variable("c")),
        ]),
        tail,
    )
    .within(3600)
}

fn approved() -> T {
    T::and([
        atom("action", Comparison::Eq, Pattern::constant("approve")),
        atom("claim", Comparison::Eq, Pattern::variable("c")),
    ])
}

fn claim_event(action: &str, claim: &str, ts: i64) -> Record {
    Record::new([
        ("action", Value::str(action)),
        ("claim", Value::str(claim)),
        ("_timestamp", Value::int(ts)),
    ])
}

fn claim_validator(rule: Rule, history: impl IntoIterator<Item = Record>) -> Validator {
    let fields = [("action", Ty::Str), ("claim", Ty::Str)];
    let mut builder = Validator::builder(Arc::new(Store::new(&fields).unwrap()));
    builder.add_rule(rule).unwrap();
    let mut v = builder.finish().unwrap();
    for r in history {
        assert!(v.check(Request::new(r, ())).unwrap().is_grant());
    }
    v
}

#[cfg(feature = "test-util")]
#[test]
fn a_last_rule_folds_only_the_events_of_its_claim() {
    let mut v = claim_validator(
        refund_rule(prior(approved())),
        (0..10_000).map(|i| claim_event("approve", &format!("c{i}"), 100)),
    );
    v.reset_work_events();
    assert_eq!(v.permits(&claim_event("refund", "c0", 200)), Ok(true));
    assert!(v.work_events() <= 4, "folded {} events", v.work_events());
    v.reset_work_events();
    assert_eq!(v.permits(&claim_event("refund", "missing", 200)), Ok(false));
    assert!(v.work_events() <= 2, "folded {} events", v.work_events());
}

#[test]
fn adjacency_is_not_skipped() {
    let rule = refund_rule(R::concat([R::all(), R::test(approved())]));
    let mut v = claim_validator(
        rule,
        [claim_event("approve", "c0", 100), claim_event("approve", "c1", 100)],
    );
    assert_eq!(v.permits(&claim_event("refund", "c0", 200)), Ok(false));
    assert_eq!(v.permits(&claim_event("refund", "c1", 200)), Ok(true));
}
