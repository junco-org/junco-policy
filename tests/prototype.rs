mod common;

use common::lock;
use history_semantics::{Decision, Validator};
use history_store::Store;
use history_syntax::{AtomPattern, Comparison, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr};
use junco_core::{CompileError, Request};
use junco_policy::{
    Action,
    fields::{ACTION, PRINCIPAL, RESOURCE},
};
use std::sync::Arc;

fn request<M>(actor: &str, action: Action, path: &str, metadata: M) -> Request<M> {
    Request::new(lock(actor, action, path), metadata)
}

fn same_actor_edit_before_release() -> Rule {
    let principal = TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(PRINCIPAL, Pattern::variable("actor")),
    );
    let action = TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(ACTION, Pattern::constant(Action::Edit)),
    );
    let resource = TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(RESOURCE, Pattern::variable("target")),
    );
    let event = RegexExpr::test(TestExpr::and([principal, action, resource]));
    let tail = RegexExpr::concat([RegexExpr::all(), event]);
    Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, Pattern::variable("actor")),
            (ACTION, Pattern::constant(Action::Release)),
            (RESOURCE, Pattern::variable("target")),
        ]),
        tail,
    )
}

#[test]
fn require_rule_uses_only_committed_pre_candidate_history() {
    let mut builder = Validator::builder(Arc::new(Store::new(3).unwrap()));
    builder.add_rule(same_actor_edit_before_release()).unwrap();
    let mut validator = builder.finish().unwrap();

    let denied = validator
        .check(request("alice", Action::Release, "src/a", 1))
        .unwrap();
    assert!(matches!(denied, Decision::Denied(_)));
    assert!(validator.history().is_empty());

    let edit = validator
        .check(request("alice", Action::Edit, "src/a", 2))
        .unwrap();
    assert!(matches!(edit, Decision::Grant(grant) if grant.metadata == 2));

    let release = validator
        .check(request("alice", Action::Release, "src/a", 3))
        .unwrap();
    assert!(matches!(release, Decision::Grant(grant) if grant.metadata == 3));
    assert_eq!(validator.history().len(), 2);
}

#[test]
fn forbid_rule_denies_duplicate_remove_without_mutating_history() {
    let action = TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(ACTION, Pattern::constant(Action::Remove)),
    );
    let resource = TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(RESOURCE, Pattern::variable("target")),
    );
    let matching_remove = RegexExpr::test(TestExpr::and([action, resource]));
    let tail = RegexExpr::concat([RegexExpr::all(), matching_remove, RegexExpr::all()]);
    let rule = Rule::new(
        RuleMode::Forbid,
        Head::new([
            (PRINCIPAL, Pattern::variable("actor")),
            (ACTION, Pattern::constant(Action::Remove)),
            (RESOURCE, Pattern::variable("target")),
        ]),
        tail,
    );

    let mut builder = Validator::builder(Arc::new(Store::new(3).unwrap()));
    builder.add_rule(rule).unwrap();
    let mut validator = builder.finish().unwrap();

    assert!(
        validator
            .check(request("alice", Action::Remove, "a", ()))
            .unwrap()
            .is_grant()
    );
    let history = validator.history().to_vec();

    let denied = validator
        .check(request("alice", Action::Remove, "a", ()))
        .unwrap();
    assert!(
        matches!(denied, Decision::Denied(denial) if denial.index == 0 && denial.mode == RuleMode::Forbid)
    );
    assert_eq!(validator.history(), history.as_slice());

    assert!(
        validator
            .check(request("alice", Action::Remove, "b", ()))
            .unwrap()
            .is_grant()
    );
}

#[test]
fn complement_is_exact_over_complete_history() {
    let edit = RegexExpr::test(TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new(ACTION, Pattern::constant(Action::Edit)),
    ));
    let contains_edit = RegexExpr::concat([RegexExpr::all(), edit, RegexExpr::all()]);
    let rule = Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, Pattern::variable("actor")),
            (ACTION, Pattern::constant(Action::Release)),
            (RESOURCE, Pattern::variable("target")),
        ]),
        RegexExpr::complement(contains_edit),
    );

    let mut builder = Validator::builder(Arc::new(Store::new(3).unwrap()));
    builder.add_rule(rule).unwrap();
    let mut validator = builder.finish().unwrap();

    assert!(
        validator
            .check(request("alice", Action::Release, "a", ()))
            .unwrap()
            .is_grant()
    );
    assert!(
        validator
            .check(request("bob", Action::Edit, "elsewhere", ()))
            .unwrap()
            .is_grant()
    );
    assert!(matches!(
        validator
            .check(request("alice", Action::Release, "a", ()))
            .unwrap(),
        Decision::Denied(_)
    ));
}

#[test]
fn construction_rejects_unbound_and_cross_field_variables() {
    let store = Arc::new(Store::new(3).unwrap());
    let mut builder = Validator::builder(Arc::clone(&store));
    let missing = builder.add_rule(Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, Pattern::variable("actor")),
            (ACTION, Pattern::constant(Action::Release)),
            (RESOURCE, Pattern::variable("target")),
        ]),
        RegexExpr::test(TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(PRINCIPAL, Pattern::variable("missing")),
        )),
    ));
    assert!(matches!(
        missing,
        Err(CompileError::UnboundVariable { name }) if name == "missing"
    ));

    let mut builder = Validator::builder(store);
    let conflict = builder.add_rule(Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, Pattern::variable("same")),
            (ACTION, Pattern::variable("same")),
            (RESOURCE, Pattern::constant("a")),
        ]),
        RegexExpr::all(),
    ));
    assert!(matches!(
        conflict,
        Err(CompileError::VariableFieldConflict { name }) if name == "same"
    ));

    // Sharing a value type does not let a variable bind on two different fields.
    let mut builder = Validator::builder(Arc::new(Store::new(3).unwrap()));
    let head_conflict = builder.add_rule(Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, Pattern::variable("same")),
            (ACTION, Pattern::constant(Action::Release)),
            (RESOURCE, Pattern::variable("same")),
        ]),
        RegexExpr::all(),
    ));
    assert!(matches!(
        head_conflict,
        Err(CompileError::VariableFieldConflict { name }) if name == "same"
    ));

    let mut builder = Validator::builder(Arc::new(Store::new(3).unwrap()));
    let tail_conflict = builder.add_rule(Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, Pattern::variable("same")),
            (ACTION, Pattern::constant(Action::Release)),
            (RESOURCE, Pattern::constant("bob")),
        ]),
        RegexExpr::test(TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(RESOURCE, Pattern::variable("same")),
        )),
    ));
    assert!(matches!(
        tail_conflict,
        Err(CompileError::UnboundVariable { name }) if name == "same"
    ));
}

#[test]
fn checkpoint_restores_append_only_history() {
    let mut validator = Validator::builder(Arc::new(Store::new(3).unwrap()))
        .finish()
        .unwrap();
    assert!(
        validator
            .check(request("alice", Action::Read, "a", ()))
            .unwrap()
            .is_grant()
    );
    let checkpoint = validator.checkpoint();
    assert!(
        validator
            .check(request("bob", Action::Remove, "b", ()))
            .unwrap()
            .is_grant()
    );
    validator.rollback(checkpoint).unwrap();
    assert_eq!(validator.history(), &[lock("alice", Action::Read, "a")]);
}
