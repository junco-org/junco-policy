//! Record semantics of rules and policies, independent of store coordinates and byte codes.

use crate::errors::HistoryError;
use history_syntax::spec::records::*;
use history_syntax::{Comparison, Record, Rule, RuleMode, Ty};
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// Operational resource failures, never malformed input, ownership errors or invariant failures.
pub open spec fn resource_error(error: crate::errors::HistoryError) -> bool {
    matches!(error, crate::errors::HistoryError::GraphBudget { .. }
        | crate::errors::HistoryError::GraphIndex
        | crate::errors::HistoryError::AllocationFailed
        | crate::errors::HistoryError::ArenaExhausted
        | crate::errors::HistoryError::IdExhausted { .. }
        | crate::errors::HistoryError::RevisionExhausted
        | crate::errors::HistoryError::Limit(_))
}

pub open spec fn input_error(error: HistoryError) -> bool {
    matches!(error, HistoryError::FieldType { .. } | HistoryError::MissingField { .. }
        | HistoryError::DuplicateField { .. })
}

/// The variable name of a head or atom pattern, if it is a variable.
pub open spec fn pattern_name(pattern: PatternView) -> Option<Seq<char>> {
    match pattern { PatternView::Constant(_) => None, PatternView::Variable(name) => Some(name) }
}

/// Two patterns do not share a variable name.
pub open spec fn distinct_names(left: PatternView, right: PatternView) -> bool {
    match (pattern_name(left), pattern_name(right)) {
        (Some(a), Some(b)) => a != b,
        _ => true,
    }
}

/// A head cannot mention a field twice or bind the same name at different fields.
pub open spec fn head_scoped(head: HeadView) -> bool {
    forall|i: int, j: int| 0 <= i < j < head.len() ==>
        (#[trigger] head[i]).0 != (#[trigger] head[j]).0 && distinct_names(head[i].1, head[j].1)
}

pub open spec fn occurrence_names<T>(rows: Seq<(FieldView,T)>) -> Seq<FieldView> {
    rows.map_values(|row: (FieldView,T)| row.0)
}

/// First-match lookup is deterministic even for an ill-scoped head.
pub open spec fn head_pattern(head: HeadView, f: FieldView) -> Option<PatternView> {
    match occurrence_names(head).index_of_first(f) {
        Some(i) => Some(head[i].1), None => None,
    }
}

pub open spec fn head_pattern_matches(pattern: PatternView, actual: ValueView) -> bool {
    match pattern {
        PatternView::Constant(expected) => actual == expected,
        PatternView::Variable(_) => true,
    }
}

/// Only mentioned fields constrain the candidate; even a variable requires a present value.
pub open spec fn head_matches(head: HeadView, candidate: RecordView) -> bool {
    forall|i: int| 0 <= i < head.len() ==> candidate.contains_key((#[trigger] head[i]).0)
        && head_pattern_matches(head[i].1, candidate[head[i].0])
}

/// Variable substitution is field-local and never yields an absent value.
pub open spec fn resolve_pattern(
    pattern: PatternView, head: HeadView, f: FieldView, candidate: RecordView,
) -> Option<ValueView> {
    match pattern {
        PatternView::Constant(value) => Some(value),
        PatternView::Variable(name) => if head_pattern(head, f) == Some(PatternView::Variable(name))
            && candidate.contains_key(f) { Some(candidate[f]) } else { None },
    }
}

pub open spec fn pattern_scoped(pattern: PatternView, head: HeadView, f: FieldView) -> bool {
    match pattern {
        PatternView::Constant(_) => true,
        PatternView::Variable(name) => head_pattern(head, f) == Some(PatternView::Variable(name)),
    }
}

pub open spec fn atom_scoped(atom: AtomView, head: HeadView) -> bool {
    pattern_scoped(atom.pattern, head, atom.field)
}

pub open spec fn test_scoped(test: TestView, head: HeadView) -> bool
    decreases test,
{
    match test {
        TestView::True | TestView::False => true,
        TestView::Atom { pattern, .. } => atom_scoped(pattern, head),
        // Separate bindings keep conditional expressions out of the quantified index triggers.
        TestView::And(children) =>
            forall|i: int| 0 <= i < children.len() ==> test_scoped(#[trigger] children[i], head),
        TestView::Or(children) =>
            forall|i: int| 0 <= i < children.len() ==> test_scoped(#[trigger] children[i], head),
        TestView::Not(child) => test_scoped(*child, head),
    }
}

/// Every variable in the tail is bound by the head at the same field.
pub open spec fn regex_scoped(regex: RegexView, head: HeadView) -> bool
    decreases regex,
{
    match regex {
        RegexView::Empty | RegexView::All | RegexView::Epsilon => true,
        RegexView::Test(test) => test_scoped(test, head),
        RegexView::Union(children) =>
            forall|i: int| 0 <= i < children.len() ==> regex_scoped(#[trigger] children[i], head),
        RegexView::Concat(children) =>
            forall|i: int| 0 <= i < children.len() ==> regex_scoped(#[trigger] children[i], head),
        RegexView::Intersect(children) =>
            forall|i: int| 0 <= i < children.len() ==> regex_scoped(#[trigger] children[i], head),
        RegexView::Star(child) | RegexView::Not(child) => regex_scoped(*child, head),
    }
}

/// Integer order on record values; any other pair is unordered.
pub open spec fn value_gt(a: ValueView, b: ValueView) -> bool {
    a matches ValueView::Int(x) && b matches ValueView::Int(y) && x > y
}

/// An atom comparison against a resolved operand; an unresolved operand is false.
pub open spec fn comparison_sem(comparison: Comparison, actual: ValueView, expected: Option<ValueView>) -> bool {
    match expected {
        None => false,
        Some(value) => match comparison {
            Comparison::Eq => actual == value,
            Comparison::Neq => actual != value,
            Comparison::Gt => value_gt(actual, value),
        },
    }
}

/// Missing fields satisfy neither equality nor inequality.
pub open spec fn atom_sem(
    comparison: Comparison, atom: AtomView, head: HeadView,
    candidate: RecordView, event: RecordView,
) -> bool {
    event.contains_key(atom.field) && comparison_sem(comparison, event[atom.field],
        resolve_pattern(atom.pattern, head, atom.field, candidate))
}

/// Boolean combinations of field tests over one history record.
pub open spec fn test_sem(
    test: TestView, head: HeadView, candidate: RecordView, event: RecordView,
) -> bool
    decreases test,
{
    match test {
        TestView::True => true,
        TestView::False => false,
        TestView::Atom { comparison, pattern } => atom_sem(comparison, pattern, head, candidate, event),
        TestView::And(children) => forall|i: int| 0 <= i < children.len() ==>
            test_sem(children[i], head, candidate, event),
        TestView::Or(children) => exists|i: int| 0 <= i < children.len()
            && test_sem(children[i], head, candidate, event),
        TestView::Not(child) => !test_sem(*child, head, candidate, event),
    }
}

/// Whole-word language semantics of a tail, in oldest-to-newest event order (`sec:rules`).
pub open spec fn lang(
    regex: RegexView, head: HeadView, candidate: RecordView, word: Seq<RecordView>,
) -> bool
    decreases regex,
{
    match regex {
        RegexView::Empty => false,
        RegexView::All => true,
        RegexView::Epsilon => word.len() == 0,
        RegexView::Test(test) => word.len() == 1 && test_sem(test, head, candidate, word[0]),
        RegexView::Union(children) => exists|i: int| 0 <= i < children.len()
            && lang(children[i], head, candidate, word),
        RegexView::Intersect(children) => forall|i: int| 0 <= i < children.len() ==>
            lang(children[i], head, candidate, word),
        RegexView::Not(child) => !lang(*child, head, candidate, word),
        RegexView::Concat(children) => exists|parts: Seq<Seq<RecordView>>|
            parts.len() == children.len() && word == parts.flatten()
            && forall|i: int| 0 <= i < children.len() ==> lang(children[i], head, candidate, parts[i]),
        RegexView::Star(child) => exists|parts: Seq<Seq<RecordView>>|
            word == parts.flatten()
            && forall|i: int| 0 <= i < parts.len() ==> lang(*child, head, candidate, parts[i]),
    }
}

// ----- rules -----

/// `mode = require` and the history is outside the tail, or `mode = forbid` and it is inside.
pub open spec fn violated_by(mode: RuleMode, inside: bool) -> bool {
    match mode { RuleMode::Require => !inside, RuleMode::Forbid => inside }
}

/// Field and pattern occurrences in source order, including repeated uses.
pub open spec fn test_occurrences(test: TestView) -> HeadView
    decreases test,
{
    match test {
        TestView::True | TestView::False => Seq::empty(),
        TestView::Atom { pattern, .. } => seq![(pattern.field, pattern.pattern)],
        TestView::And(xs) | TestView::Or(xs) => test_child_occurrences(xs).flatten(),
        TestView::Not(child) => test_occurrences(*child),
    }
}

pub open spec fn test_child_occurrences(xs: Seq<TestView>) -> Seq<HeadView>
    decreases xs,
{
    Seq::new(xs.len(), |i: int|
        if 0 <= i < xs.len() { test_occurrences(xs[i]) } else { Seq::empty() })
}

pub open spec fn regex_occurrences(regex: RegexView) -> HeadView
    decreases regex,
{
    match regex {
        RegexView::Empty | RegexView::All | RegexView::Epsilon => Seq::empty(),
        RegexView::Test(test) => test_occurrences(test),
        RegexView::Star(child) | RegexView::Not(child) => regex_occurrences(*child),
        RegexView::Union(xs) | RegexView::Concat(xs) | RegexView::Intersect(xs) =>
            regex_child_occurrences(xs).flatten(),
    }
}

pub open spec fn regex_child_occurrences(xs: Seq<RegexView>) -> Seq<HeadView>
    decreases xs,
{
    Seq::new(xs.len(), |i: int|
        if 0 <= i < xs.len() { regex_occurrences(xs[i]) } else { Seq::empty() })
}

/// Fields compared by `>`, in source order, including repeated uses.
pub open spec fn test_orders(test: TestView) -> Seq<FieldView>
    decreases test,
{
    match test {
        TestView::True | TestView::False => Seq::empty(),
        TestView::Atom { comparison, pattern } => if comparison is Gt { seq![pattern.field] } else { Seq::empty() },
        TestView::And(xs) | TestView::Or(xs) => test_child_orders(xs).flatten(),
        TestView::Not(child) => test_orders(*child),
    }
}

pub open spec fn test_child_orders(xs: Seq<TestView>) -> Seq<Seq<FieldView>>
    decreases xs,
{
    Seq::new(xs.len(), |i: int| if 0 <= i < xs.len() { test_orders(xs[i]) } else { Seq::empty() })
}

pub open spec fn regex_orders(regex: RegexView) -> Seq<FieldView>
    decreases regex,
{
    match regex {
        RegexView::Empty | RegexView::All | RegexView::Epsilon => Seq::empty(),
        RegexView::Test(test) => test_orders(test),
        RegexView::Star(child) | RegexView::Not(child) => regex_orders(*child),
        RegexView::Union(xs) | RegexView::Concat(xs) | RegexView::Intersect(xs) =>
            regex_child_orders(xs).flatten(),
    }
}

pub open spec fn regex_child_orders(xs: Seq<RegexView>) -> Seq<Seq<FieldView>>
    decreases xs,
{
    Seq::new(xs.len(), |i: int| if 0 <= i < xs.len() { regex_orders(xs[i]) } else { Seq::empty() })
}

pub open spec fn rule_orders(rule: RuleView) -> Seq<FieldView> {
    regex_orders(rule.tail)
}

pub open spec fn rule_occurrences(rule: RuleView) -> HeadView {
    rule.head + regex_occurrences(rule.tail)
}

pub open spec fn occurrence_fields(rows: HeadView) -> Set<FieldView> {
    occurrence_names(rows).to_set()
}

pub open spec fn rule_fields(rule: RuleView) -> Set<FieldView> {
    occurrence_fields(rule_occurrences(rule))
}

pub open spec fn occurrence_constants(rows: HeadView) -> Seq<(FieldView,ValueView)> {
    rows.filter_map(|row: (FieldView,PatternView)| match row.1 {
        PatternView::Constant(v) => Some((row.0,v)), PatternView::Variable(_) => None,
    })
}

pub open spec fn rule_constants(rule: RuleView) -> Seq<(FieldView,ValueView)> {
    occurrence_constants(rule_occurrences(rule))
}

/// Field types a rule demands: each constant's type and `Int` for each `>`-compared field.
pub open spec fn rule_types(rule: RuleView) -> Seq<(FieldView, Ty)> {
    rule_constants(rule).map_values(|p: (FieldView,ValueView)| (p.0, value_ty(p.1)))
        + rule_orders(rule).map_values(|f: FieldView| (f, Ty::Int))
}

pub open spec fn rule_consistently_typed(rule: RuleView) -> bool {
    let ts = rule_types(rule);
    forall|i: int,j: int| 0 <= i < ts.len() && 0 <= j < ts.len()
        && (#[trigger] ts[i]).0 == (#[trigger] ts[j]).0 ==> ts[i].1 == ts[j].1
}

/// The field types required by the rule. For a consistently typed rule all witnesses agree.
pub open spec fn rule_ty(rule: RuleView) -> TyMap {
    let ts = rule_types(rule);
    let names = occurrence_names(ts);
    Map::new(names.to_set(), |f: FieldView| ts[names.index_of(f)].1)
}

pub open spec fn rule_wf(rule: RuleView) -> bool {
    head_scoped(rule.head) && regex_scoped(rule.tail, rule.head) && rule_consistently_typed(rule)
        && rule_fields(rule).len() <= history_syntax::MAX_ARITY
}

/// Both tails must fit in one registry and type environment.
pub open spec fn head_tails_wf(head: HeadView, left: RegexView, right: RegexView) -> bool {
    rule_wf(RuleView { mode: RuleMode::Forbid, head, tail: RegexView::Union(seq![left,right]), last: None })
}

/// A head mismatch is distinct from a matching head with an unsatisfied tail.
pub open spec fn rule_evaluation_view(
    rule: RuleView, candidate: RecordView, history: Seq<RecordView>,
) -> Option<bool> {
    if !head_matches(rule.head, candidate) { None }
    else { Some(lang(rule.tail, rule.head, candidate, history)) }
}

/// A rule is violated if it fires and its mode disagrees with tail membership.
pub open spec fn rule_violated_view(
    rule: RuleView, candidate: RecordView, history: Seq<RecordView>,
) -> bool {
    match rule_evaluation_view(rule, candidate, history) {
        None => false,
        Some(inside) => violated_by(rule.mode, inside),
    }
}

/// The record maps of a history, oldest first.
pub open spec fn history_view(history: Seq<Record>) -> Seq<RecordView> {
    history.map_values(|e: Record| e@)
}

/// `event` was committed at most `seconds` before `candidate`. A record without an integer
/// `_timestamp` is never recent, and no event is recent for such a candidate.
pub open spec fn recent(seconds: u32, candidate: RecordView, event: RecordView) -> bool {
    candidate.contains_key(timestamp()) && event.contains_key(timestamp())
        && match (candidate[timestamp()], event[timestamp()]) {
            (ValueView::Int(now), ValueView::Int(at)) => at as int + seconds as int >= now as int,
            _ => false,
        }
}

/// Events before the window: the window is the longest suffix of recent events.
pub open spec fn window_start(seconds: u32, candidate: RecordView, history: Seq<RecordView>) -> nat
    decreases history.len(),
{
    if history.len() > 0 && recent(seconds, candidate, history.last()) {
        window_start(seconds, candidate, history.drop_last())
    } else { history.len() }
}

pub open spec fn rule_start(rule: RuleView, candidate: RecordView, history: Seq<RecordView>) -> nat {
    match rule.last { None => 0, Some(seconds) => window_start(seconds, candidate, history) }
}

/// The events a rule's tail is matched against: all of them, or its `last` window.
pub open spec fn rule_history(rule: RuleView, candidate: RecordView, history: Seq<RecordView>) -> Seq<RecordView> {
    match rule.last {
        None => history,
        Some(seconds) => history.skip(window_start(seconds, candidate, history) as int),
    }
}

pub open spec fn unwindowed(rules: Seq<RuleView>) -> bool {
    forall|i: int| 0 <= i < rules.len() ==> (#[trigger] rules[i]).last is None
}

/// The views of a sequence of source rules, in order.
pub open spec fn rule_views(rules: Seq<Rule>) -> Seq<RuleView> {
    rules.map_values(|r: Rule| r@)
}

/// Evaluates the tail over the committed history, excluding the candidate; a head mismatch is
/// `None`.
pub open spec fn rule_evaluation(
    rule: RuleView, candidate: Record, history: Seq<Record>,
) -> Option<bool> {
    rule_evaluation_view(rule, candidate@, rule_history(rule, candidate@, history_view(history)))
}

/// Definition Rule violation (`def:violates`), over events.
pub open spec fn rule_violated(
    rule: RuleView, candidate: Record, history: Seq<Record>,
) -> bool {
    rule_violated_view(rule, candidate@, rule_history(rule, candidate@, history_view(history)))
}

/// Definition Policy violation (`def:policy-violates`): some rule is violated.
pub open spec fn policy_denies(
    rules: Seq<RuleView>, candidate: Record, history: Seq<Record>,
) -> bool {
    exists|i: int| 0 <= i < rules.len() && #[trigger] rule_violated(rules[i], candidate, history)
}

/// The policy permits the candidate after the history: no rule is violated.
pub open spec fn policy_permits(
    rules: Seq<RuleView>, candidate: Record, history: Seq<Record>,
) -> bool {
    !policy_denies(rules, candidate, history)
}

/// `index` is the first violated rule in source order (the monitor's reported rule).
pub open spec fn least_violation(
    rules: Seq<RuleView>, candidate: Record, history: Seq<Record>, index: int,
) -> bool {
    0 <= index < rules.len() && rule_violated(rules[index], candidate, history)
        && forall|j: int| 0 <= j < index ==> !rule_violated(rules[j], candidate, history)
}

} // verus!
