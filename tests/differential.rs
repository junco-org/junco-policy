mod common;

use common::lock;
use history_analysis::{Domains, Inclusion, PolicyAnalyzer, Symbolic};
use history_semantics::Validator;
use history_store::Store;
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_core::Request;
use junco_policy::{
    Action, FlowAction,
    fields::{ACTION, HANDLE, PRINCIPAL, RESOURCE},
};
use std::sync::Arc;

#[derive(Clone, Debug)]
enum RefTest {
    True,
    False,
    Action(Comparison, Action),
    And(Vec<RefTest>),
    Or(Vec<RefTest>),
}

#[derive(Clone, Debug)]
enum RefRegex {
    Empty,
    All,
    Epsilon,
    Test(RefTest),
    Union(Vec<RefRegex>),
    Concat(Vec<RefRegex>),
    Star(Box<RefRegex>),
    Intersect(Vec<RefRegex>),
    Not(Box<RefRegex>),
}

/// A committed event that never matches the probe-only rule head.
fn event(action: Action) -> Record {
    lock("history", action, "history")
}

fn eval_test(test: &RefTest, event: &Record) -> bool {
    match test {
        RefTest::True => true,
        RefTest::False => false,
        RefTest::Action(comparison, expected) => {
            let Some(Value::Str(actual)) = event.get(ACTION) else {
                return false;
            };
            match comparison {
                Comparison::Eq => actual == expected.as_str(),
                Comparison::Neq => actual != expected.as_str(),
            }
        }
        RefTest::And(children) => children.iter().all(|child| eval_test(child, event)),
        RefTest::Or(children) => children.iter().any(|child| eval_test(child, event)),
    }
}

fn accepts(regex: &RefRegex, history: &[Record]) -> bool {
    match regex {
        RefRegex::Empty => false,
        RefRegex::All => true,
        RefRegex::Epsilon => history.is_empty(),
        RefRegex::Test(test) => history.len() == 1 && eval_test(test, &history[0]),
        RefRegex::Union(children) => children.iter().any(|child| accepts(child, history)),
        RefRegex::Intersect(children) => children.iter().all(|child| accepts(child, history)),
        RefRegex::Not(inner) => !accepts(inner, history),
        RefRegex::Concat(factors) => accepts_concat(factors, history),
        RefRegex::Star(inner) => {
            history.is_empty()
                || (1..=history.len()).any(|split| {
                    accepts(inner, &history[..split]) && accepts(regex, &history[split..])
                })
        }
    }
}

fn accepts_concat(factors: &[RefRegex], history: &[Record]) -> bool {
    match factors {
        [] => history.is_empty(),
        [only] => accepts(only, history),
        [first, rest @ ..] => (0..=history.len()).any(|split| {
            accepts(first, &history[..split]) && accepts_concat(rest, &history[split..])
        }),
    }
}

fn source_test(source: &RefTest) -> TestExpr {
    match source {
        RefTest::True => TestExpr::true_test(),
        RefTest::False => TestExpr::false_test(),
        RefTest::Action(comparison, action) => TestExpr::atom(
            *comparison,
            AtomPattern::new(ACTION, Pattern::constant(*action)),
        ),
        RefTest::And(children) => TestExpr::and(children.iter().map(source_test)),
        RefTest::Or(children) => TestExpr::or(children.iter().map(source_test)),
    }
}

fn source_regex(source: &RefRegex) -> RegexExpr {
    match source {
        RefRegex::Empty => RegexExpr::empty(),
        RefRegex::All => RegexExpr::all(),
        RefRegex::Epsilon => RegexExpr::epsilon(),
        RefRegex::Test(test) => RegexExpr::test(source_test(test)),
        RefRegex::Union(children) => RegexExpr::union(children.iter().map(source_regex)),
        RefRegex::Concat(children) => RegexExpr::concat(children.iter().map(source_regex)),
        RefRegex::Star(inner) => RegexExpr::star(source_regex(inner)),
        RefRegex::Intersect(children) => RegexExpr::intersect(children.iter().map(source_regex)),
        RefRegex::Not(inner) => RegexExpr::complement(source_regex(inner)),
    }
}

struct Generator(u64);

impl Generator {
    fn next(&mut self, upper: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 32) as usize) % upper
    }

    fn action(&mut self) -> Action {
        match self.next(3) {
            0 => Action::Read,
            1 => Action::Edit,
            _ => Action::Release,
        }
    }

    fn test(&mut self, depth: usize) -> RefTest {
        if depth == 0 {
            return match self.next(5) {
                0 => RefTest::True,
                1 => RefTest::False,
                2 => RefTest::Action(Comparison::Eq, self.action()),
                3 => RefTest::Action(Comparison::Neq, self.action()),
                _ => RefTest::And(vec![
                    RefTest::Action(Comparison::Eq, self.action()),
                    RefTest::Action(Comparison::Neq, self.action()),
                ]),
            };
        }
        match self.next(4) {
            0 => RefTest::And(vec![self.test(depth - 1), self.test(depth - 1)]),
            1 => RefTest::Or(vec![self.test(depth - 1), self.test(depth - 1)]),
            _ => self.test(0),
        }
    }

    fn regex(&mut self, depth: usize) -> RefRegex {
        if depth == 0 {
            return match self.next(5) {
                0 => RefRegex::Empty,
                1 => RefRegex::All,
                2 => RefRegex::Epsilon,
                _ => RefRegex::Test(self.test(1)),
            };
        }
        match self.next(9) {
            0 => RefRegex::Empty,
            1 => RefRegex::All,
            2 => RefRegex::Epsilon,
            3 => RefRegex::Test(self.test(1)),
            4 => RefRegex::Union(vec![self.regex(depth - 1), self.regex(depth - 1)]),
            5 => RefRegex::Concat(vec![self.regex(depth - 1), self.regex(depth - 1)]),
            6 => RefRegex::Star(Box::new(self.regex(depth - 1))),
            7 => RefRegex::Intersect(vec![self.regex(depth - 1), self.regex(depth - 1)]),
            _ => RefRegex::Not(Box::new(self.regex(depth - 1))),
        }
    }
}

/// Drives every prefix of `word` through one retained validator for `regex`.
///
/// At each prefix the probe is checked twice with `permits` (cold or suffix-resumed, then warm)
/// against the reference interpreter; the next word event is then appended through `check`.
fn assert_prefixes_match_reference(regex: &RefRegex, word: &[Record]) {
    let probe = lock("probe", Action::Remove, "probe");
    let mut builder = Validator::builder(Arc::new(Store::new(3).unwrap()));
    builder
        .add_rule(Rule::new(
            RuleMode::Require,
            Head::new([
                (PRINCIPAL, Pattern::constant("probe")),
                (ACTION, Pattern::constant(Action::Remove)),
                (RESOURCE, Pattern::constant("probe")),
            ]),
            source_regex(regex),
        ))
        .unwrap();
    let mut validator = builder.finish().unwrap();
    for split in 0..=word.len() {
        let prefix = &word[..split];
        let expected = accepts(regex, prefix);
        for pass in ["first", "repeat"] {
            assert_eq!(
                validator.permits(&probe).unwrap(),
                expected,
                "{pass} permits: {regex:?} over {prefix:?}"
            );
        }
        if let Some(next) = word.get(split) {
            assert!(
                validator
                    .check(Request::new(next.clone(), ()))
                    .unwrap()
                    .is_grant()
            );
        }
    }
}

#[test]
fn derivatives_match_an_independent_language_interpreter() {
    let mut generator = Generator(0x5eed_cafe_f00d_beef);
    for _ in 0..500 {
        let regex = generator.regex(3);
        let word: Vec<_> = (0..generator.next(5))
            .map(|_| event(generator.action()))
            .collect();
        assert_prefixes_match_reference(&regex, &word);
    }
}

fn histories(max_len: usize) -> Vec<Vec<Record>> {
    fn extend(prefix: &mut Vec<Record>, remaining: usize, output: &mut Vec<Vec<Record>>) {
        output.push(prefix.clone());
        if remaining == 0 {
            return;
        }
        for action in [Action::Read, Action::Edit, Action::Release] {
            prefix.push(event(action));
            extend(prefix, remaining - 1, output);
            prefix.pop();
        }
    }

    let mut output = Vec::new();
    extend(&mut Vec::new(), max_len, &mut output);
    output
}

#[test]
fn every_short_word_matches_the_reference_for_boundary_expressions() {
    let read = RefRegex::Test(RefTest::Action(Comparison::Eq, Action::Read));
    let edit = RefRegex::Test(RefTest::Action(Comparison::Eq, Action::Edit));
    let release = RefRegex::Test(RefTest::Action(Comparison::Eq, Action::Release));
    let read_or_edit = RefRegex::Union(vec![read.clone(), edit.clone()]);
    let contains_edit = RefRegex::Concat(vec![RefRegex::All, edit.clone(), RefRegex::All]);
    let corpus = vec![
        RefRegex::Empty,
        RefRegex::All,
        RefRegex::Epsilon,
        read.clone(),
        RefRegex::Not(Box::new(read.clone())),
        read_or_edit.clone(),
        RefRegex::Concat(vec![read.clone(), edit.clone()]),
        RefRegex::Concat(vec![RefRegex::Epsilon, read.clone(), RefRegex::Epsilon]),
        RefRegex::Star(Box::new(read.clone())),
        RefRegex::Star(Box::new(read_or_edit.clone())),
        RefRegex::Intersect(vec![read_or_edit.clone(), read.clone()]),
        RefRegex::Intersect(vec![read.clone(), RefRegex::Not(Box::new(read.clone()))]),
        contains_edit.clone(),
        RefRegex::Not(Box::new(contains_edit)),
        RefRegex::Union(vec![release, RefRegex::Not(Box::new(read_or_edit))]),
    ];

    for expression in &corpus {
        for word in histories(4) {
            assert_prefixes_match_reference(expression, &word);
        }
    }
}

#[test]
fn sparse_prefixes_match_the_reference_for_both_comparisons() {
    let sparse = Record::new([(PRINCIPAL, Value::str("history"))]);
    let word = [event(Action::Read), sparse, event(Action::Edit)];
    for comparison in [Comparison::Eq, Comparison::Neq] {
        let last = RefRegex::Concat(vec![
            RefRegex::All,
            RefRegex::Test(RefTest::Action(comparison, Action::Read)),
        ]);
        assert_prefixes_match_reference(&last, &word);
    }
}

#[test]
fn declared_handle_presence_agrees_with_monitored_coverage() {
    let rule = |head| Rule::new(RuleMode::Forbid, head, RegexExpr::all());
    let all_contacts = rule(Head::new([(
        ACTION,
        Pattern::constant(FlowAction::Contact),
    )]));
    let with_handle = rule(Head::new([
        (ACTION, Pattern::constant(FlowAction::Contact)),
        (HANDLE, Pattern::variable("h")),
    ]));
    let covered = |domains| {
        let mut analyzer = PolicyAnalyzer::new(domains);
        let all = analyzer.add_rule(&all_contacts).unwrap();
        let bound = analyzer.add_rule(&with_handle).unwrap();
        analyzer.covered(all, &[bound]).unwrap()
    };
    let monitor = |rule: &Rule| {
        let mut builder = Validator::builder(Arc::new(Store::new(2).unwrap()));
        builder.add_rule(rule.clone()).unwrap();
        builder.finish().unwrap()
    };
    let mut all = monitor(&all_contacts);
    let mut bound = monitor(&with_handle);
    let handles = [Value::int(0), Value::int(1)];
    let finite = Domains::infinite().with_domain(HANDLE, &handles).unwrap();
    assert_eq!(covered(finite), Inclusion::Holds);
    for handle in handles {
        let contact = Record::new([(ACTION, FlowAction::Contact.into()), (HANDLE, handle)]);
        assert!(!all.permits(&contact).unwrap());
        assert!(!bound.permits(&contact).unwrap());
    }

    let Inclusion::Counterexample(witness) = covered(Domains::infinite()) else {
        panic!("a contact without a handle escapes the second rule");
    };
    assert!(witness.history.is_empty());
    let contact = Record::new(witness.candidate.0.into_iter().map(|(field, value)| {
        let Symbolic::Constant(value) = value else {
            panic!("only the contact action is present");
        };
        (field, value)
    }));
    assert!(contact.get(HANDLE).is_none());
    assert!(!all.permits(&contact).unwrap());
    assert!(bound.permits(&contact).unwrap());
}
