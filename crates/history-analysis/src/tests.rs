//! Inclusion decisions on small tails whose answers are known, with every counterexample replayed
//! through the runtime's trace policy.

use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;

use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Component, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr,
    Ty, Value,
};
use junco_core::{CompileError, HistoryError};

use crate::constraint::{Atom, Constraint, Operand, Universes, steps};
use crate::{
    Counterexample, DomainError, Domains, Inclusion, PolicyAnalyzer, RuleId, Symbolic,
    SymbolicRecord,
};

const ACTIONS: [&str; 3] = ["read", "edit", "stage"];
const X: i64 = 10;
const LOCK: [(&str, Ty); 3] = [
    ("principal", Ty::Int),
    ("action", Ty::Str),
    ("resource", Ty::Int),
];

fn finite_actions() -> Domains {
    Domains::infinite()
        .with_domain("action", &ACTIONS.map(Value::str))
        .expect("domain")
}

fn head() -> Head {
    Head::new([
        ("principal", Pattern::variable("p")),
        ("action", Pattern::constant("edit")),
        ("resource", Pattern::variable("r")),
    ])
}

fn principal_is_p() -> TestExpr {
    TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new("principal", Pattern::variable("p")),
    )
}

fn action_is(comparison: Comparison, action: &str) -> TestExpr {
    TestExpr::atom(
        comparison,
        AtomPattern::new("action", Pattern::constant(action)),
    )
}

fn resource_is(comparison: Comparison, resource: Option<i64>) -> TestExpr {
    let pattern = resource.map_or_else(|| Pattern::variable("r"), Pattern::constant);
    TestExpr::atom(comparison, AtomPattern::new("resource", pattern))
}

fn ever(test: TestExpr) -> RegexExpr {
    RegexExpr::concat([RegexExpr::all(), RegexExpr::test(test), RegexExpr::all()])
}

fn forbid(head: Head, tail: RegexExpr) -> Rule {
    Rule::new(RuleMode::Forbid, head, tail)
}

fn symbolic<'a>(record: &'a SymbolicRecord, field: &str) -> Option<&'a Symbolic> {
    record
        .0
        .iter()
        .find(|(name, _)| name == field)
        .map(|(_, value)| value)
}

/// The action domain is declared. Open integer fields may be absent or fresh.
fn concrete(record: &SymbolicRecord) -> Record {
    assert!(
        matches!(symbolic(record, "action"), Some(Symbolic::Constant(Value::Str(s))) if ACTIONS.contains(&s.as_str()))
    );
    Record::new(record.0.iter().map(|(field, symbolic)| {
        let value = match (field.as_str(), symbolic) {
            ("action", Symbolic::Constant(v @ Value::Str(_)))
            | ("principal" | "resource", Symbolic::Constant(v @ Value::Int(_))) => v.clone(),
            ("principal" | "resource", Symbolic::Fresh(n)) => {
                Value::int(1_000 + i64::try_from(*n).unwrap())
            }
            other => panic!("unexpected field or value: {other:?}"),
        };
        (field.as_str(), value)
    }))
}

/// Replay a concrete instance of the symbolic witness through a store of record type `fields`;
/// `None` when a record lacks a declared field (no typed store can hold that witness).
fn denied(
    fields: &[(&str, Ty)],
    rules: &[Rule],
    counterexample: &Counterexample,
    concrete: impl Fn(&SymbolicRecord) -> Record,
) -> Option<bool> {
    let history: Vec<Record> = counterexample.history.iter().map(&concrete).collect();
    let candidate = concrete(&counterexample.candidate);
    let typed = |r: &Record| fields.iter().all(|(f, _)| r.get(f).is_some());
    if !typed(&candidate) || !history.iter().all(typed) {
        return None;
    }
    let store = Arc::new(Store::new(fields).unwrap());
    let rules = rules
        .iter()
        .map(|rule| TraceRule::new(rule.clone(), |_| (String::new(), Vec::new())));
    let mut policy = TracePolicy::new(store.clone(), rules).unwrap();
    let history = History::from_events(store, history).unwrap();
    Some(policy.decide(&history, &candidate).unwrap() != PolicyDecision::Grant)
}

/// Decides `left ⊑ right` under `head()` with declared actions, replays a counterexample through
/// the runtime, and returns whether the inclusion holds.
fn included(left: &RegexExpr, right: &RegexExpr) -> bool {
    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    match analyzer.tail_included(&head(), left, right).unwrap() {
        Inclusion::Holds => true,
        Inclusion::Counterexample(counterexample) => {
            assert_ne!(
                denied(
                    &LOCK,
                    &[forbid(head(), left.clone())],
                    &counterexample,
                    concrete
                ),
                Some(false),
                "{counterexample:?} is not in the left tail"
            );
            assert_ne!(
                denied(
                    &LOCK,
                    &[forbid(head(), right.clone())],
                    &counterexample,
                    concrete
                ),
                Some(true),
                "{counterexample:?} is in the right tail"
            );
            false
        }
        Inclusion::Exhausted => panic!("search exceeded its graph budget"),
    }
}

#[test]
fn since_is_included_in_once_without_a_step() {
    // `Σ*·read·(P ≐ p)*` lies below `Σ*·read·Σ*` factor by factor, so the initial residual is
    // dead.
    let since = RegexExpr::concat([
        RegexExpr::all(),
        RegexExpr::test(action_is(Comparison::Eq, "read")),
        RegexExpr::star(RegexExpr::test(principal_is_p())),
    ]);
    let once = ever(action_is(Comparison::Eq, "read"));
    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    assert_eq!(
        analyzer.tail_included(&head(), &since, &once).unwrap(),
        Inclusion::Holds
    );
    assert!(!included(&once, &since));
}

#[test]
fn simulation_compares_counting_tails_factor_by_factor() {
    // A read nine events before a final read is a read nine events before the end: `read ≤ ⊤`
    // settles it at the root, where the search would track each pattern of reads among the
    // last ten events.
    let reads_then = |gap: usize, last: TestExpr| {
        let mut factors = Vec::from([
            RegexExpr::all(),
            RegexExpr::test(action_is(Comparison::Eq, "read")),
        ]);
        factors.extend((0..gap).map(|_| RegexExpr::test(TestExpr::True)));
        factors.push(RegexExpr::test(last));
        RegexExpr::concat(factors)
    };
    let left = reads_then(8, action_is(Comparison::Eq, "read"));
    let right = reads_then(8, TestExpr::True);
    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    assert_eq!(
        analyzer.tail_included(&head(), &left, &right).unwrap(),
        Inclusion::Holds
    );
    assert!(!included(&right, &left));
}

#[test]
fn simulation_compares_nested_tests() {
    // After a read, the narrow tail keeps every later event off reads and stages of `r`, the
    // broad one off reads of `r`. The narrow keep test's disjunct `A ≠ read ∧ A ≠ stage` lies below
    // the broad one's disjunct `A ≠ read` by a conjunct, so the initial residual is dead.
    let since = |keep: TestExpr| {
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(action_is(Comparison::Eq, "read")),
            RegexExpr::star(RegexExpr::test(keep)),
        ])
    };
    let narrow = since(TestExpr::or([
        resource_is(Comparison::Neq, None),
        TestExpr::and([
            action_is(Comparison::Neq, "read"),
            action_is(Comparison::Neq, "stage"),
        ]),
    ]));
    let broad = since(TestExpr::or([
        resource_is(Comparison::Neq, None),
        action_is(Comparison::Neq, "read"),
    ]));
    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    assert_eq!(
        analyzer.tail_included(&head(), &narrow, &broad).unwrap(),
        Inclusion::Holds
    );
    assert!(!included(&broad, &narrow));
}

#[test]
fn register_comparisons_split_on_the_constants_they_meet() {
    // Under κ_R = x, `R ≐ κ_R` is `R ≐ x`; otherwise it is `R ≐ κ_R ∧ R ≠ x`.
    let own = ever(resource_is(Comparison::Eq, None));
    let by_case = RegexExpr::union([
        ever(resource_is(Comparison::Eq, Some(X))),
        ever(TestExpr::and([
            resource_is(Comparison::Neq, Some(X)),
            resource_is(Comparison::Eq, None),
        ])),
    ]);
    assert!(included(&own, &by_case));
    assert!(!included(&own, &ever(resource_is(Comparison::Eq, Some(X)))));
}

#[test]
fn a_residual_reached_under_two_constraints_is_searched_under_both() {
    // A first event off the candidate's resource splits on whether that resource is x and leaves
    // the same residual either way. Only when it is not x can a second event on it avoid x.
    let tail = RegexExpr::intersect([
        RegexExpr::concat([
            RegexExpr::test(resource_is(Comparison::Neq, None)),
            RegexExpr::test(resource_is(Comparison::Eq, None)),
        ]),
        RegexExpr::complement(ever(resource_is(Comparison::Eq, Some(X)))),
    ]);
    assert!(!included(&tail, &RegexExpr::empty()));
}

#[test]
fn complement_reverses_inclusion() {
    let read = action_is(Comparison::Eq, "read");
    let own_read = TestExpr::and([read.clone(), principal_is_p()]);
    let never_read = RegexExpr::complement(ever(read));
    let never_own_read = RegexExpr::complement(ever(own_read));
    assert!(included(&never_read, &never_own_read));
    assert!(!included(&never_own_read, &never_read));
}

#[test]
fn intersections_on_either_side() {
    let read = ever(action_is(Comparison::Eq, "read"));
    let own = ever(principal_is_p());
    let both = RegexExpr::intersect([read.clone(), own.clone()]);
    assert!(included(&both, &read));
    assert!(included(&both, &own));
    assert!(!included(&read, &both));
    assert!(included(
        &RegexExpr::intersect([read.clone(), RegexExpr::complement(own.clone())]),
        &RegexExpr::complement(both),
    ));
}

#[test]
fn concatenation_keeps_one_split_point_for_an_intersection() {
    // No prefix ends in both a read and an edit, so `(…read ∩ …edit)·Σ*` is empty, whereas
    // `…read·Σ* ∩ …edit·Σ*` lets the two conjuncts end at different points.
    let ends_in = |action| {
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(action_is(Comparison::Eq, action)),
        ])
    };
    let together = RegexExpr::concat([
        RegexExpr::intersect([ends_in("read"), ends_in("edit")]),
        RegexExpr::all(),
    ]);
    let apart = RegexExpr::intersect([
        RegexExpr::concat([ends_in("read"), RegexExpr::all()]),
        RegexExpr::concat([ends_in("edit"), RegexExpr::all()]),
    ]);
    assert!(included(&together, &RegexExpr::empty()));
    assert!(!included(&apart, &RegexExpr::empty()));
    assert!(included(&together, &apart));
    assert!(!included(&apart, &together));
}

#[test]
fn counterexamples_are_shortest() {
    // Histories ending in a read, against histories of length at least two: the read alone is
    // the unique shortest counterexample.
    let ends_in_read = RegexExpr::concat([
        RegexExpr::all(),
        RegexExpr::test(action_is(Comparison::Eq, "read")),
    ]);
    let at_least_two = RegexExpr::concat([
        RegexExpr::test(TestExpr::true_test()),
        RegexExpr::test(TestExpr::true_test()),
        RegexExpr::all(),
    ]);
    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    let verdict = analyzer
        .tail_included(&head(), &ends_in_read, &at_least_two)
        .unwrap();
    let Inclusion::Counterexample(counterexample) = verdict else {
        panic!("inclusion must fail");
    };
    assert_eq!(counterexample.history.len(), 1);
}

#[test]
fn counterexample_replays_read_then_edit_in_chronological_order() {
    let left =
        RegexExpr::concat(["read", "edit"].map(|a| RegexExpr::test(action_is(Comparison::Eq, a))));
    let right = RegexExpr::empty();
    let verdict = PolicyAnalyzer::new(finite_actions())
        .tail_included(&head(), &left, &right)
        .unwrap();
    let Inclusion::Counterexample(witness) = verdict else {
        panic!("Read · Edit is not included in the empty language");
    };
    let [first, second] = witness.history.as_slice() else {
        panic!("expected a two-event witness, got {witness:?}");
    };
    assert_eq!(concrete(first).get("action"), Some(&Value::str("read")));
    assert_eq!(concrete(second).get("action"), Some(&Value::str("edit")));
    assert_ne!(
        denied(&LOCK, &[forbid(head(), left)], &witness, concrete),
        Some(false)
    );
    assert_ne!(
        denied(&LOCK, &[forbid(head(), right)], &witness, concrete),
        Some(true)
    );
}

#[test]
fn integer_thresholds_order_inclusion() {
    let read = || Head::new([("action", Pattern::constant("read"))]);
    let above = |n| ever(resource_is(Comparison::Gt, Some(n)));
    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    assert_eq!(
        analyzer
            .tail_included(&read(), &above(100), &above(50))
            .unwrap(),
        Inclusion::Holds
    );
    let verdict = analyzer
        .tail_included(&read(), &above(50), &above(100))
        .unwrap();
    let Inclusion::Counterexample(witness) = verdict else {
        panic!("a resource in 51..=100 is above 50 but not above 100");
    };
    let [record] = witness.history.as_slice() else {
        panic!("expected a one-event witness, got {witness:?}");
    };
    assert!(
        matches!(symbolic(record, "resource"), Some(Symbolic::Constant(Value::Int(v))) if (51..=100).contains(v)),
        "{witness:?}"
    );
    let (gt_r, neq_r) = (
        ever(resource_is(Comparison::Gt, None)),
        ever(resource_is(Comparison::Neq, None)),
    );
    assert!(included(&gt_r, &neq_r));
    assert!(!included(&neq_r, &gt_r));
    let wide = analyzer.add_rule(&forbid(read(), above(50))).unwrap();
    let narrow = analyzer.add_rule(&forbid(read(), above(100))).unwrap();
    assert_eq!(analyzer.covered(narrow, &[wide]).unwrap(), Inclusion::Holds);
    assert_ne!(analyzer.covered(wide, &[narrow]).unwrap(), Inclusion::Holds);
}

/// A `>` on a field in any rule of the analyzer restricts every policy verdict to inputs holding
/// an integer there, so an absent value stops being a counterexample.
#[test]
fn comparing_a_field_with_gt_anywhere_rules_out_its_absence() {
    let read = || Head::new([("action", Pattern::constant("read"))]);
    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    // `!(resource == 7)` holds on an absent resource; `resource != 7` does not.
    let negated = forbid(
        read(),
        ever(TestExpr::not(resource_is(Comparison::Eq, Some(7)))),
    );
    let differs = forbid(read(), ever(resource_is(Comparison::Neq, Some(7))));
    let negated_id = analyzer.add_rule(&negated).unwrap();
    let differs_id = analyzer.add_rule(&differs).unwrap();
    let Inclusion::Counterexample(witness) = analyzer.covered(negated_id, &[differs_id]).unwrap()
    else {
        panic!("an event without a resource violates only the negated rule");
    };
    assert!(
        witness
            .history
            .iter()
            .any(|event| symbolic(event, "resource").is_none()),
        "{witness:?}"
    );
    // Without the negated rule an absent resource is permitted.
    assert_ne!(
        analyzer
            .redundant(negated_id, &[negated_id, differs_id])
            .unwrap(),
        Inclusion::Holds
    );
    assert_ne!(
        analyzer
            .at_least_as_strict(&[differs_id], &[negated_id])
            .unwrap(),
        Inclusion::Holds
    );
    analyzer
        .add_rule(&forbid(
            read(),
            ever(resource_is(Comparison::Gt, Some(100))),
        ))
        .unwrap();
    assert_eq!(
        analyzer.covered(negated_id, &[differs_id]).unwrap(),
        Inclusion::Holds
    );
    assert_eq!(
        analyzer
            .redundant(negated_id, &[negated_id, differs_id])
            .unwrap(),
        Inclusion::Holds
    );
    assert_eq!(
        analyzer
            .at_least_as_strict(&[differs_id], &[negated_id])
            .unwrap(),
        Inclusion::Holds
    );
}

#[test]
fn a_register_and_a_constant_give_five_letters() {
    // `R ≐ κ_R ∨ R ≐ k`: under κ_R = k the resource is k or other; otherwise k, κ_R or other.
    let atoms = [
        Atom {
            component: 2,
            operand: Operand::Register,
            greater: false,
        },
        Atom {
            component: 2,
            operand: Operand::Constant(0),
            greater: false,
        },
    ];
    let universes: Universes = Vec::from([None, None, None]);
    let constraint =
        Constraint::head(&[const { junco_core::flat::FlatHead::Any }; 3], &universes).unwrap();
    let mut counts = steps(&constraint, &atoms, &universes)
        .unwrap()
        .iter()
        .map(|(_, letters)| letters.len())
        .collect::<Vec<_>>();
    counts.sort_unstable();
    assert_eq!(counts, [2, 3]);
}

#[test]
fn bind_excludes_absence_from_candidate_but_not_history() {
    use junco_core::flat::FlatHead;
    let domains = vec![None];
    let g = Constraint::head(&[FlatHead::Bind], &domains).unwrap();
    let atoms = [
        Atom {
            component: 0,
            operand: Operand::Register,
            greater: false,
        },
        Atom {
            component: 0,
            operand: Operand::Constant(0),
            greater: false,
        },
    ];
    let rows = steps(&g, &atoms, &domains).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].1.len(), 3); // absent, candidate value, another present value
    let only_absent = vec![Some(alloc::rc::Rc::new(vec![0]))];
    assert!(Constraint::head(&[FlatHead::Bind], &only_absent).is_none());
    assert!(Constraint::head(&[FlatHead::Any], &only_absent).is_some());
}

#[test]
fn absent_atom_yields_a_zero_letter_only_in_an_open_coordinate() {
    use crate::constraint::Class;
    use crate::search::{SearchOutcome, search};
    use history_semantics::SymbolicLanguage;
    use junco_core::flat::{FlatHead, FlatPair, FlatRegex, FlatTerm, FlatTest};

    let tail = FlatPair {
        head: vec![FlatHead::Bind],
        tests: vec![FlatTest::Atom {
            field: Component(0),
            term: FlatTerm::Absent,
            positive: true,
        }],
        regexes: vec![FlatRegex::Test(0)],
        root: 0,
    };
    let decide = |domains: Universes| {
        let constraint = Constraint::head(&tail.head, &domains).unwrap();
        let mut language = SymbolicLanguage::compile(&tail, 1024 * 1024).unwrap();
        search(&mut language, &domains, constraint).unwrap()
    };
    let SearchOutcome::Refuted(witness) = decide(vec![None]) else {
        panic!("missing absent letter");
    };
    assert_eq!(witness.letters.len(), 1);
    assert_eq!(witness.letters[0].class(0), Some(Class::Constant(0)));
    assert!(matches!(
        decide(vec![Some(alloc::rc::Rc::new(vec![1]))]),
        SearchOutcome::Holds
    ));
}

#[test]
fn declared_actions_leave_no_other_action() {
    // An event whose action is none of the declared ones exists only if actions are infinite.
    let undeclared = ever(TestExpr::and(
        ACTIONS.map(|action| action_is(Comparison::Neq, action)),
    ));
    assert!(included(&undeclared, &RegexExpr::empty()));

    let mut analyzer = PolicyAnalyzer::new(Domains::infinite());
    let verdict = analyzer
        .tail_included(&head(), &undeclared, &RegexExpr::empty())
        .unwrap();
    let Inclusion::Counterexample(counterexample) = verdict else {
        panic!("an infinite action domain has a fourth action");
    };
    assert!(matches!(
        symbolic(&counterexample.history[0], "action"),
        Some(Symbolic::Fresh(_))
    ));
}

#[test]
fn a_declared_register_takes_each_declared_value() {
    // The candidate's action is one of the declared actions, so its case analysis is exhaustive.
    let head = Head::new([
        ("principal", Pattern::variable("p")),
        ("action", Pattern::variable("a")),
        ("resource", Pattern::variable("r")),
    ]);
    let own_action = ever(TestExpr::atom(
        Comparison::Eq,
        AtomPattern::new("action", Pattern::variable("a")),
    ));
    let by_case = RegexExpr::union(ACTIONS.map(|action| ever(action_is(Comparison::Eq, action))));

    let mut analyzer = PolicyAnalyzer::new(finite_actions());
    let verdict = analyzer
        .tail_included(&head, &own_action, &by_case)
        .unwrap();
    assert_eq!(verdict, Inclusion::Holds);

    let mut analyzer = PolicyAnalyzer::new(Domains::infinite());
    let verdict = analyzer
        .tail_included(&head, &own_action, &by_case)
        .unwrap();
    let Inclusion::Counterexample(counterexample) = verdict else {
        panic!("an infinite action domain has a fourth action");
    };
    assert!(matches!(
        symbolic(&counterexample.candidate, "action"),
        Some(Symbolic::Fresh(_))
    ));
    assert_eq!(
        symbolic(&counterexample.history[0], "action"),
        symbolic(&counterexample.candidate, "action")
    );
}

const FIELDS: [&str; 8] = ["c0", "c1", "c2", "c3", "c4", "c5", "c6", "c7"];

fn check_field_count(n: usize) {
    let fields = &FIELDS[..n];
    let head = Head::new(
        fields
            .iter()
            .map(|&field| (field, Pattern::variable(field))),
    );
    let same = RegexExpr::test(TestExpr::and(fields.iter().map(|&field| {
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(field, Pattern::variable(field)),
        )
    })));
    for (axis, &different) in fields.iter().enumerate() {
        // Vary two axes at most: exercise every field without a large Cartesian product.
        let mut domains = Domains::infinite();
        for (i, &field) in fields.iter().enumerate() {
            let count = if i == axis || i == (axis + 1) % n {
                2
            } else {
                1
            };
            domains = domains
                .with_domain(field, &[Value::int(0), Value::int(1)][..count])
                .expect("domain");
        }
        let different_axis = RegexExpr::test(TestExpr::atom(
            Comparison::Neq,
            AtomPattern::new(different, Pattern::variable(different)),
        ));
        let mut analyzer = PolicyAnalyzer::new(domains);
        assert_eq!(
            analyzer
                .tail_included(&head, &same, &RegexExpr::test(TestExpr::True))
                .unwrap(),
            Inclusion::Holds
        );
        let Inclusion::Counterexample(counterexample) = analyzer
            .tail_included(&head, &different_axis, &same)
            .unwrap()
        else {
            panic!("field {different} of {n} must distinguish the tails");
        };
        assert_eq!(counterexample.history.len(), 1);
        let decode = |record: &SymbolicRecord| {
            assert_eq!(record.0.len(), n);
            Record::new(fields.iter().enumerate().map(|(i, &field)| {
                let Some(Symbolic::Constant(Value::Int(v))) = symbolic(record, field) else {
                    panic!("missing or non-constant finite field {field}: {record:?}");
                };
                assert!(*v == 0 || (*v == 1 && (i == axis || i == (axis + 1) % n)));
                (field, Value::int(*v))
            }))
        };
        assert_ne!(
            decode(&counterexample.history[0]).get(different),
            decode(&counterexample.candidate).get(different)
        );
        let ty: Vec<_> = fields.iter().map(|&f| (f, Ty::Int)).collect();
        assert_eq!(
            denied(
                &ty,
                &[forbid(head.clone(), different_axis)],
                &counterexample,
                decode
            ),
            Some(true)
        );
        assert_eq!(
            denied(
                &ty,
                &[forbid(head.clone(), same.clone())],
                &counterexample,
                decode
            ),
            Some(false)
        );
    }
}

#[test]
fn one_coordinate_inclusion_and_counterexamples() {
    check_field_count(1);
}

#[test]
fn four_coordinate_inclusion_and_counterexamples() {
    check_field_count(4);
}

#[test]
fn eight_coordinate_inclusion_and_counterexamples() {
    check_field_count(8);
}

#[test]
fn overflowing_eight_coordinate_register_product_is_an_index_error() {
    // 256^8 exceeds usize::MAX on both 32- and 64-bit targets. The analyzer must check
    // the whole product before reserving or enumerating any of its rows, and an overflow is
    // `GraphIndex`, never the budget verdict `Exhausted`.
    let mut domains = Domains::infinite();
    let values: Vec<_> = (0..256).map(Value::int).collect();
    for field in FIELDS {
        domains = domains.with_domain(field, &values).expect("domain");
    }
    let head = Head::new(FIELDS.map(|field| (field, Pattern::variable(field))));
    let tail = RegexExpr::test(TestExpr::and(FIELDS.map(|field| {
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(field, Pattern::variable(field)),
        )
    })));
    let mut analyzer = PolicyAnalyzer::new(domains);
    assert_eq!(
        analyzer.tail_included(&head, &tail, &RegexExpr::empty()),
        Err(CompileError::Runtime(HistoryError::GraphIndex)),
    );
}

#[test]
fn equal_constants_on_distinct_fields_reconstruct_at_both_names() {
    let fields = ["left", "right"];
    let values = [Value::int(7), Value::int(9)];
    let domains = Domains::infinite()
        .with_domain("right", &values)
        .unwrap()
        .with_domain("left", &values)
        .unwrap();
    let head = Head::new(fields.map(|f| (f, Pattern::constant(7))));
    let tail = RegexExpr::test(TestExpr::and(fields.map(|f| {
        TestExpr::atom(Comparison::Eq, AtomPattern::new(f, Pattern::constant(9)))
    })));
    let mut analyzer = PolicyAnalyzer::new(domains);
    let Inclusion::Counterexample(counterexample) = analyzer
        .tail_included(&head, &tail, &RegexExpr::empty())
        .unwrap()
    else {
        panic!("the two-field constant tail is inhabited");
    };
    let decode = |record: &SymbolicRecord| {
        Record::new(record.0.iter().map(|(f, v)| match v {
            Symbolic::Constant(v) => (f.as_str(), v.clone()),
            Symbolic::Fresh(_) => panic!("declared field {f} is fresh"),
        }))
    };
    assert_eq!(counterexample.history.len(), 1);
    assert_eq!(
        decode(&counterexample.candidate),
        Record::new(fields.map(|f| (f, Value::int(7))))
    );
    assert_eq!(
        decode(&counterexample.history[0]),
        Record::new(fields.map(|f| (f, Value::int(9))))
    );
    let ty = fields.map(|f| (f, Ty::Int));
    assert_eq!(
        denied(&ty, &[forbid(head.clone(), tail)], &counterexample, decode),
        Some(true)
    );
    assert_eq!(
        denied(
            &ty,
            &[forbid(head, RegexExpr::empty())],
            &counterexample,
            decode
        ),
        Some(false)
    );
}

#[test]
fn declared_domains_reject_empty_mixed_and_excess_fields() {
    let mut domains = Domains::infinite();
    assert_eq!(
        domains.clone().with_domain("action", &[]).err(),
        Some(DomainError::Empty)
    );
    assert_eq!(
        domains
            .clone()
            .with_domain("action", &[Value::int(1), Value::str("read")])
            .err(),
        Some(DomainError::Mixed)
    );
    for field in FIELDS {
        domains = domains.with_domain(field, &[Value::int(1)]).unwrap();
    }
    domains = domains.with_domain(FIELDS[0], &[Value::int(2)]).unwrap();
    assert_eq!(
        domains.with_domain("extra", &[Value::int(1)]).err(),
        Some(DomainError::Capacity)
    );
}

#[test]
fn rule_ids_belong_to_their_analyzer() {
    let rule = forbid(head(), ever(action_is(Comparison::Eq, "edit")));
    let mut first = PolicyAnalyzer::new(Domains::infinite());
    let mut second = PolicyAnalyzer::new(Domains::infinite());
    let id = first.add_rule(&rule).unwrap();
    second.add_rule(&rule).unwrap();
    assert_eq!(first.covered(id, &[id]).unwrap(), Inclusion::Holds);
    assert!(matches!(
        second.covered(id, &[]),
        Err(HistoryError::UnknownId {
            domain: "rule",
            id: 0
        })
    ));
    assert!(matches!(
        first.redundant(RuleId(1, id.1), &[id]),
        Err(HistoryError::UnknownId {
            domain: "rule",
            id: 1
        })
    ));
}
