#![cfg(feature = "runtime")]

use history_analysis::{
    Counterexample, Domains, Inclusion, PolicyAnalyzer, Symbolic, SymbolicRecord,
};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};

// The policies below inspect an empty word, exactly one letter, or no part of the word.
// A two-letter word therefore represents every longer history.
fn alphabet() -> Vec<Record> {
    [None, Some(0), Some(1), Some(2)]
        .into_iter()
        .flat_map(|x| {
            [None, Some(0), Some(1), Some(2)].into_iter().map(move |y| {
                Record::new(
                    [("x", x), ("y", y)]
                        .into_iter()
                        .filter_map(|(k, v)| v.map(|i| (k, Value::int(i)))),
                )
            })
        })
        .collect()
}
fn atom(f: &str, cmp: Comparison, pattern: Pattern) -> RegexExpr {
    RegexExpr::test(TestExpr::atom(cmp, AtomPattern::new(f, pattern)))
}
fn rules() -> Vec<Rule> {
    let bind = || Head::new([("x", Pattern::variable("p"))]);
    let neq = || atom("y", Comparison::Neq, Pattern::constant(0));
    vec![
        Rule::new(RuleMode::Forbid, bind(), neq()),
        Rule::new(RuleMode::Forbid, Head(vec![]), neq()),
        Rule::new(
            RuleMode::Forbid,
            bind(),
            atom("x", Comparison::Eq, Pattern::variable("p")),
        ),
        Rule::new(
            RuleMode::Require,
            Head::new([("y", Pattern::constant(1))]),
            RegexExpr::epsilon(),
        ),
        Rule::new(
            RuleMode::Forbid,
            Head::new([("x", Pattern::constant(0))]),
            RegexExpr::all(),
        ),
    ]
}
// Independent of the compiler, store, and numeric encoding. On a missing field even != is false.
fn violates(i: usize, c: &Record, h: &[Record]) -> bool {
    let x = c.get("x");
    match i {
        0 | 1 => {
            (i == 1 || x.is_some())
                && h.len() == 1
                && h[0].get("y").is_some_and(|v| v != &Value::Int(0))
        }
        2 => x.is_some() && h.len() == 1 && h[0].get("x") == x,
        3 => c.get("y") == Some(&Value::Int(1)) && !h.is_empty(),
        4 => x == Some(&Value::Int(0)),
        _ => unreachable!(),
    }
}
fn decode(row: &SymbolicRecord) -> Record {
    Record::new(row.0.iter().map(|(f, s)| {
        assert!(f == "x" || f == "y", "unregistered witness field {f}");
        (
            f.clone(),
            match s {
                Symbolic::Constant(v) => v.clone(),
                Symbolic::Fresh(n) => Value::Int(10 + i64::try_from(*n).unwrap()),
            },
        )
    }))
}
fn witness(cex: &Counterexample) -> (Record, Vec<Record>) {
    (
        decode(&cex.candidate),
        cex.history.iter().map(decode).collect(),
    )
}
fn check(result: Inclusion, letters: &[Record], fails: impl Fn(&Record, &[Record]) -> bool) {
    let longer = &letters[..2];
    let expected = letters.iter().any(|c| {
        fails(c, &[])
            || fails(c, longer)
            || letters.iter().any(|e| fails(c, std::slice::from_ref(e)))
    });
    match result {
        Inclusion::Holds => assert!(!expected, "missed a concrete counterexample"),
        Inclusion::Counterexample(cex) => {
            assert!(expected, "symbolic result disagrees with enumeration");
            let (c, h) = witness(&cex);
            assert!(
                fails(&c, &h),
                "returned witness does not refute the query: {cex:?}"
            );
        }
        Inclusion::Exhausted => panic!("two-field oracle exhausted its graph budget"),
    }
}
#[test]
fn sparse_policy_queries_and_tail_inclusion_match_enumeration() {
    let alphabet = alphabet();
    let rules = rules();
    let mut a = PolicyAnalyzer::new(Domains::infinite());
    let ids: Vec<_> = rules.iter().map(|r| a.add_rule(r).unwrap()).collect();
    for (i, &id) in ids.iter().enumerate() {
        for (j, &by) in ids.iter().enumerate() {
            check(a.covered(id, &[by]).unwrap(), &alphabet, |c, h| {
                violates(i, c, h) && !violates(j, c, h)
            });
            check(a.redundant(id, &[id, by]).unwrap(), &alphabet, |c, h| {
                violates(i, c, h) && (i == j || !violates(j, c, h))
            });
            check(
                a.at_least_as_strict(&[by], &[id]).unwrap(),
                &alphabet,
                |c, h| violates(i, c, h) && !violates(j, c, h),
            );
        }
    }
    for (i, j) in [(0, 2), (2, 0), (0, 0), (2, 2)] {
        let answer = a
            .tail_included(&rules[0].head, &rules[i].tail, &rules[j].tail)
            .unwrap();
        check(answer, &alphabet, |c, h| {
            violates(i, c, h) && !violates(j, c, h)
        });
    }
    // The only way the headless rule can escape rule 0's coverage is an absent x.
    let Inclusion::Counterexample(cex) = a.covered(ids[1], &[ids[0]]).unwrap() else {
        panic!("missing absence witness")
    };
    assert!(cex.candidate.0.iter().all(|(f, _)| f != "x"));
}
