use history_syntax::{AtomPattern, Comparison, Head, Pattern, RegexExpr, Rule, RuleMode, TestExpr};

use super::*;

#[derive(Junco, Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Read,
    Edit,
    Release,
    Remove,
}

#[derive(Junco)]
struct Event {
    principal: String,
    action: Op,
    resource: String,
}

#[derive(Junco)]
struct Counted<P> {
    who: P,
    n: i64,
}

#[derive(Junco)]
enum TwoWords {
    NoContact,
}

fn rules(source: &str) -> Vec<Rule> {
    JuncoParser::from_str::<Event>(source).unwrap()
}

fn tail(source: &str) -> RegexExpr {
    rules(source).remove(0).tail
}

fn error(source: &str) -> String {
    JuncoParser::from_str::<Event>(source)
        .unwrap_err()
        .to_string()
}

fn atom(field: &str, comparison: Comparison, pattern: Pattern) -> TestExpr {
    TestExpr::atom(comparison, AtomPattern::new(field, pattern))
}

fn var(name: &str) -> Pattern {
    Pattern::variable(name)
}

fn op(name: &str) -> Pattern {
    Pattern::constant(name)
}

fn action_is(name: &str) -> RegexExpr {
    RegexExpr::test(atom("action", Comparison::Eq, op(name)))
}

#[test]
fn shape_matches_the_hand_built_rule() {
    use Comparison::{Eq, Neq};
    let source = "
let held(x) = [resource != x || (action != release && action != remove)]
forbid (p, edit, r) => any, [principal != p && action == edit && resource == r], held(r)*
";
    let expected = Rule::new(
        RuleMode::Forbid,
        Head::new([
            ("principal", var("p")),
            ("action", op("edit")),
            ("resource", var("r")),
        ]),
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::and([
                atom("principal", Neq, var("p")),
                atom("action", Eq, op("edit")),
                atom("resource", Eq, var("r")),
            ])),
            RegexExpr::star(RegexExpr::test(TestExpr::or([
                atom("resource", Neq, var("r")),
                TestExpr::and([
                    atom("action", Neq, op("release")),
                    atom("action", Neq, op("remove")),
                ]),
            ]))),
        ]),
    );
    assert_eq!(rules(source), [expected]);
    assert_eq!(rules(""), []);
    assert_eq!(
        rules("require (_, edit, _) => nil")[0].mode,
        RuleMode::Require
    );
}

#[test]
fn substitution_replaces_all_parameters_at_once() {
    use Comparison::{Eq, Neq};
    let body = |a: Pattern, b: Pattern| {
        RegexExpr::concat([
            RegexExpr::all(),
            RegexExpr::test(TestExpr::and([
                atom("principal", Neq, a.clone()),
                TestExpr::or([atom("resource", Eq, b), atom("resource", Eq, var("free"))]),
            ])),
            RegexExpr::star(RegexExpr::complement(RegexExpr::test(atom(
                "principal",
                Eq,
                a,
            )))),
        ])
    };
    let original = body(var("a"), var("b"));
    assert_eq!(
        check::substitute(&original, &[("a", var("b")), ("b", op("x"))]),
        body(var("b"), op("x"))
    );
    assert_eq!(check::substitute(&original, &[]), original);
}

#[test]
fn a_call_is_its_body_with_the_arguments_substituted() {
    let cases = [
        (
            "let seen(x) = any, [principal == x], any\n\
             forbid (a, edit, _) => seen(a)\n\
             forbid (b, remove, _) => seen(b)",
            "forbid (a, edit, _) => any, [principal == a], any\n\
             forbid (b, remove, _) => any, [principal == b], any",
        ),
        (
            "let by(who, what) = [principal == who && action == what]\n\
             let twice(w) = by(w, read), by(w, \"edit\")\n\
             forbid (p, remove, _) => any, twice(p)",
            "forbid (p, remove, _) => any, ([principal == p && action == read], [principal == p && action == edit])",
        ),
        (
            "let swap(a, b) = [principal == a && resource == b]\n\
             forbid (b, edit, a) => swap(b, a)",
            "forbid (b, edit, a) => [principal == b && resource == a]",
        ),
    ];
    for (definitions, inlined) in cases {
        assert_eq!(rules(definitions), rules(inlined), "{definitions}");
    }
}

#[test]
fn history_constants_lower_to_the_empty_epsilon_and_universal_languages() {
    assert_eq!(
        tail("forbid (_, edit, _) => none || nil || any"),
        RegexExpr::union([RegexExpr::empty(), RegexExpr::epsilon(), RegexExpr::all()])
    );
    assert_eq!(
        error("forbid (_, edit, _) => all"),
        "1:24: unknown definition all"
    );
}

#[test]
fn test_negation_is_the_dual() {
    assert_eq!(
        tail("forbid (_, _, r) => [!(action == edit && resource != r)]"),
        RegexExpr::test(TestExpr::or([
            atom("action", Comparison::Neq, op("edit")),
            atom("resource", Comparison::Eq, var("r")),
        ]))
    );
    assert_eq!(
        tail("forbid (_, edit, _) => [!true || !!false], !any"),
        RegexExpr::concat([
            RegexExpr::test(TestExpr::or([TestExpr::False, TestExpr::False])),
            RegexExpr::complement(RegexExpr::all()),
        ])
    );
}

#[test]
fn parentheses_and_definitions_stay_nested() {
    let (a, b, c) = (action_is("read"), action_is("edit"), action_is("remove"));
    assert_eq!(
        tail("forbid (_, edit, _) => [action == read], ([action == edit], [action == remove])"),
        RegexExpr::concat([a.clone(), RegexExpr::concat([b.clone(), c.clone()])])
    );
    assert_eq!(
        tail("forbid (_, edit, _) => [action == read], [action == edit], [action == remove]"),
        RegexExpr::concat([a.clone(), b.clone(), c.clone()])
    );
    assert_eq!(
        tail(
            "let bc = [action == edit], [action == remove]\nforbid (_, edit, _) => [action == read], bc"
        ),
        RegexExpr::concat([a.clone(), RegexExpr::concat([b.clone(), c.clone()])])
    );
    assert_eq!(
        tail(
            "forbid (_, edit, _) => // comment\n [action == read] || [action == edit] && [action == remove]**"
        ),
        RegexExpr::union([
            a,
            RegexExpr::intersect([b, RegexExpr::star(RegexExpr::star(c))]),
        ])
    );
}

#[test]
fn errors_name_the_offending_token() {
    let cases = [
        (
            "forbid (p, edit) => any",
            "1:1: head has 2 components but the record has 3 fields (principal, action, resource)",
        ),
        (
            "forbid (_, edit, _) => [actor == \"x\"]",
            "1:25: unknown field actor; fields are principal, action, resource",
        ),
        (
            "forbid (_, edit, _) => [principal == 3]",
            "1:38: field principal holds string values, got int",
        ),
        (
            "forbid (_, \"edti\", _) => any",
            "1:12: \"edti\" is not a constant of field action; expected one of read, edit, release, remove",
        ),
        (
            "forbid (p, edit, p) => [principal == p]",
            "1:18: variable p is bound twice in the head",
        ),
        (
            "forbid (p, edit, r) => [resource == r && resource == p]",
            "1:54: variable p is bound at field principal and cannot be compared with field resource",
        ),
        (
            "forbid (p, edit, _) => [principal == q]",
            "1:38: unknown name q: not a head variable",
        ),
        (
            "forbid (p, edit, _) => [principal == p && action == q]",
            "1:53: unknown name q: not a head variable or a constant of field action (read, edit, release, remove)",
        ),
        (
            "forbid (_, edti, _) => any",
            "1:12: variable edti is never used; write _ or _edti",
        ),
        (
            "let a = any\nlet a = nil\nforbid (_, edit, _) => a",
            "2:5: a is defined twice",
        ),
        (
            "let a = b\nlet b = any\nforbid (_, edit, _) => a",
            "1:9: unknown definition b",
        ),
        (
            "let a = any\nlet unused = nil\nforbid (_, edit, _) => a",
            "2:5: definition unused is never used",
        ),
        (
            "forbid (p, edit, r) => any, action == edit",
            "1:29: a test is legal only inside [...]",
        ),
        (
            "let held = [resource != r]\nforbid (_, edit, r) => held",
            "1:25: unknown name r: not a parameter of held",
        ),
        (
            "let d = [action == q]\nforbid (_, edit, _) => d",
            "1:20: unknown name q: not a parameter of d or a constant of field action (read, edit, release, remove)",
        ),
        (
            "let d(p, p) = [principal == p]\nforbid (_, edit, _) => d",
            "1:10: parameter p is listed twice",
        ),
        (
            "let d(p, q) = [principal == p]\nforbid (_, edit, _) => any",
            "1:10: parameter q is never used",
        ),
        (
            "let d(x) = [principal == x && resource == x]\nforbid (p, edit, _) => d(p)",
            "1:43: parameter x is compared with field principal and cannot be compared with field resource",
        ),
        (
            "let a(x) = [principal == x]\nlet b(y) = a(y), [resource == y]\nforbid (p, edit, _) => b(p)",
            "2:31: parameter y is compared with field principal and cannot be compared with field resource",
        ),
        (
            "let d(x) = [principal == x]\nforbid (p, edit, _) => d",
            "2:24: wrong argument count for d: expected 1, got 0",
        ),
        (
            "let d = any\nforbid (p, edit, _) => d(p)",
            "2:24: wrong argument count for d: expected 0, got 1",
        ),
        (
            "let d(x) = [principal == x]\nforbid (p, edit, r) => d(r)",
            "2:26: variable r is bound at field resource and cannot be compared with field principal",
        ),
        (
            "let d(x) = [principal == x]\nforbid (_, edit, _) => d(3)",
            "2:26: field principal holds string values, got int",
        ),
        (
            "let a(x) = [action == x]\nforbid (_, edit, _) => a(edti)",
            "2:26: unknown name edti: not a head variable or a constant of field action (read, edit, release, remove)",
        ),
        (
            "let d(x) = d(x)\nforbid (p, edit, _) => d(p)",
            "1:12: unknown definition d",
        ),
    ];
    for (source, expected) in cases {
        assert_eq!(error(source), expected, "{source}");
    }
    assert_eq!(
        JuncoParser::from_str::<Counted<String>>(
            "forbid (_, n) => [n == 99999999999999999999 && n == 1]"
        )
        .unwrap_err()
        .to_string(),
        "1:24: integer 99999999999999999999 does not fit 64 bits"
    );
    assert_eq!(
        JuncoParser::from_str::<Counted<i64>>("forbid (-5, _n) => [who == -9223372036854775808]")
            .unwrap()[0]
            .head,
        Head::new([("who", Pattern::constant(Value::int(-5))), ("n", var("_n"))])
    );
    let syntax = JuncoParser::from_str::<Event>("forbid (_, edit, _) =>\n  any,").unwrap_err();
    assert_eq!((syntax.line, syntax.column), (2, 7));
    let keyword = JuncoParser::from_str::<Event>("let any = nil").unwrap_err();
    assert_eq!((keyword.line, keyword.column), (1, 5));
}

#[test]
fn order_comparisons_lower_to_gt() {
    let tail = |source: &str| {
        JuncoParser::from_str::<Counted<String>>(source)
            .unwrap()
            .remove(0)
            .tail
    };
    let three = || Pattern::constant(Value::int(3));
    let gt = || atom("n", Comparison::Gt, three());
    let test = |t| RegexExpr::test(t);
    assert_eq!(tail("forbid (_, _) => [n > 3]"), test(gt()));
    assert_eq!(
        tail("forbid (_, _) => [n < 3]"),
        test(TestExpr::and([
            TestExpr::not(gt()),
            atom("n", Comparison::Neq, three())
        ]))
    );
    assert_eq!(
        tail("forbid (_, _) => [!(n > 3)]"),
        test(TestExpr::not(gt()))
    );
    assert_eq!(
        tail("forbid (_, _) => [!(n < 3)]"),
        test(TestExpr::or([gt(), atom("n", Comparison::Eq, three())]))
    );
    let eq = || atom("n", Comparison::Eq, three());
    let lt = || TestExpr::and([TestExpr::not(gt()), atom("n", Comparison::Neq, three())]);
    assert_eq!(
        tail("forbid (_, _) => [n >= 3]"),
        test(TestExpr::or([gt(), eq()]))
    );
    assert_eq!(
        tail("forbid (_, _) => [n <= 3]"),
        test(TestExpr::or([lt(), eq()]))
    );
    assert_eq!(
        tail("forbid (_, _) => [n>=3 && n<=3]"),
        test(TestExpr::and([
            TestExpr::or([gt(), eq()]),
            TestExpr::or([lt(), eq()])
        ]))
    );
    assert_eq!(
        tail("forbid (_, k) => [n > k]"),
        test(atom("n", Comparison::Gt, var("k")))
    );
    let error = |source: &str| {
        JuncoParser::from_str::<Counted<String>>(source)
            .unwrap_err()
            .to_string()
    };
    assert_eq!(
        error("forbid (_, _) => [who > \"a\"]"),
        "1:19: field who holds string values; <, <=, > and >= compare int fields"
    );
    assert_eq!(
        error("forbid (_, _) => [who <= \"a\"]"),
        "1:19: field who holds string values; <, <=, > and >= compare int fields"
    );
    assert!(
        error("forbid (_, _) => n > 3").ends_with("a test is legal only inside [...]"),
        "{}",
        error("forbid (_, _) => n > 3")
    );
}

#[test]
fn derive_describes_records_and_constants() {
    assert_eq!(
        Event::FIELDS,
        [
            ("principal", Ty::Str),
            ("action", Ty::Str),
            ("resource", Ty::Str)
        ]
    );
    assert_eq!(
        Event::CONSTANTS[1],
        Some(&["read", "edit", "release", "remove"][..])
    );
    assert_eq!(Event::CONSTANTS[0], None);
    let event = Event {
        principal: "a".into(),
        action: Op::Edit,
        resource: "x".into(),
    };
    assert_eq!(
        event.into_record(),
        Record::new([
            ("principal", Value::str("a")),
            ("action", Value::str("edit")),
            ("resource", Value::str("x")),
        ])
    );
    assert_eq!("edit".parse::<Op>(), Ok(Op::Edit));
    assert_eq!(
        "edti".parse::<Op>(),
        Err::<Op, _>("invalid Op: \"edti\"".to_owned())
    );
    assert_eq!(Op::Release.to_string(), "release");
    assert_eq!(Value::from(Op::Remove), Value::str("remove"));
    assert_eq!(TwoWords::NoContact.as_str(), "no_contact");
    assert_eq!(Counted::<i64>::FIELDS, [("who", Ty::Int), ("n", Ty::Int)]);
}

#[test]
fn enum_constants_may_be_quoted_but_not_misspelt() {
    assert_eq!(
        rules("forbid (_, \"edit\", _) => any"),
        rules("forbid (_, edit, _) => any")
    );
    assert!(error("forbid (_, \"edti\", _) => any").contains("is not a constant"));
    assert!(error("forbid (_, edti, _) => any").contains("never used"));
}

#[test]
fn last_clause_parses_durations_and_reports_errors() {
    assert_eq!(
        rules("forbid (_, edit, _) last 3 hours => any")[0].last,
        Some(10_800)
    );
    assert_eq!(
        rules("forbid (_, edit, _) last 1h 30m => any")[0].last,
        Some(5_400)
    );
    assert_eq!(rules("forbid (_, edit, _) => any")[0].last, None);
    assert_eq!(
        rules("require (_, edit, _) last 2days => any")[0].last,
        Some(172_800)
    );
    assert_eq!(
        error("forbid (_, edit, _) last soon => any"),
        "1:26: invalid duration \"soon\": expected number at 0"
    );
    assert_eq!(
        error("forbid (_, edit, _) last 500ms => any"),
        "1:26: a `last` window is a whole number of seconds, at most 4294967295"
    );
    let err = JuncoParser::from_str::<Event>("let last = nil").unwrap_err();
    assert_eq!((err.line, err.column), (1, 5));
}
