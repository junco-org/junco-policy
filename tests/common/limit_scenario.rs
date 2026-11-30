use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    Action,
    fields::{ACTION, PRINCIPAL, RESOURCE},
};

pub fn record(actor: i64, action: Action, resource: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::int(actor)),
        (ACTION, action.into()),
        (RESOURCE, Value::int(resource)),
    ])
}

pub fn prior_edit_rule() -> Rule {
    let principal = Pattern::variable("actor");
    let resource = Pattern::variable("resource");
    let edit = TestExpr::and([
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(PRINCIPAL, principal.clone()),
        ),
        TestExpr::atom(
            Comparison::Eq,
            AtomPattern::new(ACTION, Pattern::constant(Action::Edit)),
        ),
        TestExpr::atom(Comparison::Eq, AtomPattern::new(RESOURCE, resource.clone())),
    ]);
    Rule::new(
        RuleMode::Require,
        Head::new([
            (PRINCIPAL, principal),
            (ACTION, Pattern::constant(Action::Release)),
            (RESOURCE, resource),
        ]),
        RegexExpr::concat([RegexExpr::all(), RegexExpr::test(edit), RegexExpr::all()]),
    )
}
