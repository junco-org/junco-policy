use history_syntax::{Record, Rule, Value};
use junco_policy::{
    Action, JuncoParser, LockEvent,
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
    JuncoParser::from_str::<LockEvent<i64, i64>>(include_str!("../../policies/prior_edit.junco"))
        .unwrap()
        .remove(0)
}
