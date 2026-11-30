use history_syntax::{Record, Value};
use junco_policy::{
    Action,
    fields::{ACTION, PRINCIPAL, RESOURCE},
};

pub fn lock(principal: impl Into<Value>, action: Action, resource: impl Into<Value>) -> Record {
    Record::new([
        (PRINCIPAL, principal.into()),
        (ACTION, action.into()),
        (RESOURCE, resource.into()),
    ])
}
