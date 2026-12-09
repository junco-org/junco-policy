//! Rule, agent, information-flow, and ownership-lock policies over the shared history engine.

pub mod agent;
pub mod flow;
pub mod lock;
pub mod rules;

use std::fmt::Display;

use history_syntax::Value;

fn display_value(value: Option<&Value>) -> &dyn Display {
    match value {
        Some(Value::Str(s)) => s,
        Some(Value::Int(i)) => i,
        None => &"<missing>",
    }
}
