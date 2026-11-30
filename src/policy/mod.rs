//! Rule, agent, information-flow, and ownership-lock policies over the shared history engine.

pub mod agent;
pub mod flow;
pub mod lock;
pub mod rules;

use std::fmt::Display;

use history_syntax::{RegexExpr, TestExpr, Value};

fn display_value(value: Option<&Value>) -> &dyn Display {
    match value {
        Some(Value::Str(s)) => s,
        Some(Value::Int(i)) => i,
        None => &"<missing>",
    }
}

fn ever(event: TestExpr) -> RegexExpr {
    RegexExpr::concat([RegexExpr::all(), RegexExpr::test(event), RegexExpr::all()])
}

// Negate the reset language, not its atoms: a missing field is neither equal nor unequal.
fn since(setter: TestExpr, reset: TestExpr) -> RegexExpr {
    RegexExpr::concat([
        RegexExpr::all(),
        RegexExpr::test(setter),
        RegexExpr::complement(ever(reset)),
    ])
}
