//! Named policy records and their stable four-element benchmark log format.

use std::{fmt, str::FromStr};

use history_syntax::{Record, Value};
use junco_policy::FlowAction;
use junco_policy::fields::{ACTION, HANDLE, LABEL, PRINCIPAL};
use serde_json::{Value as Json, json};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct Handle(pub u32);

impl fmt::Display for Handle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "${}", self.0)
    }
}

impl FromStr for Handle {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let digits = text
            .strip_prefix('$')
            .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            .ok_or_else(|| format!("invalid handle: {text:?}"))?;
        digits
            .parse()
            .map(Self)
            .map_err(|_| format!("invalid u32 handle: {text:?}"))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum Class {
    Trusted,
    Untrusted,
    /// Data with a reader set narrower than everyone.
    Private,
    /// A protected argument or guard: must not derive from untrusted data.
    Sink,
    /// A recipient outside the readers of the data it would receive.
    Peer,
}

impl Class {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Trusted => "trusted",
            Self::Untrusted => "untrusted",
            Self::Private => "private",
            Self::Sink => "sink",
            Self::Peer => "peer",
        }
    }
}

impl From<Class> for Value {
    fn from(class: Class) -> Self {
        Self::str(class.as_str())
    }
}

impl FromStr for Class {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "trusted" => Ok(Self::Trusted),
            "untrusted" => Ok(Self::Untrusted),
            "private" => Ok(Self::Private),
            "sink" => Ok(Self::Sink),
            "peer" => Ok(Self::Peer),
            other => Err(format!("invalid label: {other:?}")),
        }
    }
}

pub fn record(principal: &str, handle: Handle, action: FlowAction, label: Class) -> Record {
    Record::new([
        (PRINCIPAL, principal.into()),
        (HANDLE, Value::int(i64::from(handle.0))),
        (ACTION, action.into()),
        (LABEL, label.into()),
    ])
}

pub fn text<'a>(event: &'a Record, field: &str) -> &'a str {
    match event.get(field) {
        Some(Value::Str(s)) => s,
        _ => panic!("expected string field {field} in benchmark record"),
    }
}

pub fn handle_id(event: &Record) -> i64 {
    match event.get(HANDLE) {
        Some(Value::Int(id)) => *id,
        _ => panic!("expected integer handle in benchmark record"),
    }
}

pub fn event_log(events: &[Record]) -> Json {
    events
        .iter()
        .map(|event| {
            json!([
                text(event, PRINCIPAL),
                format!("${}", handle_id(event)),
                text(event, ACTION),
                text(event, LABEL)
            ])
        })
        .collect()
}
