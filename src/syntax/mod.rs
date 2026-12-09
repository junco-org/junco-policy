//! The `.junco` policy language: rules over a typed record, parsed into [`Rule`]s.
//!
//! ```text
//! let held(x) = [resource != x || (action != release && action != remove)]
//! forbid (p, edit, r) => any, [principal != p && action == edit && resource == r], held(r)*
//! ```
//!
//! [`JuncoParser::from_str`] checks a policy against a record type that implements [`Junco`],
//! usually through `#[derive(Junco)]`. The README's "Policy syntax" section holds the grammar.

mod check;
mod parse;
#[cfg(test)]
mod tests;

use std::fmt;

use history_syntax::{Record, Rule, Ty, Value};

/// Derives [`Junco`](trait@Junco) for a struct with named fields, or [`JuncoValue`], `as_str`,
/// `Display`, `FromStr` and `Into<Value>` for a fieldless enum whose variants become snake_case
/// constants.
pub use junco_derive::Junco;

/// A Rust type stored in one record field.
pub trait JuncoValue {
    /// Store type of the field.
    const TY: Ty;
    /// Closed set of constants a policy may name for this field; `None` = any value of `TY`.
    const CONSTANTS: Option<&'static [&'static str]> = None;
    /// Converts the value into a record value.
    fn into_value(self) -> Value;
}

impl JuncoValue for String {
    const TY: Ty = Ty::Str;
    fn into_value(self) -> Value {
        Value::Str(self)
    }
}

impl JuncoValue for i64 {
    const TY: Ty = Ty::Int;
    fn into_value(self) -> Value {
        Value::Int(self)
    }
}

/// A record type: the event schema a policy is checked against.
pub trait Junco {
    /// Field names and store types in declaration order; `Store::new(T::FIELDS)` declares them.
    const FIELDS: &'static [(&'static str, Ty)];
    /// Parallel to `FIELDS`: each field's closed constant set, if any.
    const CONSTANTS: &'static [Option<&'static [&'static str]>];
    /// Converts the value into a record with one entry per field.
    fn into_record(self) -> Record;
}

/// The first syntax or type error in a policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JuncoError {
    /// 1-based line of the offending token.
    pub line: usize,
    /// 1-based column, in characters, of the offending token.
    pub column: usize,
    /// What is wrong.
    pub message: String,
}

impl fmt::Display for JuncoError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}:{}: {}", self.line, self.column, self.message)
    }
}

impl std::error::Error for JuncoError {}

impl JuncoError {
    /// Converts a byte offset of `source` into a line and column.
    fn at(source: &str, (offset, message): parse::Error) -> Self {
        let before = &source[..offset];
        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
        Self {
            line: 1 + before.matches('\n').count(),
            column: 1 + before[line_start..].chars().count(),
            message,
        }
    }
}

/// Parses `.junco` policies.
pub struct JuncoParser;

impl JuncoParser {
    /// Parses `source` and typechecks it against the record type `T`.
    ///
    /// # Errors
    /// Returns the first syntax or type error, located in `source`.
    #[allow(
        clippy::should_implement_trait,
        reason = "generic over the record type, which FromStr cannot express"
    )]
    pub fn from_str<T: Junco>(source: &str) -> Result<Vec<Rule>, JuncoError> {
        parse::Item::parse_all(source)
            .and_then(|items| check::Schema::of::<T>().lower(&items))
            .map_err(|error| JuncoError::at(source, error))
    }
}
