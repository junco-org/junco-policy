//! Information-flow rules over records with `principal`, `handle`, `action`, and `label` fields.
//!
//! Taint belongs to a principal's copy of a handle. Callers record [`FlowAction::Receive`]
//! when labeled data propagates; receiving and reading both establish taint. Only a
//! matching principal, handle, and label can declassify that copy.

use std::fmt::{self, Display};
use std::iter::repeat_n;
use std::str::FromStr;

use history_semantics::TraceRule;
use history_semantics::policy::{PRINCIPAL_VAR, action_is, field_is, principal_is};
use history_syntax::{Comparison, Head, Pattern, Rule, RuleMode, TestExpr, Value};

use super::rules::{RuleDenial, RulePolicy, RuleSet};
use super::{display_value, since};
use crate::fields::{ACTION, HANDLE, LABEL, PRINCIPAL};

const HANDLE_VAR: &str = "v";

/// How a principal used or changed the classification of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FlowAction {
    /// Read data with the observed label.
    Read,
    /// Received data with a propagated label.
    Receive,
    /// Passed the value to a sink with the observed label.
    Contact,
    /// Declassified the observed label for this principal's copy of the value.
    Declassify,
}

impl FlowAction {
    /// String stored in a flow record's `action` field.
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Receive => "receive",
            Self::Contact => "contact",
            Self::Declassify => "declassify",
        }
    }
}

impl Display for FlowAction {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl From<FlowAction> for Value {
    fn from(action: FlowAction) -> Self {
        Value::str(action.as_str())
    }
}

impl FromStr for FlowAction {
    type Err = String;

    /// Parses the lowercase action name written by [`Display`].
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "read" => Ok(Self::Read),
            "receive" => Ok(Self::Receive),
            "contact" => Ok(Self::Contact),
            "declassify" => Ok(Self::Declassify),
            other => Err(format!("invalid action: {other:?}")),
        }
    }
}

/// An information-flow policy over principal-local value handles.
pub type FlowPolicy = RulePolicy;

/// A refused information-flow event and its rendered diagnostic.
pub type FlowDenial = RuleDenial;

/// A caller-built rule over the information-flow vocabulary.
#[derive(Clone, Debug)]
pub struct FlowRule(TraceRule);

impl FlowRule {
    /// Wraps a caller's rule with a diagnostic naming its mode and the refused record.
    /// Use [`RuleSet::new`] with a [`TraceRule`] to supply a different diagnostic.
    pub fn custom(rule: Rule) -> Self {
        let mode = rule.mode;
        Self(TraceRule::new(rule, move |event| {
            (
                format!("{event} violates a custom {mode:?} rule"),
                Vec::new(),
            )
        }))
    }

    /// Forbids passing a tainted value to any of `sinks` until it is declassified.
    ///
    /// Reading or receiving `tainted` data establishes taint for the same principal
    /// and handle as the candidate contact. Only declassifying that label for that
    /// principal and handle clears it. Returns one rule per sink label.
    pub fn no_contact_after_read(tainted: Value, sinks: &[Value]) -> RuleSet {
        Self::taint_rules(tainted, sinks, true)
    }

    /// Forbids a principal that has read or received `tainted` data on any handle from passing
    /// any handle to `sinks` until that handle is declassified after the latest tainted read.
    ///
    /// For an agent whose whole context may be derived from what it read, taint is a property of
    /// the principal, not of one copy; declassification still names the handle being passed.
    /// Returns one rule per sink label.
    pub fn no_contact_after_any_read(tainted: Value, sinks: &[Value]) -> RuleSet {
        Self::taint_rules(tainted, sinks, false)
    }

    /// `same_handle` scopes taint to the candidate's handle; otherwise any handle of the
    /// candidate's principal taints it.
    fn taint_rules(tainted: Value, sinks: &[Value], same_handle: bool) -> RuleSet {
        let handle_matches = || field_is(HANDLE, Comparison::Eq, Pattern::variable(HANDLE_VAR));
        let label_matches = || field_is(LABEL, Comparison::Eq, Pattern::constant(tainted.clone()));
        let taint = TestExpr::and(
            [
                Some(principal_is(Comparison::Eq)),
                same_handle.then(handle_matches),
                Some(TestExpr::or([
                    action_is(FlowAction::Read.into(), Comparison::Eq),
                    action_is(FlowAction::Receive.into(), Comparison::Eq),
                ])),
                Some(label_matches()),
            ]
            .into_iter()
            .flatten(),
        );
        let declassify = TestExpr::and([
            principal_is(Comparison::Eq),
            handle_matches(),
            action_is(FlowAction::Declassify.into(), Comparison::Eq),
            label_matches(),
        ]);
        let tail = since(taint, declassify);
        RuleSet::new(
            sinks
                .iter()
                .zip(repeat_n((tail, tainted), sinks.len()))
                .map(|(sink, (tail, tainted))| {
                    TraceRule::new(
                        Rule::new(
                            RuleMode::Forbid,
                            Head::new([
                                (PRINCIPAL, Pattern::variable(PRINCIPAL_VAR)),
                                (HANDLE, Pattern::variable(HANDLE_VAR)),
                                (ACTION, Pattern::constant(FlowAction::Contact)),
                                (LABEL, Pattern::constant(sink.clone())),
                            ]),
                            tail,
                        ),
                        move |event| {
                            let principal = display_value(event.get(PRINCIPAL));
                            let handle = event.get(HANDLE);
                            let prefix = if matches!(handle, Some(Value::Int(_))) { "$" } else { "" };
                            let handle = display_value(handle);
                            let sink = display_value(event.get(LABEL));
                            let tainted = display_value(Some(&tainted));
                            (
                                format!(
                                    "{principal} passed {prefix}{handle} to a {sink} sink after receiving {tainted} data"
                                ),
                                vec![format!(
                                    "declassify {tainted} for {principal}'s copy of {prefix}{handle}, or pass a value not derived from {tainted} data"
                                )],
                            )
                        },
                    )
                })
                .collect(),
        )
    }
}

impl From<FlowRule> for RuleSet {
    fn from(rule: FlowRule) -> Self {
        Self::new(vec![rule.0])
    }
}

#[cfg(test)]
mod tests;
