//! Information-flow rules over [`FlowEvent`] records with `principal`, `handle`, `action`, and
//! `label` fields.
//!
//! Callers record [`FlowAction::Receive`] when labeled data propagates. In `policies/flow.junco`
//! taint belongs to a principal's copy of a handle: receiving and reading both establish it, and
//! only a matching principal, handle, and label can declassify that copy. In
//! `policies/flow_any.junco` taint belongs to the principal, whatever handle it read.
//! [`tainted_contact_denial`] renders the denial of a tainted contact.

use history_syntax::{Record, Value};

use super::display_value;
use super::rules::{RuleDenial, RulePolicy};
use crate::Junco;
use crate::fields::{HANDLE, LABEL, PRINCIPAL};

/// How a principal used or changed the classification of a value.
#[derive(Junco, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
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

/// One information-flow observation: `policies/flow.junco` is written over this record.
#[derive(Junco, Clone, Debug, PartialEq, Eq)]
pub struct FlowEvent<H = String, L = String> {
    /// Principal holding the value.
    pub principal: String,
    /// The principal's handle on the value.
    pub handle: H,
    /// What the principal did with it.
    pub action: FlowAction,
    /// Label of the data read, received or declassified, or of the sink contacted.
    pub label: L,
}

/// An information-flow policy over principal-local value handles.
pub type FlowPolicy = RulePolicy;

/// A refused information-flow event and its rendered diagnostic.
pub type FlowDenial = RuleDenial;

/// The diagnostic of a rule forbidding a contact after reading or receiving `tainted` data:
/// names the principal, its handle (`$n` for an integer handle), and the sink label.
pub fn tainted_contact_denial(
    tainted: &'static str,
) -> impl Fn(&Record) -> (String, Vec<String>) + Clone + Send + Sync + 'static {
    move |event| {
        let principal = display_value(event.get(PRINCIPAL));
        let handle = event.get(HANDLE);
        let prefix = if matches!(handle, Some(Value::Int(_))) {
            "$"
        } else {
            ""
        };
        let handle = display_value(handle);
        let sink = display_value(event.get(LABEL));
        (
            format!(
                "{principal} passed {prefix}{handle} to a {sink} sink after receiving {tainted} data"
            ),
            vec![format!(
                "declassify {tainted} for {principal}'s copy of {prefix}{handle}, or pass a value not derived from {tainted} data"
            )],
        )
    }
}

#[cfg(test)]
mod tests;
