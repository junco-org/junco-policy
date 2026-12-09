//! Agent policies: past-time rules over classified observations of what agents did.
//!
//! [`crate::LockPolicy`] speaks about exact resources. An agent policy speaks about *classes*: the
//! caller classifies every concrete resource it observes — a path read
//! or written, a program run, a peer contacted — and logs its `class` in an [`AgentEvent`]
//! record. Its rules are `.junco` past-regexes over that classified log, so a rule such as "no
//! external peer once this principal has read a secret" stays one rule however many secrets and
//! peers there are. `policies/coding.junco` is a complete example.
//!
//! | Observation | Action | Class |
//! | --- | --- | --- |
//! | read of a resource | [`AgentAction::Read`] | its class |
//! | creation of a resource | [`AgentAction::Create`] | its class |
//! | modification of a resource | [`AgentAction::Edit`] | its class |
//! | removal of a resource | [`AgentAction::Remove`] | its class |
//! | program run | [`AgentAction::Run`] | its class (for example its basename) |
//! | peer contacted | [`AgentAction::Contact`] | the peer's class |
//! | operator approval | [`AgentAction::Approve`] | the approved label |
//! | data of a propagated class received from another principal | [`AgentAction::Receive`] | the class |
//! | operator declassification of what the principal holds | [`AgentAction::Declassify`] | the class |
//!
//! [`AgentPolicy::check`] decides and appends a batch of candidates to a log the caller owns;
//! [`AgentPolicy::decide`] decides one candidate as it happens. Both compile only the rules whose
//! head can match a candidate.
//!
//! Rules follow the principal that read a class. The caller tracks which principals hold such
//! data and logs [`AgentAction::Receive`] when data moves; a rule that should treat receiving the
//! class like reading it names both actions.

use super::rules::{RuleDenial, RulePolicy};
use crate::Junco;

/// What an observation did to the resource of its class.
#[derive(Junco, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AgentAction {
    /// Read an existing resource.
    Read,
    /// Created a resource.
    Create,
    /// Modified an existing resource.
    Edit,
    /// Removed a resource.
    Remove,
    /// Ran a program.
    Run,
    /// Contacted a peer.
    Contact,
    /// An operator approved a label.
    Approve,
    /// Received data of a propagated class from another principal.
    Receive,
    /// An operator declassified a class the principal holds.
    Declassify,
}

/// One classified observation: `policies/coding.junco` is written over this record.
#[derive(Junco, Clone, Debug, PartialEq, Eq)]
pub struct AgentEvent<C = String> {
    /// Principal that acted.
    pub principal: String,
    /// What it did.
    pub action: AgentAction,
    /// Class of the resource, program, peer or label it acted on.
    pub class: C,
}

/// One refused classified observation, with the violated rule's explanation.
pub type AgentDenial = RuleDenial;

/// Ordered rules over classified observations, with optional auditing.
pub type AgentPolicy = RulePolicy;

#[cfg(test)]
mod tests;
