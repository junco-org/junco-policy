#![deny(missing_docs)]
//! Ownership-lock policies backed by the shared `history-semantics` engine.
//!
//! [`LockPolicy`] retains the seven ownership-lock rules. [`AgentPolicy`] and [`FlowPolicy`]
//! apply classified-agent and information-flow rules to the same named [`Record`] format.
//! The DSL is in `history_syntax`, histories in `history_store`, and validators in `history_semantics`.
//!

pub mod fields;
mod model;
mod policy;

pub use history_syntax::{Record, Ty, Value};
pub use model::Action;
pub use policy::agent::{AgentAction, AgentDenial, AgentPolicy, AgentRule, AgentRuleSet};
pub use policy::flow::{FlowAction, FlowDenial, FlowPolicy, FlowRule};
pub use policy::lock::LockPolicy;
pub use policy::rules::{RuleDenial, RulePolicy, RuleSet};
