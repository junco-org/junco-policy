#![deny(missing_docs)]
//! Ownership-lock, agent and information-flow policies backed by the shared `history-semantics`
//! engine.
//!
//! Policies are written in the `.junco` syntax ([`JuncoParser`]) over a record type that derives
//! [`Junco`](trait@Junco): [`LockEvent`] for `policies/lock.junco`, which [`LockPolicy`] compiles,
//! [`AgentEvent`] for classified-agent rules such as `policies/coding.junco`, and [`FlowEvent`]
//! for information-flow rules such as `policies/flow.junco`. [`AgentPolicy`] and [`FlowPolicy`]
//! apply parsed rules to the same named [`Record`] format. The rule AST is in `history_syntax`,
//! histories in `history_store`, and validators in `history_semantics`.
//!

extern crate self as junco_policy;

pub mod fields;
mod model;
mod policy;
pub mod syntax;

pub use history_syntax::{Record, Ty, Value};
pub use model::{Action, LockEvent};
pub use policy::agent::{AgentAction, AgentDenial, AgentEvent, AgentPolicy};
pub use policy::flow::{FlowAction, FlowDenial, FlowEvent, FlowPolicy, tainted_contact_denial};
pub use policy::lock::LockPolicy;
pub use policy::rules::{RuleDenial, RulePolicy, RuleSet};
pub use syntax::{Junco, JuncoError, JuncoParser, JuncoValue};
