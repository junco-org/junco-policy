//! Field names shared by the built-in lock, agent, and information-flow policies.

/// Actor making the request.
pub const PRINCIPAL: &str = "principal";
/// Operation being requested or recorded.
pub const ACTION: &str = "action";
/// Resource whose ownership and reader claims are checked.
pub const RESOURCE: &str = "resource";
/// Caller-assigned resource classification.
pub const CLASS: &str = "class";
/// Identity of one value in a principal's dataflow history.
pub const HANDLE: &str = "handle";
/// Classification attached to a value or destination in a flow record.
pub const LABEL: &str = "label";
/// Implicit arrival-time field: UNIX seconds, written when a record is committed.
pub use history_syntax::TIMESTAMP;
