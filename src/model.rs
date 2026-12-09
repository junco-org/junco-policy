//! Ownership-lock action values and the lock record type used by the built-in policy.

use crate::Junco;

/// Ownership-lock capability action.
#[derive(Junco, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Action {
    /// Observe resource contents; takes the resource's read claim.
    Read,
    /// Modify resource contents; acquires ownership of the resource.
    Edit,
    /// Relinquish ownership of the resource; the read claim is untouched.
    Release,
    /// An observed successful removal of the resource's name; clears ownership and read claim.
    Remove,
}

/// One lock operation: `policies/lock.junco` is written over this record.
#[derive(Junco, Clone, Debug, PartialEq, Eq)]
pub struct LockEvent<P = String, R = String> {
    /// Principal performing the operation.
    pub principal: P,
    /// The operation.
    pub action: Action,
    /// Resource operated on.
    pub resource: R,
}
