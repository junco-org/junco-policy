//! Ownership locks expressed as a native trace policy over `history-semantics`.
//!
//! A resource has two independent claims, each folded from committed history:
//!
//! - its **owner**: the principal of the last `edit`, cleared by `release` and `remove`;
//! - its **last reader**: the principal of the last `read`, cleared only by `remove`.
//!
//! `edit` and `remove` are denied while another principal owns the resource or last read it;
//! `release` is denied only while another principal owns it. `read` always grants. A foreign
//! `edit` also blocks `edit` and `remove` until the acting principal reads the resource again;
//! `release` does not restore freshness, and `remove` resets it. Owner denials precede freshness
//! and reader denials. [`LockPolicy`] compiles this seven-rule table (`policies/lock.junco`) once
//! and retains its evaluator caches and a per-resource claim table, so denial text costs the
//! events appended since the last denial.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::{Arc, LazyLock};

use history_semantics::PolicyDecision;
use history_semantics::policy::{CompiledPolicy, PolicyRule};
use history_store::{History, Store};
use history_syntax::{Record, Rule, Value};
use junco_core::{CompileError, HistoryError};

use super::display_value;
use crate::fields::{ACTION, PRINCIPAL, RESOURCE};
use crate::{JuncoParser, LockEvent};

/// Everything a lock denial renders from.
struct LockContext {
    principal: String,
    resource: String,
    action: String,
    owner: String,
    reader: String,
}

fn owner_denial(context: &LockContext) -> (String, Vec<String>) {
    let LockContext {
        principal: p,
        resource: r,
        action,
        owner: q,
        ..
    } = context;
    (
        format!("{r} is owned by {q}; {p} may read it but may not {action} it"),
        vec![format!("{q} release {r}")],
    )
}

fn reader_denial(context: &LockContext) -> (String, Vec<String>) {
    let LockContext {
        principal: p,
        resource: r,
        action,
        reader: s,
        ..
    } = context;
    (
        format!("{r} was last read by {s}; {p} must read it before it may {action} it"),
        vec![format!("{p} read {r}")],
    )
}

fn stale_denial(context: &LockContext) -> (String, Vec<String>) {
    let LockContext {
        principal: p,
        resource: r,
        action,
        ..
    } = context;
    (
        format!(
            "{r} was modified by another principal; {p} must read it again before it may {action} it"
        ),
        vec![format!("{p} read {r}")],
    )
}

static LOCK_RULES: LazyLock<Vec<Rule>> = LazyLock::new(|| {
    JuncoParser::from_str::<LockEvent>(include_str!("../../../policies/lock.junco"))
        .expect("lock.junco is a well-typed policy")
});

type Denial = fn(&LockContext) -> (String, Vec<String>);

/// The lock table: owner cells first, so the owner diagnostic wins.
fn lock_rules() -> Vec<PolicyRule<LockContext>> {
    let denials: [Denial; 7] = [
        owner_denial,
        owner_denial,
        owner_denial,
        stale_denial,
        stale_denial,
        reader_denial,
        reader_denial,
    ];
    let rules = LOCK_RULES.clone();
    assert_eq!(rules.len(), denials.len(), "one denial per lock rule");
    rules
        .into_iter()
        .zip(denials)
        .map(|(rule, denial)| PolicyRule {
            rule,
            diagnostic: Box::new(denial),
        })
        .collect()
}

/// Indices in the committed prefix; the history already owns the principal values.
#[derive(Clone, Copy, Default)]
struct Claims {
    owner: Option<usize>,
    reader: Option<usize>,
}

/// Per-resource claims folded from one history's committed prefix, resumed across denials.
///
/// `(id, revision)` names an append-only prefix family (truncation bumps the revision, ids are
/// never reused), so a matching key folds only `events[consumed..]`; anything else refolds
/// from the start. The reset state is correct for every history, so no `Option` is needed.
#[derive(Default)]
struct ClaimTable {
    key: (usize, u64),
    consumed: usize,
    claims: HashMap<Value, Claims>,
}

impl ClaimTable {
    /// Catches up on `history` and returns `resource`'s claims, for diagnostics only — grant and
    /// deny are entirely trace-policy driven. The arms MUST stay in lockstep with the languages.
    fn claims(&mut self, history: &History, resource: Option<&Value>) -> Claims {
        let key = (history.id(), history.numeric().revision());
        if self.key != key {
            self.key = key;
            self.consumed = 0;
            self.claims.clear();
        }
        for (i, event) in history.as_slice().iter().enumerate().skip(self.consumed) {
            let (Some(key), Some(Value::Str(action)), Some(_)) =
                (event.get(RESOURCE), event.get(ACTION), event.get(PRINCIPAL))
            else {
                continue;
            };
            match action.as_str() {
                "read" | "edit" => {
                    let claims = match self.claims.get_mut(key) {
                        Some(claims) => claims,
                        None => self.claims.entry(key.clone()).or_default(),
                    };
                    if action == "read" {
                        claims.reader = Some(i);
                    } else {
                        claims.owner = Some(i);
                    }
                }
                "release" => {
                    if let Some(claims) = self.claims.get_mut(key) {
                        claims.owner = None;
                    }
                }
                "remove" => {
                    self.claims.remove(key);
                }
                _ => {}
            }
        }
        self.consumed = history.len();
        resource
            .and_then(|key| self.claims.get(key))
            .copied()
            .unwrap_or_default()
    }
}

fn lock_context(claims: Claims, history: &History, candidate: &Record) -> LockContext {
    let name = |index: Option<usize>| {
        index
            .and_then(|i| history.as_slice()[i].get(PRINCIPAL))
            .map_or_else(
                || "another principal".to_owned(),
                |value| display_value(Some(value)).to_string(),
            )
    };
    LockContext {
        principal: display_value(candidate.get(PRINCIPAL)).to_string(),
        resource: display_value(candidate.get(RESOURCE)).to_string(),
        action: display_value(candidate.get(ACTION)).to_string(),
        owner: name(claims.owner),
        reader: name(claims.reader),
    }
}

/// Compiled ownership-lock trace policy reusable across candidate decisions.
///
/// [`LockPolicy::decide`] accepts an externally owned committed [`History`] in the same store.
/// Decisions do not append events; the caller records successful operations explicitly.
pub struct LockPolicy {
    // Both callbacks in `decide` are private: neither can re-enter this borrow.
    state: RefCell<(CompiledPolicy<LockContext>, ClaimTable)>,
}

impl LockPolicy {
    /// Builds and compiles the static lock policy in `store`.
    pub fn new(store: Arc<Store>) -> Result<Self, CompileError> {
        Ok(Self {
            state: RefCell::new((
                CompiledPolicy::new(store, lock_rules())?,
                ClaimTable::default(),
            )),
        })
    }

    /// Decides one candidate against `history`, reusing the compiled table and evaluator caches.
    pub fn decide(
        &self,
        history: &History,
        candidate: &Record,
    ) -> Result<PolicyDecision, HistoryError> {
        let (compiled, claims) = &mut *self.state.borrow_mut();
        compiled.decide(history, candidate, || {
            lock_context(
                claims.claims(history, candidate.get(RESOURCE)),
                history,
                candidate,
            )
        })
    }
}

#[cfg(test)]
mod tests;
