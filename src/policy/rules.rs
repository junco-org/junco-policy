//! Candidate-filtered trace policies with ordered diagnostics and optional auditing.

use std::collections::HashMap;
use std::fmt::{self, Display};

use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::History;
use history_syntax::{Head, MAX_ARITY, Pattern, Record, Rule, RuleMode};
use junco_core::HistoryError;

/// One refused event, with the violated rule's explanation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleDenial {
    /// The refused event.
    pub event: Record,
    /// The precondition it failed.
    pub failed_precondition: String,
    /// Ways to make it legal.
    pub allowed_fixes: Vec<String>,
}

impl Display for RuleDenial {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}: {}", self.event, self.failed_precondition)?;
        if !self.allowed_fixes.is_empty() {
            write!(formatter, "\n    fix: {}", self.allowed_fixes.join("; "))?;
        }
        Ok(())
    }
}

/// Rules returned by one policy constructor; [`RulePolicy::rule`] adds them in order.
#[derive(Debug)]
pub struct RuleSet {
    pub(super) rules: Vec<TraceRule>,
}

impl RuleSet {
    /// Collects a constructor's ordered trace rules.
    pub const fn new(rules: Vec<TraceRule>) -> Self {
        Self { rules }
    }

    /// Pairs `rules` with `diagnostics` in order.
    ///
    /// # Panics
    /// Panics if the counts differ.
    pub fn with_diagnostics<D>(rules: Vec<Rule>, diagnostics: impl IntoIterator<Item = D>) -> Self
    where
        D: Fn(&Record) -> (String, Vec<String>) + Send + Sync + 'static,
    {
        let diagnostics: Vec<D> = diagnostics.into_iter().collect();
        assert_eq!(rules.len(), diagnostics.len(), "one diagnostic per rule");
        Self::new(
            rules
                .into_iter()
                .zip(diagnostics)
                .map(|(rule, diagnostic)| TraceRule::new(rule, diagnostic))
                .collect(),
        )
    }
}

/// Each rule gets the generic diagnostic `"{event} violates a forbid rule"` (or `require`).
impl From<Vec<Rule>> for RuleSet {
    fn from(rules: Vec<Rule>) -> Self {
        Self::new(
            rules
                .into_iter()
                .map(|rule| {
                    let mode = match rule.mode {
                        RuleMode::Forbid => "forbid",
                        RuleMode::Require => "require",
                    };
                    TraceRule::new(rule, move |event| {
                        (format!("{event} violates a {mode} rule"), Vec::new())
                    })
                })
                .collect(),
        )
    }
}

/// Rules over records, and how their verdicts are applied to an owned history.
///
/// Unverified glue: this type is outside the Verus proofs. On top of the verified
/// `TracePolicy`/`History` it adds, exactly: (1) a `could_fire` head filter selecting the rules
/// compiled for each event; (2) one `TracePolicy` per distinct event of the batch, built from the
/// selected rules; (3) decide-then-append: a granted event is pushed to the history after its
/// decision; (4) audit mode, which also appends denied events and reports them without enforcing;
/// (5) error-to-deny: a compile or history error becomes a `Deny` decision (and a reported
/// denial, even in audit mode when the append itself failed). The verified `check_step` contract
/// covers each `TracePolicy::decide` call, not this composition.
#[derive(Debug, Default)]
pub struct RulePolicy {
    rules: Vec<TraceRule>,
    audit: bool,
}

impl RulePolicy {
    /// Creates a policy with no rules: it denies nothing.
    pub fn new() -> Self {
        Self::default()
    }

    /// Appends rules in order; the first violation supplies the diagnostic.
    #[must_use]
    pub fn rule(mut self, rules: impl Into<RuleSet>) -> Self {
        self.rules.extend(rules.into().rules);
        self
    }

    /// Reports would-be denials but appends them as granted events.
    #[must_use]
    pub const fn audit(mut self) -> Self {
        self.audit = true;
        self
    }

    fn judge(&self, history: &History, event: &Record) -> Result<TracePolicy, String> {
        let firing = self
            .rules
            .iter()
            .filter(|rule| could_fire(&rule.rule.head, event));
        // Even an empty table encodes the candidate and checks the store's field types.
        TracePolicy::new(history.store().clone(), firing.cloned())
            .map_err(|error| format!("policy does not compile: {error}"))
    }

    /// Decides a batch in order and appends grants and audit denials.
    ///
    /// Each event sees earlier committed events, including earlier calls to `check`.
    /// Every decision is passed to `observe`; enforcing denials are not appended.
    /// A rule that does not compile denies candidates selected by its head. Malformed heads
    /// and conflicting field types reach the compiler or encoder, even on a value mismatch.
    ///
    /// # Errors
    /// Returns denials in batch order. History failures are errors even in audit mode.
    pub fn check(
        &self,
        history: &mut History,
        batch: &[Record],
        mut observe: impl FnMut(&Record, &PolicyDecision),
    ) -> Result<(), Vec<RuleDenial>> {
        let mut judges = HashMap::new();
        let mut denials = Vec::new();
        for event in batch {
            let judge = judges
                .entry(event)
                .or_insert_with(|| self.judge(history, event));
            let mut decision = decide(judge, history, event);
            let mut append_failed = false;
            if (matches!(decision, PolicyDecision::Grant) || self.audit)
                && let Err(error) = history.push(event.clone())
            {
                decision = history_failure(error);
                append_failed = true;
            }
            observe(event, &decision);
            if let PolicyDecision::Deny {
                failed_precondition,
                allowed_fixes,
            } = decision
                && (!self.audit || append_failed)
            {
                denials.push(RuleDenial {
                    event: event.clone(),
                    failed_precondition,
                    allowed_fixes,
                });
            }
        }
        if denials.is_empty() {
            Ok(())
        } else {
            Err(denials)
        }
    }

    /// Decides one candidate without appending it to the history.
    ///
    /// Audit mode leaves reporting or enforcement of this returned denial to the caller.
    pub fn decide(&self, history: &History, candidate: &Record) -> Option<RuleDenial> {
        match decide(&mut self.judge(history, candidate), history, candidate) {
            PolicyDecision::Grant => None,
            PolicyDecision::Deny {
                failed_precondition,
                allowed_fixes,
            } => Some(RuleDenial {
                event: candidate.clone(),
                failed_precondition,
                allowed_fixes,
            }),
        }
    }
}

fn history_failure(error: HistoryError) -> PolicyDecision {
    PolicyDecision::Deny {
        failed_precondition: format!("policy failed: {error}"),
        allowed_fixes: Vec::new(),
    }
}

fn decide(
    judge: &mut Result<TracePolicy, String>,
    history: &History,
    event: &Record,
) -> PolicyDecision {
    match judge {
        Ok(judge) => judge.decide(history, event).unwrap_or_else(history_failure),
        Err(message) => PolicyDecision::Deny {
            failed_precondition: message.clone(),
            allowed_fixes: Vec::new(),
        },
    }
}

fn could_fire(head: &Head, event: &Record) -> bool {
    let fields = head.fields();
    if fields.len() > MAX_ARITY {
        return true;
    }
    let mut matched = true;
    for (i, (field, pattern)) in fields.iter().enumerate() {
        if fields[..i].iter().any(|(other_field, other_pattern)| {
            other_field == field
                || matches!((pattern, other_pattern),
                (Pattern::Variable(x), Pattern::Variable(y)) if x == y)
        }) {
            return true;
        }
        match (event.get(field), pattern) {
            (None, _) => matched = false,
            (Some(value), Pattern::Constant(constant)) => {
                if value.ty() != constant.ty() {
                    return true;
                }
                matched &= value == constant;
            }
            (Some(_), Pattern::Variable(_)) => {}
        }
    }
    matched
}

#[cfg(test)]
mod tests {
    use super::*;
    use history_store::Store;
    use history_syntax::{RegexExpr, Rule, RuleMode, Ty, Value};
    use std::sync::Arc;

    #[test]
    fn wrong_head_type_cannot_grant_on_a_fresh_store() {
        let rule = Rule::new(
            RuleMode::Forbid,
            Head::new([("action", Pattern::constant("read"))]),
            RegexExpr::all(),
        );
        let policy = RulePolicy::new().rule(RuleSet::new(vec![TraceRule::new(rule, |_| {
            panic!("a type conflict must not invoke a diagnostic")
        })]));
        let mut history =
            History::new(Arc::new(Store::new(&[("action", Ty::Str)]).unwrap())).unwrap();
        let candidate = Record::new([("action", Value::int(1))]);
        assert_eq!(
            policy
                .decide(&history, &candidate)
                .unwrap()
                .failed_precondition,
            "policy failed: field action holds string values, got int"
        );
        assert!(policy.check(&mut history, &[candidate], |_, _| {}).is_err());
        assert!(history.is_empty());
    }

    #[test]
    fn an_empty_policy_still_checks_records_in_audit_mode() {
        let policy = RulePolicy::new().audit();
        let mut history = History::new(Arc::new(Store::new(&[("x", Ty::Int)]).unwrap())).unwrap();
        let duplicate = Record::new([("x", Value::int(1)), ("x", Value::int(2))]);
        let error = policy.decide(&history, &duplicate).unwrap();
        let denied = policy
            .check(&mut history, &[duplicate], |_, decision| {
                assert!(matches!(decision, PolicyDecision::Deny { .. }));
            })
            .unwrap_err();
        assert_eq!(denied, [error]);
        assert!(history.is_empty());
    }
}
