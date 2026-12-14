//! Candidate-filtered trace policies with ordered diagnostics and optional auditing.

use std::collections::HashMap;
use std::fmt::{self, Display};

use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::History;
use history_syntax::{Head, MAX_ARITY, Pattern, Record, Rule, RuleMode, TIMESTAMP, Value};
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
/// selected rules; (3) stamping incoming records with `_timestamp` when any rule has a `last`
/// window; (4) truncating leading events older than every rule's window before deciding;
/// (5) decide-then-append: a granted event is pushed to the history after its decision;
/// (6) audit mode, which also appends denied events and reports them without enforcing;
/// (7) error-to-deny: a compile or history error becomes a `Deny` decision (and a reported
/// denial, even in audit mode when the truncation or append itself failed); (8) `commit`, which
/// appends an event decided elsewhere with the same stamping and truncation. The verified
/// `check_step` contract covers each `TracePolicy::decide` call, not this composition.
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
    /// Whether a rule has a `last` window: then every incoming record is stamped.
    fn timed(&self) -> bool {
        self.rules.iter().any(|rule| rule.rule.last.is_some())
    }

    /// The oldest timestamp a decision at `event` can depend on, or `None` when a rule has
    /// no window, there are no rules, or `event` is not stamped.
    fn oldest(&self, event: &Record) -> Option<i64> {
        let mut longest = None;
        for rule in &self.rules {
            longest = longest.max(Some(rule.rule.last?));
        }
        match event.get(TIMESTAMP) {
            Some(Value::Int(now)) => Some(now.saturating_sub(i64::from(longest?))),
            _ => None,
        }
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
        let timed = self.timed();
        let mut judges = HashMap::new();
        let mut denials = Vec::new();
        for event in batch {
            let judge = judges
                .entry(event)
                .or_insert_with(|| self.judge(history, event));
            let stamped = timed.then(|| stamp(history, event));
            let event = stamped.as_ref().unwrap_or(event);
            let truncated = truncate(history, self.oldest(event));
            // A failed truncation is a history failure: reported even in audit mode, nothing appended.
            let mut append_failed = truncated.is_err();
            let mut decision = match truncated {
                Ok(()) => decide(judge, history, event),
                Err(error) => history_failure(error),
            };
            if !append_failed
                && (matches!(decision, PolicyDecision::Grant) || self.audit)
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
        let stamped = self.timed().then(|| stamp(history, candidate));
        let candidate = stamped.as_ref().unwrap_or(candidate);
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

    /// Appends an event decided elsewhere, or one no rule judges: stamped like a checked event,
    /// after evicting the events no window reaches.
    ///
    /// # Errors
    /// Returns the history failure; the event was not appended.
    pub fn commit(&self, history: &mut History, event: &Record) -> Result<(), HistoryError> {
        let stamped = self.timed().then(|| stamp(history, event));
        let event = stamped.as_ref().unwrap_or(event);
        truncate(history, self.oldest(event))?;
        history.push(event.clone())
    }
}

/// UNIX time in seconds. Unit tests set their own thread's clock.
#[cfg(not(test))]
fn clock() -> i64 {
    use std::time::{SystemTime, UNIX_EPOCH}; // scoped: unused when unit tests swap the clock
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| {
            i64::try_from(elapsed.as_secs()).unwrap_or(i64::MAX)
        })
}
#[cfg(test)]
thread_local! { pub(crate) static CLOCK: std::cell::Cell<i64> = const { std::cell::Cell::new(0) }; }
#[cfg(test)]
fn clock() -> i64 {
    CLOCK.get()
}

/// `event` as committed now: `_timestamp` is the clock's, never the caller's, and never
/// earlier than the newest committed event's.
fn stamp(history: &History, event: &Record) -> Record {
    let newest = match history
        .as_slice()
        .last()
        .and_then(|event| event.get(TIMESTAMP))
    {
        Some(Value::Int(at)) => *at,
        _ => i64::MIN,
    };
    let fields = event
        .fields()
        .iter()
        .filter(|(name, _)| name != TIMESTAMP)
        .cloned();
    Record::new(fields.chain([(TIMESTAMP.to_owned(), Value::int(clock().max(newest)))]))
}

/// Evicts leading events older than `oldest` once at least a quarter of the history is stale,
/// amortizing `History::evict`'s suffix shift to O(1) per append.
fn truncate(history: &mut History, oldest: Option<i64>) -> Result<(), HistoryError> {
    let Some(oldest) = oldest else {
        return Ok(());
    };
    let ts = history.timestamps();
    let len = ts.len();
    if len == 0 {
        return Ok(());
    }
    if history.monotonic_timestamps() {
        let probe = len / 4;
        if matches!(ts[probe], Some(at) if at >= oldest) {
            return Ok(());
        }
        let mut lo = probe + 1;
        let mut hi = len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match ts[mid] {
                Some(at) if at >= oldest => hi = mid,
                _ => lo = mid + 1,
            }
        }
        return history.evict(lo);
    }
    let old = ts
        .iter()
        .take_while(|t| !matches!(t, Some(at) if *at >= oldest))
        .count();
    history.evict(old)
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

    #[test]
    fn commit_stamps_and_evicts_like_check() {
        let rule = Rule::new(
            RuleMode::Forbid,
            Head::new([("action", Pattern::constant("edit"))]),
            RegexExpr::all(),
        )
        .within(60);
        let policy = RulePolicy::new().rule(vec![rule]);
        let mut history =
            History::new(Arc::new(Store::new(&[("action", Ty::Str)]).unwrap())).unwrap();
        let read = Record::new([("action", Value::str("read"))]);
        CLOCK.set(100);
        policy.commit(&mut history, &read).unwrap();
        assert_eq!(history.as_slice()[0].get(TIMESTAMP), Some(&Value::int(100)));
        CLOCK.set(161);
        policy.commit(&mut history, &read).unwrap();
        assert_eq!(history.len(), 1, "the first event left the 60s window");
        assert_eq!(history.as_slice()[0].get(TIMESTAMP), Some(&Value::int(161)));
    }

    #[test]
    fn truncate_amortizes_eviction_while_decide_honours_exact_window() {
        let rule = Rule::new(
            RuleMode::Require,
            Head::new([("action", Pattern::constant("edit"))]),
            RegexExpr::epsilon(),
        )
        .within(60);
        let policy = RulePolicy::new().rule(vec![rule]);
        let mut history =
            History::new(Arc::new(Store::new(&[("action", Ty::Str)]).unwrap())).unwrap();
        let read = Record::new([("action", Value::str("read"))]);
        let edit = Record::new([("action", Value::str("edit"))]);
        for i in 0..8 {
            CLOCK.set(100 + i * 10);
            policy.commit(&mut history, &read).unwrap();
        }
        assert_eq!(history.len(), 8);
        // Only 1 of 8 events is expired (< 1/4): deferred, not evicted yet.
        CLOCK.set(161);
        policy.commit(&mut history, &read).unwrap();
        assert_eq!(history.len(), 9);
        // Advance until all 8 old events are expired (>= 1/4): batch-evicted.
        CLOCK.set(240);
        policy.commit(&mut history, &read).unwrap();
        assert_eq!(history.len(), 1);
        assert_eq!(history.as_slice()[0].get(TIMESTAMP), Some(&Value::int(240)));
        // Exact window boundary still enforced by decide even before eviction fires.
        for i in 1..8 {
            CLOCK.set(240 + i * 10);
            policy.commit(&mut history, &read).unwrap();
        }
        CLOCK.set(310);
        assert!(policy.decide(&history, &edit).is_some());
        CLOCK.set(371);
        assert!(policy.decide(&history, &edit).is_none());
    }
}
