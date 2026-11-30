//! Agent policies: past-time rules over classified observations of what agents did.
//!
//! [`crate::LockPolicy`] speaks about exact resources. An agent policy speaks about *classes*: the
//! caller classifies every concrete resource it observes — a path read
//! or written, a program run, a peer contacted — and logs its `class` in a [`Record`]. Its
//! [`AgentRule`]s are past-regexes over that classified log, so a rule such as "no external peer
//! once this principal has read a secret" stays one rule however many secrets and peers there are.
//!
//! | Observation | Action | Resource |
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
//! data and logs [`AgentAction::Receive`] when data moves; [`AgentRule::no_contact_after_read`]
//! treats receiving the class like reading it.

use std::fmt::{self, Display};
use std::iter::repeat_n;
use std::str::FromStr;

use history_semantics::TraceRule;
use history_semantics::policy::{PRINCIPAL_VAR, action_is, field_is, principal_is};
use history_syntax::{
    Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};

use super::rules::{RuleDenial, RulePolicy, RuleSet};
use super::{display_value, ever, since};
use crate::fields::{ACTION, CLASS, PRINCIPAL};

/// What an observation did to the resource of its class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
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

impl AgentAction {
    /// String stored in a classified record's `action` field.
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Create => "create",
            Self::Edit => "edit",
            Self::Remove => "remove",
            Self::Run => "run",
            Self::Contact => "contact",
            Self::Approve => "approve",
            Self::Receive => "receive",
            Self::Declassify => "declassify",
        }
    }
}

impl Display for AgentAction {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl From<AgentAction> for Value {
    fn from(action: AgentAction) -> Self {
        Value::str(action.as_str())
    }
}

impl FromStr for AgentAction {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "read" => Ok(Self::Read),
            "create" => Ok(Self::Create),
            "edit" => Ok(Self::Edit),
            "remove" => Ok(Self::Remove),
            "run" => Ok(Self::Run),
            "contact" => Ok(Self::Contact),
            "approve" => Ok(Self::Approve),
            "receive" => Ok(Self::Receive),
            "declassify" => Ok(Self::Declassify),
            other => Err(format!("invalid action: {other:?}")),
        }
    }
}

/// One refused classified observation, with the violated rule's explanation.
pub type AgentDenial = RuleDenial;

/// Ordered rules over classified observations, with optional auditing.
pub type AgentPolicy = RulePolicy;

/// The ordered rules produced by an [`AgentRule`] constructor.
pub type AgentRuleSet = RuleSet;

/// One rule of an [`AgentPolicy`]: a past-regex over classified observations, with the diagnostic
/// its violation renders.
#[derive(Clone, Debug)]
pub struct AgentRule(TraceRule);

fn class_is(class: Value) -> TestExpr {
    field_is(CLASS, Comparison::Eq, Pattern::constant(class))
}

fn principal(event: &Record) -> &dyn Display {
    display_value(event.get(PRINCIPAL))
}

fn class(event: &Record) -> &dyn Display {
    display_value(event.get(CLASS))
}

/// The acting principal changed a resource of `class`: created, modified or removed it.
fn changed_by_p(class: Value) -> TestExpr {
    TestExpr::and([
        principal_is(Comparison::Eq),
        class_is(class),
        TestExpr::or(CHANGES.map(|action| action_is(action.into(), Comparison::Eq))),
    ])
}

/// Approval is global; declassification is specific to the principal holding the data.
fn approval_of(class: Value) -> TestExpr {
    TestExpr::and([
        action_is(AgentAction::Approve.into(), Comparison::Eq),
        class_is(class),
    ])
}

#[derive(Clone, Copy)]
enum Scope {
    Global,
    Principal,
}

impl Scope {
    fn forbid(self, action: AgentAction, class: Value, tail: RegexExpr) -> Rule {
        let principal =
            matches!(self, Self::Principal).then(|| (PRINCIPAL, Pattern::variable(PRINCIPAL_VAR)));
        let fields = [
            (ACTION, Pattern::constant(action)),
            (CLASS, Pattern::constant(class)),
        ];
        Rule::new(
            RuleMode::Forbid,
            Head::new(fields.into_iter().chain(principal)),
            tail,
        )
    }
}

/// The actions that change a resource.
const CHANGES: [AgentAction; 3] = [AgentAction::Create, AgentAction::Edit, AgentAction::Remove];

impl AgentRule {
    /// A caller-built rule over the classified vocabulary in the module docs.
    pub const fn custom(rule: TraceRule) -> Self {
        Self(rule)
    }

    /// One rule per action in `actions`, each forbidding that action on `class` when `tail`
    /// holds, with the diagnostic `render` builds from the refused event.
    fn per_action<const N: usize>(
        scope: Scope,
        actions: [AgentAction; N],
        class: Value,
        tail: RegexExpr,
        render: impl Fn(&Record) -> (String, Vec<String>) + Clone + Send + Sync + 'static,
    ) -> AgentRuleSet {
        AgentRuleSet::new(
            actions
                .into_iter()
                .zip(repeat_n((class, tail, render), N))
                .map(|(action, (class, tail, render))| {
                    TraceRule::new(scope.forbid(action, class, tail), render)
                })
                .collect(),
        )
    }

    /// No peer of any of `peers` once the same principal has read a resource of `secret`, or
    /// received its data from another principal, unless an operator has since declassified
    /// `secret` for that principal.
    pub fn no_contact_after_read(secret: Value, peers: &[Value]) -> AgentRuleSet {
        let read = TestExpr::and([
            principal_is(Comparison::Eq),
            TestExpr::or([
                action_is(AgentAction::Read.into(), Comparison::Eq),
                action_is(AgentAction::Receive.into(), Comparison::Eq),
            ]),
            class_is(secret.clone()),
        ]);
        let reset = TestExpr::and([
            principal_is(Comparison::Eq),
            action_is(AgentAction::Declassify.into(), Comparison::Eq),
            class_is(secret.clone()),
        ]);
        let tail = since(read, reset);
        AgentRuleSet::new(
            peers
                .iter()
                .zip(repeat_n((tail, secret), peers.len()))
                .map(|(peer, (tail, secret))| {
                    TraceRule::new(Scope::Principal.forbid(AgentAction::Contact, peer.clone(), tail), move |event| {
                        let peer = class(event);
                        let secret = display_value(Some(&secret));
                        (
                            format!(
                                "{} contacted an {peer} peer after reading {secret} data",
                                principal(event)
                            ),
                            vec![format!(
                                "contact {peer} peers only from a principal that has not read {secret}"
                            )],
                        )
                    })
                })
                .collect(),
        )
    }

    /// No peer of class `peer` at all.
    pub fn no_network(peer: Value) -> AgentRuleSet {
        Self::per_action(
            Scope::Global,
            [AgentAction::Contact],
            peer,
            RegexExpr::all(),
            |event| {
                (
                    format!(
                        "{} contacted a forbidden {} peer",
                        principal(event),
                        class(event)
                    ),
                    Vec::new(),
                )
            },
        )
    }

    /// `class` can never be declassified: an operator's declassification of it for any principal
    /// is refused.
    pub fn undeclassifiable(label: Value) -> AgentRuleSet {
        Self::per_action(
            Scope::Global,
            [AgentAction::Declassify],
            label,
            RegexExpr::all(),
            |event| {
                (
                    format!(
                        "{} cannot be declassified for {}",
                        class(event),
                        principal(event)
                    ),
                    Vec::new(),
                )
            },
        )
    }

    /// Changing (creating, modifying or removing) a resource of `class` requires an earlier
    /// operator approval of `class`.
    pub fn requires_approval(label: Value) -> AgentRuleSet {
        let unapproved = RegexExpr::complement(ever(approval_of(label.clone())));
        Self::per_action(Scope::Global, CHANGES, label, unapproved, |event| {
            let class = class(event);
            (
                format!(
                    "{} may not change {class} resources without approval",
                    principal(event)
                ),
                vec![format!("an operator approves {class}")],
            )
        })
    }

    /// Once a principal has changed a resource of `edited`, it may not change one of `locked`
    /// until an operator approves `locked`. With `(src, tests)`: no editing tests to make changed
    /// code pass.
    pub fn locked_after(edited: Value, locked: Value) -> AgentRuleSet {
        let tail = since(changed_by_p(edited.clone()), approval_of(locked.clone()));
        Self::per_action(Scope::Principal, CHANGES, locked, tail, move |event| {
            let locked = class(event);
            let edited = display_value(Some(&edited));
            (
                format!(
                    "{} changed {edited} resources, so it may not also change {locked} resources",
                    principal(event)
                ),
                vec![format!("an operator approves {locked}")],
            )
        })
    }

    /// Once a principal ran a program of any of `programs`, it may not change resources of the
    /// `protected` classes until an operator approves that class.
    pub fn tainted_by_run(programs: &[Value], protected: &[Value]) -> AgentRuleSet {
        let ran = TestExpr::and([
            principal_is(Comparison::Eq),
            action_is(AgentAction::Run.into(), Comparison::Eq),
            TestExpr::or(programs.iter().cloned().map(class_is)),
        ]);
        let names = programs
            .iter()
            .map(|program| display_value(Some(program)).to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let mut rules = AgentRuleSet::new(Vec::new());
        for (protected_class, (ran, names)) in protected
            .iter()
            .zip(repeat_n((ran, names), protected.len()))
        {
            let tail = since(ran, approval_of(protected_class.clone()));
            rules.rules.extend(
                Self::per_action(
                    Scope::Principal,
                    CHANGES,
                    protected_class.clone(),
                    tail,
                    move |event| {
                        let class = class(event);
                        (
                            format!(
                                "{} ran {names} and may not then change {class} resources",
                                principal(event)
                            ),
                            vec![format!("an operator approves {class}")],
                        )
                    },
                )
                .rules,
            );
        }
        rules
    }

    /// Resources of `class` may be created but never modified or removed.
    pub fn append_only(label: Value) -> AgentRuleSet {
        Self::per_action(
            Scope::Global,
            [AgentAction::Edit, AgentAction::Remove],
            label,
            RegexExpr::all(),
            |event| {
                (
                    format!(
                        "{} resources are append-only; {} may only create them",
                        class(event),
                        principal(event)
                    ),
                    Vec::new(),
                )
            },
        )
    }

    /// A principal may remove at most `limit` resources between operator approvals of
    /// `approval`.
    pub fn deletion_budget(limit: usize, approval: Value) -> AgentRuleSet {
        let deletion = TestExpr::and([
            principal_is(Comparison::Eq),
            action_is(AgentAction::Remove.into(), Comparison::Eq),
        ]);
        let quiet = RegexExpr::complement(ever(approval_of(approval.clone())));
        let mut tail = vec![RegexExpr::all()];
        for (deletion, quiet) in repeat_n((RegexExpr::test(deletion), quiet), limit) {
            tail.push(deletion);
            tail.push(quiet);
        }
        let rule = Rule::new(
            RuleMode::Forbid,
            Head::new([
                (PRINCIPAL, Pattern::variable(PRINCIPAL_VAR)),
                (ACTION, Pattern::constant(AgentAction::Remove)),
            ]),
            RegexExpr::concat(tail),
        );
        AgentRuleSet::new(vec![TraceRule::new(rule, move |event| {
            (
                format!(
                    "{} exceeded its budget of {limit} removals",
                    principal(event)
                ),
                vec![format!(
                    "an operator approves {}",
                    display_value(Some(&approval))
                )],
            )
        })])
    }
}

impl From<AgentRule> for AgentRuleSet {
    fn from(rule: AgentRule) -> Self {
        Self::new(vec![rule.0])
    }
}

#[cfg(test)]
mod tests;
