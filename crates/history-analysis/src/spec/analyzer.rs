//! Public meaning of an analyzer verdict. A declared domain requires presence; other
//! registered fields distinguish absence, known constants, and fresh values. Successful
//! registration adds exactly the fields and constants of its input. A failed operation
//! can retain a registered prefix, never constants of a conflicting type.
//!
//! `Exhausted` means search reached its graph budget. Policy queries stop at the first
//! non-`Holds` case; tail queries return a shortest counterexample across head matches.

use crate::analyzer::RuleId;
use history_syntax::{MAX_ARITY, RuleMode, spec::records::*};
use junco_core::spec::questions::*;
use junco_core::spec::semantics::{
    head_matches, lang, regex_orders, rule_constants, rule_fields, rule_orders, rule_violated_view,
};
use junco_core::verify::flatten::regex_cost;
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};

/// Domains, source rules, and equality classes observable across analyzer calls.
pub struct AnalyzerView {
    /// Declaring a domain requires the field to be present in every input record.
    pub domains: DomainsView,
    /// Successfully registered source rules, in handle order.
    pub rules: Seq<RuleView>,
    /// All distinguished present constants, including a key for each variable-only field.
    pub known: KnownView,
}

/// Present constants at a field; empty when the field is not registered.
pub open spec fn known_at(known: KnownView, k: FieldView) -> Set<ValueView> {
    if known.contains_key(k) { known[k] } else { Set::empty() }
}

/// Every registered name and constant of `a` remains distinguished in `b`.
pub open spec fn known_le(a: KnownView, b: KnownView) -> bool {
    a.dom().subset_of(b.dom()) && forall|k: FieldView| #[trigger] a.contains_key(k) ==> a[k].subset_of(b[k])
}

/// All registered field/constant pairs, excluding absence.
pub open spec fn members(known: KnownView) -> Set<(FieldView,ValueView)> {
    known.dom().map(|k: FieldView| known[k].map(|v: ValueView| (k,v))).flatten()
}

/// Pointwise membership in the flattened set of distinguished pairs.
pub proof fn lemma_members(known: KnownView)
    ensures forall|p: (FieldView,ValueView)| #[trigger] members(known).contains(p) ==
        (known.contains_key(p.0) && known[p.0].contains(p.1)),
{
    broadcast use {Set::lemma_map_contains, Set::lemma_flatten_contains};
    let row = |k: FieldView| known[k].map(|v: ValueView| (k,v));
    let sets = known.dom().map(row);
    assert forall|p: (FieldView,ValueView)| #[trigger] members(known).contains(p) ==
        (known.contains_key(p.0) && known[p.0].contains(p.1)) by {
        sets.lemma_flatten_contains(p);
        if members(known).contains(p) {
            let set = choose|s: Set<(FieldView,ValueView)>| sets.contains(s) && s.contains(p);
            let k = choose|k: FieldView| known.dom().contains(k) && row(k) == set;
            known[k].lemma_map_contains(|v: ValueView| (k,v), p);
        } else if known.contains_key(p.0) && known[p.0].contains(p.1) {
            assert(row(p.0).contains(p));
            assert(sets.contains(row(p.0)));
        }
    }
}

/// Number of positive constant IDs needed to represent the known map.
pub open spec fn known_count(known: KnownView) -> nat { members(known).len() }

/// Field-wise union, retaining keys whose value sets are empty.
pub open spec fn known_with(a: KnownView, b: KnownView) -> KnownView {
    Map::new(a.dom() + b.dom(), |f: FieldView| known_at(a,f) + known_at(b,f))
}

/// Fields and constants introduced by a successfully registered rule.
pub open spec fn rule_known(rule: RuleView) -> KnownView {
    Map::new(rule_fields(rule), |f: FieldView| constants_at(rule_constants(rule),f))
}

/// Fields and constants introduced by both sides of a tail query.
pub open spec fn tail_constants(head: HeadView, left: RegexView, right: RegexView) -> KnownView {
    known_with(rule_known(RuleView { mode: RuleMode::Forbid, head, tail: left }),
        rule_known(RuleView { mode: RuleMode::Forbid, head, tail: right }))
}

/// Known map induced solely by domain declarations.
pub open spec fn declared_sets(d: DomainsView) -> KnownView {
    Map::new(d.dom(), |k: FieldView| match d[k] { Some(vs) => vs, None => Set::empty() })
}
/// Both queried tails under one head, used to state combined type and capacity requirements.
pub open spec fn tail_rule(head: HeadView, left: RegexView, right: RegexView) -> RuleView {
    RuleView { mode: RuleMode::Forbid, head, tail: RegexView::Union(seq![left,right]) }
}


/// The declared values fit the analyzer's nonzero ID space.
pub open spec fn constructor_capacity(d: DomainsView) -> bool { known_count(declared_sets(d)) <= u32::MAX }
/// Sufficient free IDs to lower a rule, irrespective of how many constants repeat.
pub open spec fn add_rule_capacity(a: AnalyzerView, r: RuleView) -> bool {
    known_count(a.known) + MAX_ARITY + regex_cost(r.tail) <= u32::MAX
}
/// Sufficient free IDs to lower the head twice and both queried tails.
pub open spec fn query_capacity(a: AnalyzerView, left: RegexView, right: RegexView) -> bool {
    known_count(a.known) + 2 * MAX_ARITY + regex_cost(left) + regex_cost(right) <= u32::MAX
}

/// Strip owner tokens from a sequence of rule handles.
pub open spec fn ids_of(ids: Seq<RuleId>) -> Seq<nat> { ids.map_values(|id: RuleId| id@) }
/// Select installed source rules by index, preserving order and multiplicity.
pub open spec fn rules_of(a: AnalyzerView, ids: Seq<nat>) -> Seq<RuleView> {
    ids.map_values(|id: nat| a.rules[id as int])
}
/// Remove every occurrence of the specified rule index.
pub open spec fn without_rule(policy: Seq<nat>, rule: nat) -> Seq<nat> {
    policy.filter(|id: nat| id != rule)
}
/// Candidate/history pairs denied by the rule but not by the covering policy.
pub open spec fn uncovered(p: Seq<RuleView>, rule: RuleView) -> Question {
    |c: RecordView, h: Seq<RecordView>| rule_violated_view(rule,c,h) && !denies_view(p,c,h)
}
/// Matching candidates whose history belongs to the left tail but not the right.
pub open spec fn tail_fails(head: HeadView, left: RegexView, right: RegexView) -> Question {
    |c: RecordView, h: Seq<RecordView>| head_matches(head,c) && lang(left,head,c,h) && !lang(right,head,c,h)
}
/// Each undeclared field has enough fresh values for this witness.
pub open spec fn undeclared_capacity(a: AnalyzerView, cex: CexView) -> bool {
    forall|k: FieldView| a.known.contains_key(k) && domain_at(a.domains,k) is None ==>
        #[trigger] fresh_capacity(a.domains,a.known,k,fresh_used(cex,k).len())
}
/// Every admissible interpretation refutes the question; sufficient capacity guarantees one exists.
pub open spec fn counterexample_spec(a: AnalyzerView, cex: CexView, fails: Question) -> bool {
    &&& cex_wf(a.domains,a.known,cex)
    &&& forall|k: FieldView| domain_at(a.domains,k) is Some ==> #[trigger] fresh_used(cex,k) =~= ISet::empty()
    &&& forall|k: FieldView| domain_at(a.domains,k) is Some ==> #[trigger] fresh_capacity(a.domains,a.known,k,0)
    &&& every_instance(a.domains,a.known,cex,fails)
    &&& undeclared_capacity(a,cex) ==> cex_has_instance(a.domains,a.known,cex)
}
/// Coverage verdict, including minimality within the failing candidate's case.
pub open spec fn covered_spec(a: AnalyzerView, rule: nat, by: Seq<nat>, v: InclusionView) -> bool {
    let p = rules_of(a,by); let r = a.rules[rule as int];
    match v {
        InclusionView::Holds => covers(a.domains,p,r),
        InclusionView::Counterexample(cex) => counterexample_spec(a,cex,uncovered(p,r))
            && (cex_has_instance(a.domains,a.known,cex) ==> !covers(a.domains,p,r))
            && minimal_in_case(a.domains,a.known,cex,uncovered(p,r)),
        InclusionView::Exhausted => true,
    }
}
/// Removing the rule changes no decision inside the declared domains.
pub open spec fn removal_preserves_decisions(a: AnalyzerView, rule: nat, policy: Seq<nat>) -> bool {
    forall|c: RecordView,h: Seq<RecordView>| in_domains(a.domains,c,h) ==>
        #[trigger] denies_view(rules_of(a,policy),c,h) == denies_view(rules_of(a,without_rule(policy,rule)),c,h)
}
/// Candidate/history pairs that become permitted after rule removal.
pub open spec fn removal_fails(a: AnalyzerView, rule: nat, policy: Seq<nat>) -> Question {
    |c: RecordView,h: Seq<RecordView>| denies_view(rules_of(a,policy),c,h) && !denies_view(rules_of(a,without_rule(policy,rule)),c,h)
}
/// Redundancy verdict relative to all remaining rules, including repeated handles.
pub open spec fn redundant_spec(a: AnalyzerView, rule: nat, policy: Seq<nat>, v: InclusionView) -> bool {
    covered_spec(a,rule,without_rule(policy,rule),v) && match v {
        InclusionView::Holds => removal_preserves_decisions(a,rule,policy),
        InclusionView::Counterexample(cex) => policy.contains(rule) ==>
            every_instance(a.domains,a.known,cex,removal_fails(a,rule,policy))
            && (cex_has_instance(a.domains,a.known,cex) ==> !removal_preserves_decisions(a,rule,policy)),
        InclusionView::Exhausted => true,
    }
}
/// Whether `p` denies every pair denied by `q`; a witness identifies a failing rule of `q`.
pub open spec fn at_least_as_strict_spec(a: AnalyzerView, p: Seq<nat>, q: Seq<nat>, v: InclusionView) -> bool {
    let pp = rules_of(a,p); let qq = rules_of(a,q);
    match v {
        InclusionView::Holds => refines(a.domains,pp,qq),
        InclusionView::Counterexample(cex) => (exists|j: int| 0 <= j < qq.len()
            && counterexample_spec(a,cex,#[trigger] uncovered(pp,qq[j]))
            && minimal_in_case(a.domains,a.known,cex,uncovered(pp,qq[j])))
            && (cex_has_instance(a.domains,a.known,cex) ==> !refines(a.domains,pp,qq)),
        InclusionView::Exhausted => true,
    }
}
/// Tail inclusion verdict under a common head, with global shortestness on failure.
pub open spec fn tail_included_spec(a: AnalyzerView, head: HeadView, left: RegexView, right: RegexView, v: InclusionView) -> bool {
    match v {
        InclusionView::Holds => tails_included(a.domains,head,left,right),
        InclusionView::Counterexample(cex) => counterexample_spec(a,cex,tail_fails(head,left,right))
            && (cex_has_instance(a.domains,a.known,cex) ==> !tails_included(a.domains,head,left,right))
            && shortest(a.domains,cex.history.len(),tail_fails(head,left,right)),
        InclusionView::Exhausted => true,
    }
}
/// Fields some rule compares with `>`.
pub open spec fn policy_orders(rules: Seq<RuleView>) -> Set<FieldView> {
    rules.map_values(|r: RuleView| rule_orders(r).to_set()).to_set().flatten()
}
/// Fields either queried tail compares with `>`.
pub open spec fn tail_orders(left: RegexView, right: RegexView) -> Set<FieldView> {
    regex_orders(left).to_set() + regex_orders(right).to_set()
}
/// The analyzer as searched when `fs` are compared by `>`: each such field without a declared
/// domain ranges over the points of its known integers.
pub open spec fn ordered_view(a: AnalyzerView, fs: Set<FieldView>) -> AnalyzerView {
    AnalyzerView { domains: ordered_domains(a.domains, a.known, fs), known: ordered_known(a.domains, a.known, fs), rules: a.rules }
}
/// Removing the rule changes no decision on inputs holding integers at the fields of `fs`.
pub open spec fn removal_preserves_decisions_typed(fs: Set<FieldView>, a: AnalyzerView, rule: nat, policy: Seq<nat>) -> bool {
    forall|c: RecordView,h: Seq<RecordView>| in_domains(a.domains,c,h) && inputs_int(fs,c,h) ==>
        #[trigger] denies_view(rules_of(a,policy),c,h) == denies_view(rules_of(a,without_rule(policy,rule)),c,h)
}
/// Coverage decided on the ordered view. `Holds` extends to every input in the declared domains that
/// holds integers at the `>`-compared fields; an instance of a witness refutes that.
pub open spec fn covered_verdict(a: AnalyzerView, rule: nat, by: Seq<nat>, v: InclusionView) -> bool {
    let fs = policy_orders(a.rules); let o = ordered_view(a, fs);
    let p = rules_of(a,by); let r = a.rules[rule as int];
    covered_spec(o,rule,by,v) && match v {
        InclusionView::Holds => covers_typed(fs,a.domains,p,r),
        InclusionView::Counterexample(cex) => cex_has_instance(o.domains,o.known,cex) ==> !covers_typed(fs,a.domains,p,r),
        InclusionView::Exhausted => true,
    }
}
/// Redundancy decided on the ordered view, extended to inputs as in `covered_verdict`.
pub open spec fn redundant_verdict(a: AnalyzerView, rule: nat, policy: Seq<nat>, v: InclusionView) -> bool {
    let fs = policy_orders(a.rules); let o = ordered_view(a, fs);
    covered_verdict(a,rule,without_rule(policy,rule),v) && redundant_spec(o,rule,policy,v) && match v {
        InclusionView::Holds => removal_preserves_decisions_typed(fs,a,rule,policy),
        InclusionView::Counterexample(cex) => policy.contains(rule) && cex_has_instance(o.domains,o.known,cex)
            ==> !removal_preserves_decisions_typed(fs,a,rule,policy),
        InclusionView::Exhausted => true,
    }
}
/// Refinement decided on the ordered view, extended to inputs as in `covered_verdict`.
pub open spec fn at_least_as_strict_verdict(a: AnalyzerView, p: Seq<nat>, q: Seq<nat>, v: InclusionView) -> bool {
    let fs = policy_orders(a.rules); let o = ordered_view(a, fs);
    at_least_as_strict_spec(o,p,q,v) && match v {
        InclusionView::Holds => refines_typed(fs,a.domains,rules_of(a,p),rules_of(a,q)),
        InclusionView::Counterexample(cex) => cex_has_instance(o.domains,o.known,cex)
            ==> !refines_typed(fs,a.domains,rules_of(a,p),rules_of(a,q)),
        InclusionView::Exhausted => true,
    }
}
/// Tail inclusion decided on the view ordered by the tails' `>`-compared fields.
pub open spec fn tail_included_verdict(a: AnalyzerView, head: HeadView, left: RegexView, right: RegexView, v: InclusionView) -> bool {
    let fs = tail_orders(left,right); let o = ordered_view(a, fs);
    tail_included_spec(o,head,left,right,v) && match v {
        InclusionView::Holds => tails_included_typed(fs,a.domains,head,left,right),
        InclusionView::Counterexample(cex) => cex_has_instance(o.domains,o.known,cex)
            ==> !tails_included_typed(fs,a.domains,head,left,right),
        InclusionView::Exhausted => true,
    }
}
} // verus!
