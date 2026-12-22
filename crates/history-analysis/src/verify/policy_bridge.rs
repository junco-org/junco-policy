//! Transfer of numeric policy answers to arbitrary records and sparse symbolic instances.

pub(crate) use super::record_numeric::pair_covered;
use super::{
    self as views, frontend::*, reconstruction as slots, record_numeric as coding,
    search_exec as exec,
};
use crate::analyzer::{Constants, Counterexample, PolicyAnalyzer};
use crate::constraint::{Constraint, Letter};
use crate::spec::analyzer::{
    AnalyzerView, at_least_as_strict_spec, counterexample_spec, covered_spec, ordered_view,
    policy_orders, rules_of, uncovered, undeclared_capacity,
};
use history_semantics::verify::refinement::{
    encoding, implementation as imp, inclusion, search, semantics,
};
use history_syntax::spec::records::*;
use history_syntax::{MAX_ARITY, Rule, Ty, Value};
use junco_core::compile::{FieldResolver, lemma_registry_at, lemma_registry_named, registry_names};
use junco_core::flat::FlatPair;
use junco_core::kernel::verify as model;
use junco_core::spec::questions::*;
use junco_core::spec::semantics::rule_violated_view;
use junco_core::verify::history_specs::{self as kernel, EventView, Subst};
use junco_core::verify::{capacity, encoding as enc, record_language as rec};
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::map::group_map_lemmas, vstd::set::group_set_lemmas};

/// `p` is the total form of the compiled `p0` (`total_of`), and `n` searches it.
pub(crate) open spec fn rule_bridge_wf(c: Constants, rule: Rule, p0: FlatPair<u64>, p: FlatPair<u64>, n: encoding::NRule) -> bool {
    rec::compiled(rule,p0,c.registry.fields(),views::constant_book(c)) && total_of(p0,p)
        && p.head@.len() == MAX_ARITY && encoding::represents(n,rule.mode,p)
}

pub(crate) open spec fn policy_bridge_wf(c: Constants, rules: Seq<Rule>, templates0: Seq<FlatPair<u64>>,
    templates: Seq<FlatPair<u64>>, ns: Seq<encoding::NRule>) -> bool {
    rules.len() == templates0.len() && rules.len() == templates.len() && rules.len() == ns.len() && forall|i:int| 0 <= i < rules.len() ==>
        rule_bridge_wf(c,#[trigger] rules[i],templates0[i],templates[i],ns[i])
}

pub(crate) open spec fn rule_views(rules: Seq<Rule>) -> Seq<RuleView> { rules.map_values(|rule:Rule| rule@) }

pub(crate) proof fn lemma_rule_violated(c: Constants, rule: Rule, p0: FlatPair<u64>, p: FlatPair<u64>, n: encoding::NRule,
    codes: coding::NatCoding, q: RecordView, h: Seq<RecordView>)
    requires constants_wf(c), rule_bridge_wf(c,rule,p0,p,n), pair_covered(c,codes,q,h), coding::pair_order_ready(c,p,q,h),
    ensures rule_violated_view(rule@,q,h) == encoding::n_rule_denies(n,codes.theta,codes.w),
{ coding::lemma_source_language(rule,p0,p,c,codes,q,h); }

pub(crate) proof fn lemma_policy_denies(c: Constants, rules: Seq<Rule>, ps0: Seq<FlatPair<u64>>, ps: Seq<FlatPair<u64>>,
    ns: Seq<encoding::NRule>, codes: coding::NatCoding, q: RecordView, h: Seq<RecordView>)
    requires constants_wf(c), policy_bridge_wf(c,rules,ps0,ps,ns), pair_covered(c,codes,q,h),
        forall|i:int| 0 <= i < ps.len() ==> coding::pair_order_ready(c,#[trigger] ps[i],q,h),
    ensures denies_view(rule_views(rules),q,h) == encoding::n_policy_denies(ns,codes.theta,codes.w),
{
    assert forall|i:int| 0 <= i < rules.len() implies rule_violated_view(rule_views(rules)[i],q,h) ==
        encoding::n_rule_denies(ns[i],codes.theta,codes.w) by { lemma_rule_violated(c,rules[i],ps0[i],ps[i],ns[i],codes,q,h); }
}

/// The padding parameter lets case-local minimality reuse the witness's unused candidate
/// slots, without attributing phantom fields to a record or constraining its real fields.
pub(crate) open spec fn policy_ordered(a: PolicyAnalyzer, ps: Seq<FlatPair<u64>>) -> bool {
    forall|i:int| 0 <= i < ps.len() ==> pair_ordered(a,#[trigger] ps[i])
}

/// Records within the declared domains are order-ready for a rule and the policy it is compared with.
pub(crate) proof fn lemma_policy_order_ready(a: PolicyAnalyzer, lp: FlatPair<u64>, ps: Seq<FlatPair<u64>>, q: RecordView, h: Seq<RecordView>)
    requires analyzer_state_wf(a), in_domains(a@.domains,q,h), pair_ordered(a,lp), policy_ordered(a,ps),
    ensures coding::pair_order_ready(a.constants,lp,q,h),
        forall|i:int| 0 <= i < ps.len() ==> coding::pair_order_ready(a.constants,#[trigger] ps[i],q,h),
{
    coding::lemma_pair_order_ready(a,lp,q,h);
    assert forall|i:int| 0 <= i < ps.len() implies coding::pair_order_ready(a.constants,#[trigger] ps[i],q,h) by {
        coding::lemma_pair_order_ready(a,ps[i],q,h);
    }
}

pub(crate) proof fn lemma_pair_in_domains_with_padding(a: PolicyAnalyzer, q: RecordView, h: Seq<RecordView>, pad: Subst) -> (codes: coding::NatCoding)
    requires analyzer_state_wf(a), in_domains(a@.domains,q,h), kernel::event_wf(pad,MAX_ARITY as nat),
    ensures pair_covered(a.constants,codes,q,h), codes.w.len() == h.len(),
        encoding::n_theta_ok(views::ndomains(a.universes),codes.theta), encoding::n_history_in(views::ndomains(a.universes),codes.w),
        forall|k:int| a.constants.registry.fields().len() <= k < MAX_ARITY ==> #[trigger] codes.theta[k] == pad[k],
{
    coding::lemma_in_domains_total(a,q,h);
    let codes = coding::lemma_pair_embedding(a.constants,q,h,pad);
    coding::lemma_domain_event(a,q,codes.theta);
    assert forall|i:int| 0 <= i < h.len() implies encoding::n_event_in(views::ndomains(a.universes),#[trigger] codes.w[i]) by {
        assert(event_in(a@.domains,h[i]));
        coding::lemma_domain_event(a,h[i],codes.w[i]);
    }
    codes
}

pub(crate) proof fn lemma_pair_in_domains(a: PolicyAnalyzer, q: RecordView, h: Seq<RecordView>) -> (codes: coding::NatCoding)
    requires analyzer_state_wf(a), in_domains(a@.domains,q,h),
    ensures pair_covered(a.constants,codes,q,h), codes.w.len() == h.len(),
        encoding::n_theta_ok(views::ndomains(a.universes),codes.theta), encoding::n_history_in(views::ndomains(a.universes),codes.w),
{
    lemma_pair_in_domains_with_padding(a,q,h,Seq::new(MAX_ARITY as nat,|_:int| 0nat))
}

pub(crate) proof fn lemma_policy_covers(a: PolicyAnalyzer, left: Rule, lp0: FlatPair<u64>, lp: FlatPair<u64>, ln: encoding::NRule,
    by: Seq<Rule>, ps0: Seq<FlatPair<u64>>, ps: Seq<FlatPair<u64>>, ns: Seq<encoding::NRule>)
    requires analyzer_state_wf(a), rule_bridge_wf(a.constants,left,lp0,lp,ln), policy_bridge_wf(a.constants,by,ps0,ps,ns),
        inclusion::n_covers(views::ndomains(a.universes),ns,ln), pair_ordered(a,lp), policy_ordered(a,ps),
    ensures covers(Set::empty(), a@.domains,rule_views(by),left@),
{
    assert forall|q:RecordView,h:Seq<RecordView>| in_domains(a@.domains,q,h) && #[trigger] rule_violated_view(left@,q,h) implies
        denies_view(rule_views(by),q,h) by {
        let codes = lemma_pair_in_domains(a,q,h);
        lemma_policy_order_ready(a,lp,ps,q,h);
        lemma_rule_violated(a.constants,left,lp0,lp,ln,codes,q,h);
        lemma_policy_denies(a.constants,by,ps0,ps,ns,codes,q,h);
    }
}

pub(crate) open spec fn realized_uncovered(d: encoding::NDomains, by: Seq<encoding::NRule>, left: encoding::NRule,
    g: inclusion::Constraint, letters: Seq<search::Assignment>) -> bool {
    forall|theta: Subst, w: Seq<EventView>| encoding::n_theta_ok(d,theta) && inclusion::sat_by(theta,g) && search::follows(d,letters,theta,w)
        ==> encoding::n_rule_denies(left,theta,w) && !encoding::n_policy_denies(by,theta,w)
}

pub(crate) proof fn lemma_instance_embedding(a: PolicyAnalyzer, g: Constraint, letters: Seq<Letter>, alphabets: Seq<Set<model::Primitive>>,
    result: Counterexample, cand: Seq<imp::SlotView>, hist: Seq<Seq<imp::SlotView>>, f: FreshChoice, q: RecordView, h: Seq<RecordView>) -> (codes: coding::NatCoding)
    requires analyzer_state_wf(a), slots::constructed(a.constants,a.universes,g,letters,cand,hist),
        result@ == slots::cex_of_slots(a.constants,cand,hist),
        imp::reconstruction_ok(views::ndomains(a.universes),imp::constraint_of(g@),exec::chain_assignments(letters,alphabets),cand,hist,slots::known_codes(a.constants)),
        admissible(a@.domains,a@.known,result@,f), instantiates(result@,f,q,h),
    ensures pair_covered(a.constants,codes,q,h), in_domains(a@.domains,q,h), codes.w.len() == h.len(),
        encoding::n_theta_ok(views::ndomains(a.universes),codes.theta), inclusion::sat_by(codes.theta,imp::constraint_of(g@)),
        search::follows(views::ndomains(a.universes),exec::chain_assignments(letters,alphabets),codes.theta,codes.w),
        codes.theta == imp::slots_event(cand,coding::numeric_fresh(a.constants)),
{
    capacity::lemma_instance_from_choice(a@.domains,a@.known,result@,f);
    let codes = coding::lemma_slot_embedding(a,cand,hist,f);
    coding::lemma_domain_event(a,q,codes.theta);
    codes
}

/// A declared numeric code has a real, present member in the corresponding declaration.
proof fn lemma_declared_member(a: PolicyAnalyzer, i: int, id: nat)
    requires analyzer_state_wf(a), 0 <= i < a.constants.registry.fields().len(),
        views::ndomains(a.universes)[i] matches Some(ids) && ids.contains(id),
    ensures ({ let name = a.constants.registry.fields()[i].0; let v = a.constants.values@[id as int - 1].1;
        &&& id > 0 && id <= a.constants.values@.len() && a.constants.values@[id as int - 1].0.0 == i
        &&& domain_at(a@.domains,name) matches Some(vs) && vs.contains(v@)
    }),
{
    let c = a.constants; let name = c.registry.fields()[i].0; let raw = *a.universes[i].unwrap(); let vs = raw@;
    views::lemma_codes(vs);
    let j = choose|j:int| 0 <= j < vs.len() && vs[j] as nat == id;
    assert(vs.to_set().contains(vs[j]));
    let pick = |n:u32| c.values@[n as int - 1].1@;
    assert(vs.to_set().map(pick).contains(pick(vs[j])));
}

proof fn lemma_symbolic_row(a: PolicyAnalyzer, s: Seq<imp::SlotView>)
    requires analyzer_state_wf(a), slots::slot_wf(a.constants,s),
        forall|i:int| 0 <= i < s.len() ==> slots::slot_domain(s[i],views::domain_view(a.universes[i])),
    ensures symbolic_row_wf(a@.domains,a@.known,slots::components_of_slots(a.constants,s)),
{
    let c = a.constants; let fields = c.registry.fields(); let row = slots::components_of_slots(c,s);
    slots::lemma_components_of_slots(c,s);
    let names = field_names(row); names.to_set_ensures();
    assert forall|k:FieldView| names.to_set().contains(k) implies a@.known.contains_key(k) by {
        lemma_registry_named(fields,k);
        assert(names.contains(k));
    }
    assert forall|k:FieldView| match #[trigger] symbol_at(row,k) {
        Some(SymbolicView::Constant(v)) => a@.known[k].contains(v@) && in_domain(domain_at(a@.domains,k),v@),
        Some(SymbolicView::Fresh(_)) => domain_at(a@.domains,k) is None,
        None => !a@.domains.contains_key(k),
    } by {
        lemma_registry_named(fields,k);
        if registry_names(fields).contains(k) {
            let i = choose|i:int| 0 <= i < fields.len() && (#[trigger] fields[i]).0 == k;
            assert(symbol_at(row,k) == Some(slots::slot_symbol(c,s[i])));
            assert(slots::slot_domain(s[i],views::domain_view(a.universes[i])));
            match s[i] {
                imp::SlotView::Code(id) => {
                    if domain_at(a@.domains,k) is Some {
                        assert(views::ndomains(a.universes)[i].unwrap().contains(id));
                        lemma_declared_member(a,i,id);
                    }
                    if id > 0 {
                        assert(c.values@[id as int - 1].0.0 == i);
                        lemma_known_member(c,k,c.values@[id as int - 1].1@);
                    }
                },
                imp::SlotView::Fresh(_) => {},
            }
        } else {
            assert(!names.contains(k));
        }
    }
}

pub(crate) proof fn lemma_reconstructed_has_instance(a: PolicyAnalyzer, g: Constraint, letters: Seq<Letter>, alphabets: Seq<Set<model::Primitive>>, result: Counterexample)
    requires analyzer_state_wf(a), slots::reconstructed(a.constants,a.universes,g,letters,alphabets,result),
    ensures cex_wf(a@.domains,a@.known,result@),
        forall|k:FieldView| domain_at(a@.domains,k) is Some ==> #[trigger] fresh_used(result@,k) =~= ISet::empty(),
        forall|k:FieldView| domain_at(a@.domains,k) is Some ==> #[trigger] fresh_capacity(a@.domains,a@.known,k,0),
        undeclared_capacity(a@,result@) ==> cex_has_instance(a@.domains,a@.known,result@),
        capacity_for(a@.domains,a@.known,result@) ==> cex_has_instance(a@.domains,a@.known,result@),
{
    let c = a.constants;
    let (cand,hist) = choose|cand:Seq<imp::SlotView>,hist:Seq<Seq<imp::SlotView>>|
        #[trigger] slots::constructed(c,a.universes,g,letters,cand,hist) && result@ == slots::cex_of_slots(c,cand,hist)
        && imp::reconstruction_ok(views::ndomains(a.universes),imp::constraint_of(g@),exec::chain_assignments(letters,alphabets),cand,hist,slots::known_codes(c));
    assert forall|k:int| 0 <= k < cand.len() implies slots::slot_domain(cand[k],views::domain_view(a.universes[k])) by {
        assert(slots::candidate_field_ok(c,a.universes,g,k,cand[k]));
    }
    lemma_symbolic_row(a,cand);
    assert forall|i:int| 0 <= i < hist.len() implies symbolic_row_wf(a@.domains,a@.known,#[trigger] result@.history[i]) by { lemma_symbolic_row(a,hist[i]); }
    lemma_known_types(c);
    assert(cex_wf(a@.domains,a@.known,result@));
    assert forall|k:FieldView| #![trigger fresh_used(result@,k)] #![trigger fresh_capacity(a@.domains,a@.known,k,0)]
        domain_at(a@.domains,k) is Some implies fresh_used(result@,k) =~= ISet::empty() && fresh_capacity(a@.domains,a@.known,k,0) by {
        assert forall|n:nat| !fresh_used(result@,k).contains(n) by {
            assert(symbol_at(result@.candidate,k) matches Some(SymbolicView::Constant(_)));
            assert forall|i:int| 0 <= i < hist.len() implies !#[trigger] uses(result@.history[i],k,n) by {
                assert(symbol_at(result@.history[i],k) matches Some(SymbolicView::Constant(_)));
            }
        }
        let t = choose|t:Ty| #[trigger] all_of_type(a@.known[k],t);
        assert(fresh_pool(Seq::<Value>::empty(),0,t,a@.known[k],domain_at(a@.domains,k)));
    }
    if undeclared_capacity(a@,result@) {
        assert forall|k:FieldView| a@.known.contains_key(k) implies #[trigger] fresh_capacity(a@.domains,a@.known,k,fresh_used(result@,k).len()) by {
            if domain_at(a@.domains,k) is Some { assert(fresh_used(result@,k) =~= ISet::empty()); }
        }
    }
    if capacity_for(a@.domains,a@.known,result@) { capacity::lemma_capacity_gives_instance(a@.domains,a@.known,result@); }
}

pub(crate) proof fn lemma_not_covers(a: AnalyzerView, by: Seq<RuleView>, left: RuleView, cex: CexView)
    requires every_instance(a.domains,a.known,cex,uncovered(by,left)), cex_has_instance(a.domains,a.known,cex),
    ensures !covers(Set::empty(), a.domains,by,left),
{
    let (f,q,h) = choose|f:FreshChoice,q:RecordView,h:Seq<RecordView>| admissible(a.domains,a.known,cex,f) && #[trigger] instantiates(cex,f,q,h);
    assert(uncovered(by,left)(q,h));
}

pub(crate) proof fn lemma_policy_counterexample(a: PolicyAnalyzer, left: Rule, lp0: FlatPair<u64>, lp: FlatPair<u64>, ln: encoding::NRule,
    by: Seq<Rule>, ps0: Seq<FlatPair<u64>>, ps: Seq<FlatPair<u64>>, ns: Seq<encoding::NRule>, g: Constraint, letters: Seq<Letter>, alphabets: Seq<Set<model::Primitive>>, result: Counterexample)
    requires analyzer_state_wf(a), rule_bridge_wf(a.constants,left,lp0,lp,ln), policy_bridge_wf(a.constants,by,ps0,ps,ns),
        slots::reconstructed(a.constants,a.universes,g,letters,alphabets,result),
        realized_uncovered(views::ndomains(a.universes),ns,ln,imp::constraint_of(g@),exec::chain_assignments(letters,alphabets)),
        pair_ordered(a,lp), policy_ordered(a,ps),
    ensures counterexample_spec(a@,result@,uncovered(rule_views(by),left@)),
        cex_has_instance(a@.domains,a@.known,result@) ==> !covers(Set::empty(), a@.domains,rule_views(by),left@),
{
    let (cand,hist) = choose|cand:Seq<imp::SlotView>,hist:Seq<Seq<imp::SlotView>>|
        #[trigger] slots::constructed(a.constants,a.universes,g,letters,cand,hist) && result@ == slots::cex_of_slots(a.constants,cand,hist)
        && imp::reconstruction_ok(views::ndomains(a.universes),imp::constraint_of(g@),exec::chain_assignments(letters,alphabets),cand,hist,slots::known_codes(a.constants));
    let fails = uncovered(rule_views(by),left@);
    assert forall|f:FreshChoice,q:RecordView,h:Seq<RecordView>| admissible(a@.domains,a@.known,result@,f) && #[trigger] instantiates(result@,f,q,h)
        implies in_domains(a@.domains,q,h) && fails(q,h) by {
        let codes = lemma_instance_embedding(a,g,letters,alphabets,result,cand,hist,f,q,h);
        lemma_policy_order_ready(a,lp,ps,q,h);
        lemma_rule_violated(a.constants,left,lp0,lp,ln,codes,q,h);
        lemma_policy_denies(a.constants,by,ps0,ps,ns,codes,q,h);
    }
    lemma_reconstructed_has_instance(a,g,letters,alphabets,result);
    if cex_has_instance(a@.domains,a@.known,result@) { lemma_not_covers(a@,rule_views(by),left@,result@); }
}

pub(crate) proof fn lemma_refinement_holds(fs: Set<FieldView>, a: AnalyzerView, p: Seq<nat>, q: Seq<nat>)
    requires forall|j:int| 0 <= j < q.len() ==> covers(fs, a.domains,rules_of(a,p),a.rules[q[j] as int]),
    ensures refines(fs, a.domains,rules_of(a,p),rules_of(a,q)),
{
    semantics::theorem_refines_iff_covers();
    assert forall|j:int| 0 <= j < rules_of(a,q).len() implies covers(fs, a.domains,rules_of(a,p),rules_of(a,q)[j]) by {}
}

pub(crate) proof fn lemma_refinement_result(a: AnalyzerView, p: Seq<nat>, q: Seq<nat>, j: int, v: InclusionView)
    requires 0 <= j < q.len(), !(v is Holds), covered_spec(a,q[j],p,v),
    ensures at_least_as_strict_spec(a,p,q,v),
{
    if let InclusionView::Counterexample(cex) = v {
        let fs = policy_orders(a.rules); let o = ordered_view(a, fs);
        assert(rules_of(a,q)[j] == a.rules[q[j] as int]);
        if cex_has_instance(o.domains,o.known,cex) { semantics::theorem_refines_iff_covers(); }
        assert(counterexample_spec(o,cex,uncovered(rules_of(a,p),rules_of(a,q)[j])));
    }
}
} // verus!
