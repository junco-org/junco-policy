//! Public clients of the record analyzer: coverage, real witnesses, minimality, and the monitor bridge.
#![cfg(all(verus_keep_ghost, feature = "runtime"))]

use history_analysis::spec::analyzer::*;
use history_analysis::{Domains, Inclusion, PolicyAnalyzer, RuleId};
use history_semantics::spec::monitor::{ValidatorView, check_step};
use history_semantics::validator::Decision;
use history_semantics::verify::refinement::inclusion::theorem_vacuity_via_refinement;
use history_store::record::fields::declared_view;
use history_store::record::verify::Transaction;
use history_syntax::{Head, MAX_ARITY, RegexExpr, Rule, Ty, spec::records::*};
use junco_core::spec::{
    questions::*,
    semantics::{
        self as sem, head_matches, history_view, lang, least_violation, policy_denies,
        policy_permits, rule_violated_view, unwindowed,
    },
};
use junco_core::verify::{
    capacity::lemma_fresh_capacity_int, flatten::regex_cost, history_specs::no_invariant_failure,
};
use junco_core::{
    CompileError, HistoryError, Request,
    compile::{record_typed, registry_names, registry_ty},
};
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::array::group_array_axioms, vstd::slice::group_slice_axioms, vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};

pub open spec fn stmt_analyzer_coverage() -> bool {
    forall|a: AnalyzerView, r: nat, by: Seq<nat>, v: InclusionView| #[trigger] covered_spec(a,r,by,v) ==> {
        let fs = policy_orders(a.rules); let o = ordered_view(a,fs); let rules = rules_of(a,by);
        &&& v is Holds ==> covers(fs,a.domains,rules,a.rules[r as int])
        &&& v matches InclusionView::Counterexample(cex) ==> ((cex_has_instance(o.domains,o.known,cex)
            || capacity_for(o.domains,o.known,cex)) ==> !covers(fs,a.domains,rules,a.rules[r as int]))
    }
}
pub proof fn theorem_covered_decision() ensures stmt_analyzer_coverage() {}

pub open spec fn stmt_analyzer_real_counterexamples() -> bool {
    forall|a: AnalyzerView, r: nat, by: Seq<nat>, cex: CexView|
        #[trigger] covered_spec(a,r,by,InclusionView::Counterexample(cex)) ==> {
        let o = ordered_view(a,policy_orders(a.rules));
        &&& forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>| admissible(o.domains,o.known,cex,f)
            && #[trigger] instantiates(cex,f,c,h) ==> in_domains(o.domains,c,h)
            && rule_violated_view(a.rules[r as int],c,h) && !denies_view(rules_of(a,by),c,h)
        &&& capacity_for(o.domains,o.known,cex) ==> cex_has_instance(o.domains,o.known,cex)
    }
}
pub proof fn theorem_real_counterexamples() ensures stmt_analyzer_real_counterexamples() {
    assert forall|a: AnalyzerView,r: nat,by: Seq<nat>,cex: CexView|
        #[trigger] covered_spec(a,r,by,InclusionView::Counterexample(cex)) implies {
        let o = ordered_view(a,policy_orders(a.rules));
        &&& forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>| admissible(o.domains,o.known,cex,f)
            && #[trigger] instantiates(cex,f,c,h) ==> in_domains(o.domains,c,h)
            && rule_violated_view(a.rules[r as int],c,h) && !denies_view(rules_of(a,by),c,h)
        &&& capacity_for(o.domains,o.known,cex) ==> cex_has_instance(o.domains,o.known,cex)
    } by {
        let o = ordered_view(a,policy_orders(a.rules));
        let fails = uncovered(rules_of(a,by),a.rules[r as int]);
        assert forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>| admissible(o.domains,o.known,cex,f)
            && #[trigger] instantiates(cex,f,c,h) implies in_domains(o.domains,c,h) && fails(c,h) by {};
    }
}

pub proof fn theorem_counterexample_has_instance(a: AnalyzerView,cex: CexView,fails: Question)
    requires counterexample_spec(a,cex,fails), undeclared_capacity(a,cex),
    ensures cex_has_instance(a.domains,a.known,cex), {}

pub proof fn theorem_declared_fresh_rejected(a: AnalyzerView,cex: CexView,k: FieldView,n: nat,fails: Question)
    requires domain_at(a.domains,k) is Some, fresh_used(cex,k).contains(n),
    ensures !counterexample_spec(a,cex,fails),
{ if counterexample_spec(a,cex,fails) { assert(fresh_used(cex,k) =~= ISet::empty()); } }

pub proof fn lemma_declared_coordinate_zero(a: AnalyzerView,cex: CexView,k: FieldView,fails: Question)
    requires counterexample_spec(a,cex,fails), domain_at(a.domains,k) is Some,
    ensures fresh_used(cex,k).len() == 0, fresh_capacity(a.domains,a.known,k,0),
{ assert(fresh_used(cex,k) =~= ISet::empty()); }

pub open spec fn stmt_analyzer_refinement() -> bool {
    forall|a: AnalyzerView,p: Seq<nat>,q: Seq<nat>,v: InclusionView|
        #[trigger] at_least_as_strict_spec(a,p,q,v) ==> {
        let fs = policy_orders(a.rules); let o = ordered_view(a,fs);
        &&& v is Holds ==> refines(fs,a.domains,rules_of(a,p),rules_of(a,q))
        &&& v matches InclusionView::Counterexample(cex) ==> (cex_has_instance(o.domains,o.known,cex)
            ==> !refines(fs,a.domains,rules_of(a,p),rules_of(a,q)))
    }
}
pub proof fn theorem_refinement() ensures stmt_analyzer_refinement() {}

pub open spec fn stmt_analyzer_redundancy() -> bool {
    forall|a: AnalyzerView,r: nat,p: Seq<nat>,v: InclusionView| #[trigger] redundant_spec(a,r,p,v) ==> {
        let fs = policy_orders(a.rules); let o = ordered_view(a,fs);
        &&& v is Holds ==> removal_preserves_decisions(fs,a,r,p) && covers(fs,a.domains,rules_of(a,without_rule(p,r)),a.rules[r as int])
        &&& v matches InclusionView::Counterexample(cex) ==> (p.contains(r) && cex_has_instance(o.domains,o.known,cex)
            ==> !removal_preserves_decisions(fs,a,r,p))
    }
}
pub proof fn theorem_redundancy() ensures stmt_analyzer_redundancy() {}

pub open spec fn stmt_analyzer_tail_inclusion() -> bool {
    forall|a: AnalyzerView,head: HeadView,l: RegexView,r: RegexView,v: InclusionView|
        #[trigger] tail_included_spec(a,head,l,r,v) ==> {
        let fs = tail_orders(l,r); let o = ordered_view(a,fs);
        &&& v is Holds ==> tails_included(fs,a.domains,head,l,r)
        &&& v matches InclusionView::Counterexample(cex) ==> {
            &&& forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>| admissible(o.domains,o.known,cex,f)
                && #[trigger] instantiates(cex,f,c,h) ==> in_domains(o.domains,c,h) && head_matches(head,c)
                && lang(l,head,c,h) && !lang(r,head,c,h)
            &&& shortest(o.domains,cex.history.len(),tail_fails(head,l,r))
            &&& cex_has_instance(o.domains,o.known,cex) ==> !tails_included(fs,a.domains,head,l,r)
        }
    }
}
pub proof fn theorem_tail_inclusion() ensures stmt_analyzer_tail_inclusion() {
    assert forall|a: AnalyzerView,head: HeadView,l: RegexView,r: RegexView,cex: CexView|
        #[trigger] tail_included_spec(a,head,l,r,InclusionView::Counterexample(cex)) implies {
        let o = ordered_view(a,tail_orders(l,r));
        forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>| admissible(o.domains,o.known,cex,f)
            && #[trigger] instantiates(cex,f,c,h) ==> in_domains(o.domains,c,h) && head_matches(head,c)
            && lang(l,head,c,h) && !lang(r,head,c,h)
    } by {
        let o = ordered_view(a,tail_orders(l,r));
        let fails = tail_fails(head,l,r);
        assert(every_instance(o.domains,o.known,cex,fails));
    }
}

pub open spec fn stmt_analyzer_escapes() -> bool {
    &&& forall|a: AnalyzerView,r: nat,p: Seq<nat>| #[trigger] covered_spec(a,r,p,InclusionView::Exhausted)
    &&& forall|a: AnalyzerView,r: nat,p: Seq<nat>| #[trigger] redundant_spec(a,r,p,InclusionView::Exhausted)
    &&& forall|a: AnalyzerView,p: Seq<nat>,q: Seq<nat>| #[trigger] at_least_as_strict_spec(a,p,q,InclusionView::Exhausted)
    &&& forall|a: AnalyzerView,head: HeadView,l: RegexView,r: RegexView| #[trigger] tail_included_spec(a,head,l,r,InclusionView::Exhausted)
}
pub proof fn theorem_escapes() ensures stmt_analyzer_escapes() {}

pub open spec fn stmt_analyzer_minimality() -> bool {
    forall|a: AnalyzerView,r: nat,by: Seq<nat>,cex: CexView|
        #[trigger] covered_spec(a,r,by,InclusionView::Counterexample(cex)) ==> {
        let o = ordered_view(a,policy_orders(a.rules));
        forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>,c2: RecordView,h2: Seq<RecordView>|
        admissible(o.domains,o.known,cex,f) && #[trigger] instantiates(cex,f,c,h)
            && #[trigger] in_domains(o.domains,c2,h2) && h2.len()<h.len() && same_profile(o.known,c,c2)
            ==> !(rule_violated_view(a.rules[r as int],c2,h2) && !denies_view(rules_of(a,by),c2,h2))
    }
}
pub proof fn theorem_minimality() ensures stmt_analyzer_minimality() {
    assert forall|a: AnalyzerView,r: nat,by: Seq<nat>,cex: CexView| #[trigger] covered_spec(a,r,by,InclusionView::Counterexample(cex)) implies {
        let o = ordered_view(a,policy_orders(a.rules));
        forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>,c2: RecordView,h2: Seq<RecordView>|
        admissible(o.domains,o.known,cex,f) && #[trigger] instantiates(cex,f,c,h) && #[trigger] in_domains(o.domains,c2,h2)
            && h2.len()<h.len() && same_profile(o.known,c,c2) ==> !(rule_violated_view(a.rules[r as int],c2,h2) && !denies_view(rules_of(a,by),c2,h2))
    } by {
        let o = ordered_view(a,policy_orders(a.rules));
        let fails = uncovered(rules_of(a,by),a.rules[r as int]);
        assert forall|f: FreshChoice,c: RecordView,h: Seq<RecordView>,c2: RecordView,h2: Seq<RecordView>|
            admissible(o.domains,o.known,cex,f) && #[trigger] instantiates(cex,f,c,h) && #[trigger] in_domains(o.domains,c2,h2)
            && h2.len()<h.len() && same_profile(o.known,c,c2) implies !fails(c2,h2) by {
            assert(h.len() == cex.history.len());
            assert(shortest_in_case(o.domains,o.known,c,cex.history.len(),fails));
        }
    }
}

pub proof fn theorem_vacuity_corollaries(a: AnalyzerView,r: nat,f: nat,v_never: InclusionView,v_always: InclusionView)
    requires r<a.rules.len(), f<a.rules.len(), a.rules[f as int] == forbid_all(a.rules[r as int].head),
        at_least_as_strict_spec(a,Seq::empty(),seq![r],v_never), at_least_as_strict_spec(a,seq![r],seq![f],v_always),
    ensures v_never is Holds ==> never_denies(policy_orders(a.rules),a.domains,a.rules[r as int]),
        v_always is Holds ==> always_denies(policy_orders(a.rules),a.domains,a.rules[r as int]),
{
    theorem_vacuity_via_refinement();
    let rule = a.rules[r as int];
    assert(rules_of(a,Seq::empty()) =~= Seq::<RuleView>::empty());
    assert(rules_of(a,seq![r]) =~= seq![rule]);
    assert(rules_of(a,seq![f]) =~= seq![forbid_all(rule.head)]);
    let fs = policy_orders(a.rules);
    let never = never_denies(fs,a.domains,rule);
    let always = always_denies(fs,a.domains,rule);
    assert(never == refines(fs,a.domains,Seq::empty(),seq![rule]) &&
        always == refines(fs,a.domains,seq![rule],seq![forbid_all(rule.head)]));
}

/// Even if the two stores have different first-use tags, refinement precludes a denial;
/// it does not turn a type or resource error from the second validator into a grant.
pub proof fn theorem_analyzer_to_monitor<M>(a: AnalyzerView,p: Seq<nat>,q: Seq<nat>,vp: ValidatorView,vq: ValidatorView,
    request: Request<M>, txp: Transaction, txq: Transaction, result_p: Result<Decision<M>,HistoryError>,result_q: Result<Decision<M>,HistoryError>)
    requires at_least_as_strict_spec(a,p,q,InclusionView::Holds),vp.rules==rules_of(a,p),vq.rules==rules_of(a,q),vq.history==vp.history,
        unwindowed(vp.rules),unwindowed(vq.rules),
        in_domains(a.domains,request.event@,history_view(vp.history)),inputs_int(policy_orders(a.rules),request.event@,history_view(vp.history)),
        check_step(vp,txp,request,result_p),check_step(vq,txq,request,result_q),
        result_p is Ok && result_p->Ok_0 is Grant,
    ensures policy_permits(vq.rules,request.event,vq.history), !(result_q matches Ok(Decision::Denied(_))),
{
    lemma_concrete_denial(vp.rules,request.event,vp.history);
    lemma_concrete_denial(vq.rules,request.event,vq.history);
    assert(!denies_view(vp.rules,request.event@,history_view(vp.history)));
    assert(!denies_view(vq.rules,request.event@,history_view(vq.history)));
    if let Ok(Decision::Denied(d)) = result_q {
        assert(least_violation(vq.rules,request.event,vq.history,d.index as int));
        assert(policy_denies(vq.rules,request.event,vq.history));
    }
}

/// Without a `>` comparison the searched view is the analyzer itself and the verdicts exclude no input.
pub proof fn theorem_unordered_analyzer(a: AnalyzerView)
    requires policy_orders(a.rules) =~= Set::<FieldView>::empty(), a.domains.dom().subset_of(a.known.dom()),
    ensures ordered_view(a, policy_orders(a.rules)) == a,
        forall|c: RecordView, h: Seq<RecordView>| #[trigger] inputs_int(policy_orders(a.rules), c, h),
{
    let fs = policy_orders(a.rules);
    assert(fs == Set::<FieldView>::empty());
    assert(ordered_domains(a.domains, a.known, fs) =~= a.domains);
    assert(ordered_known(a.domains, a.known, fs) =~= a.known);
    assert(ordered_view(a,fs) =~= a);
    assert forall|c: RecordView, h: Seq<RecordView>| #[trigger] inputs_int(fs,c,h) by {}
}

pub proof fn theorem_capacity_int(d: DomainsView,known: KnownView,field: FieldView,k: nat)
    requires known.contains_key(field), domain_at(d,field) is None, all_of_type(known[field],Ty::Int),
        known[field].len()+k <= 0x1_0000_0000_0000_0000,
    ensures fresh_capacity(d,known,field,k),
{ lemma_fresh_capacity_int(d,known,field,k); }

/// Records of the declared type, within the finite domains, are inputs of every verdict.
pub proof fn theorem_typed_trace(a: &PolicyAnalyzer, c: RecordView, h: Seq<RecordView>)
    requires a.wf(), record_typed(a.registry_view(), c),
        forall|i: int| 0 <= i < h.len() ==> record_typed(a.registry_view(), #[trigger] h[i]),
        forall|k: FieldView| #[trigger] domain_at(a@.domains, k) matches Some(vs) ==> vs.contains(c[k])
            && forall|i: int| 0 <= i < h.len() ==> vs.contains(#[trigger] h[i][k]),
    ensures in_domains(a@.domains, c, h),
{
    a.lemma_declared();
    let d = a@.domains;
    assert forall|k: FieldView| #[trigger] d.contains_key(k) implies c.contains_key(k) && in_domain(domain_at(d, k), c[k]) by {
        if let Some(vs) = domain_at(d, k) { assert(vs.contains(c[k])); }
    }
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] event_in(d, h[i]) by {
        assert(record_typed(a.registry_view(), h[i]));
        assert forall|k: FieldView| #[trigger] d.contains_key(k) implies h[i].contains_key(k) && in_domain(domain_at(d, k), h[i][k]) by {
            if let Some(vs) = domain_at(d, k) { assert(vs.contains(h[i][k])); }
        }
    }
}

/// A counterexample names every declared field in every record.
pub proof fn theorem_counterexample_total(a: AnalyzerView, cex: CexView, fails: Question, k: FieldView)
    requires counterexample_spec(a, cex, fails), a.domains.contains_key(k),
    ensures symbol_at(cex.candidate, k) is Some,
        forall|i: int| 0 <= i < cex.history.len() ==> symbol_at(#[trigger] cex.history[i], k) is Some,
{
    assert(symbolic_row_wf(a.domains, a.known, cex.candidate));
    assert forall|i: int| 0 <= i < cex.history.len() implies symbol_at(#[trigger] cex.history[i], k) is Some by {
        assert(symbolic_row_wf(a.domains, a.known, cex.history[i]));
    }
}

/// All query preconditions are discharged from the concrete constructor and registration.
fn analyzer_client(fields: &[(&str, Ty)],rule: &Rule,head: &Head,l: &RegexExpr,r: &RegexExpr)
    -> (result: Result<(PolicyAnalyzer,Result<Inclusion,HistoryError>,Result<Inclusion,HistoryError>,Result<Inclusion,HistoryError>,Result<Inclusion,CompileError>),CompileError>)
    requires MAX_ARITY + regex_cost(rule.tail@) <= u32::MAX,
        known_count(rule_known(rule@)) + 2 * MAX_ARITY + regex_cost(l@) + regex_cost(r@) <= u32::MAX,
    ensures result matches Ok((a,covered,redundant,strict,tails)) ==> {
        let that = typed_domains(declared_view(fields@), Map::empty());
        let v = AnalyzerView { domains: that, known: known_with(declared_sets(that), rule_known(rule@)), rules: seq![rule@] };
        &&& a.wf() && sem::rule_wf(rule@) && a@.domains == v.domains && a@.rules == v.rules
        &&& covered matches Ok(c) ==> covered_spec(v,0,seq![0nat],c@)
        &&& redundant matches Ok(c) ==> redundant_spec(v,0,seq![0nat],c@)
        &&& strict matches Ok(c) ==> at_least_as_strict_spec(v,seq![0nat],seq![0nat],c@)
        &&& tails matches Ok(c) ==> tail_included_spec(a@,head@,l@,r@,c@)
        &&& no_invariant_failure(covered) && no_invariant_failure(redundant) && no_invariant_failure(strict)
        &&& covered matches Err(e) ==> sem::resource_error(e)
        &&& redundant matches Err(e) ==> sem::resource_error(e)
        &&& strict matches Err(e) ==> sem::resource_error(e)
    },
{
    let domains = Domains::infinite();
    proof {
        lemma_members(declared_sets(domains@));
        assert(members(declared_sets(domains@)) =~= Set::empty());
        assert(declared_sets(domains@) =~= Map::empty());
    }
    let mut a = match PolicyAnalyzer::new(fields, domains) { Ok(a) => a, Err(e) => return Err(CompileError::Runtime(e)) };
    let id = a.add_rule(rule)?;
    let ids = [id];
    proof {
        id.lemma_view_is_index();
        assert(a@.rules =~= seq![rule@]);
        assert(ids@ =~= seq![id]);
        assert((seq![id]+seq![id])[0]==id && (seq![id]+seq![id])[1]==id);
        assert(ids_of(seq![id]) =~= seq![0nat]);
    }
    let covered = a.covered(id,&ids);
    let redundant = a.redundant(id,&ids);
    let strict = a.at_least_as_strict(&ids,&ids);
    let tails = a.tail_included(head,l,r);
    Ok((a,covered,redundant,strict,tails))
}

fn resource_checked_registration(a: &mut PolicyAnalyzer,r: &Rule) -> (result: Result<RuleId,CompileError>)
    requires old(a).wf(),r@.last is None,add_rule_capacity(old(a)@,r@),sem::rule_wf(r@),compatible(registry_ty(old(a).registry_view()),sem::rule_ty(r@)),
        (registry_names(old(a).registry_view())+sem::rule_fields(r@)).len()<=old(a).registry_view().len(),
    ensures final(a).wf(), result is Ok || (result matches Err(CompileError::Runtime(e)) && sem::resource_error(e)),
{ a.add_rule(r) }

fn resource_checked_tail_inclusion(a: &mut PolicyAnalyzer,head: &Head,l:&RegexExpr,r:&RegexExpr) -> (result: Result<Inclusion,CompileError>)
    requires old(a).wf(),query_capacity(old(a)@,l@,r@),sem::head_tails_wf(head@,l@,r@),
        compatible(registry_ty(old(a).registry_view()),sem::rule_ty(tail_rule(head@,l@,r@))),
        (registry_names(old(a).registry_view())+sem::rule_fields(tail_rule(head@,l@,r@))).len()<=old(a).registry_view().len(),
    ensures final(a).wf(), result is Ok || (result matches Err(CompileError::Runtime(e)) && sem::resource_error(e)),
{ a.tail_included(head,l,r) }
} // verus!

#[test]
fn compiles() {}
