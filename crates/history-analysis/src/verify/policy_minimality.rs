//! Case-local minimality clients for stored policy queries (`minimal_in_case`).
//!
//! The search starts at `g0`, whereas reconstruction uses the stronger `g_ref`.
//! Its actual `outcome_ok` contract supplies the semantic entailment between them;
//! profile transport is applied to `g0`, never to an assumed identical constraint.
//! Candidate cases distinguish absence and the registry's known values on every field.

use super::frontend::*;
use super::{
    self as views, policy_bridge as bridge, policy_case_profile as profile,
    policy_queries as queries, reconstruction as slots, search_exec as exec, verdict,
};
use crate::analyzer::{Counterexample, Inclusion, NumericDecision, PolicyAnalyzer, RuleId};
use crate::constraint::{Constraint, Letter};
use crate::spec::analyzer::{covered_spec, policy_orders, rules_of, uncovered};
use history_semantics::verify::refinement::{encoding, implementation, inclusion, search};
use history_syntax::spec::records::RecordView;
use history_syntax::{Component, Rule};
use junco_core::flat::FlatPair;
use junco_core::kernel::verify as model;
use junco_core::spec::questions::{
    FreshChoice, admissible, cex_has_instance, covers, denies_view, in_domains, inputs_int,
    instantiates, minimal_in_case, same_profile, shortest_in_case,
};
use junco_core::spec::semantics::rule_violated_view;
use junco_core::verify::history_specs::{EventView, Subst};
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas};

/// Entailment follows from realizability and counterexample soundness, not from
/// an equality between the search's initial and reconstructed constraints.
pub(crate) proof fn lemma_refutation_entails_start(d: encoding::NDomains,
    g0: inclusion::Constraint, g_ref: inclusion::Constraint,
    input: verdict::NumericInput, letters: Seq<search::Assignment>)
    requires search::outcome_ok(d, g0, input.left, input.right,
        search::Outcome::Refuted(g_ref, letters)),
    ensures inclusion::entails(d, g_ref, g0),
{
    assert forall|theta: Subst| encoding::n_theta_ok(d, theta)
        && inclusion::sat_by(theta, g_ref)
        implies inclusion::sat_by(theta, g0) by {
        let w = choose|w: Seq<EventView>| #[trigger] search::follows(d, letters, theta, w);
        assert(inclusion::inclusion_cex(d, g0, input.left, input.right, theta, w));
    }
}

/// Transfer the initial case's numeric length bound to every real instance, keeping all
/// same-profile candidates and declared finite domains (`minimal_in_case`).
pub(crate) proof fn lemma_policy_shortest_in_case(a: PolicyAnalyzer, left: Rule,
    left_lowered: FlatPair<u64>, left_template: FlatPair<u64>, left_n: encoding::NRule,
    by: Seq<Rule>, by_lowered: Seq<FlatPair<u64>>, by_templates: Seq<FlatPair<u64>>,
    by_n: Seq<encoding::NRule>, g0: Constraint, g_ref: Constraint, letters: Seq<Letter>,
    alphabets: Seq<Set<model::Primitive>>, result: Counterexample)
    requires analyzer_state_wf(a),
        bridge::rule_bridge_wf(a.constants, left, left_lowered, left_template, left_n),
        bridge::policy_bridge_wf(a.constants, by, by_lowered, by_templates, by_n),
        verdict::constraint_codes_wf(a.constants, g0@),
        slots::reconstructed(a.constants, a.universes, g_ref, letters, alphabets, result),
        inclusion::entails(views::ndomains(a.universes), implementation::constraint_of(g_ref@),
            implementation::constraint_of(g0@)),
        inclusion::n_no_uncovered_shorter(views::ndomains(a.universes), by_n, left_n,
            implementation::constraint_of(g0@), letters.len()),
        pair_ordered(a, left_template), bridge::policy_ordered(a, by_templates),
    ensures minimal_in_case(a@.domains, a@.known, result@,
        uncovered(bridge::rule_views(by), left@)),
{
    let (candidate, history) = choose|candidate: Seq<implementation::SlotView>, history: Seq<Seq<implementation::SlotView>>|
        #[trigger] slots::constructed(a.constants, a.universes, g_ref, letters, candidate, history)
            && result@ == slots::cex_of_slots(a.constants, candidate, history)
            && implementation::reconstruction_ok(views::ndomains(a.universes), implementation::constraint_of(g_ref@),
                exec::chain_assignments(letters, alphabets), candidate, history, slots::known_codes(a.constants));
    let fails = uncovered(bridge::rule_views(by), left@);
    assert forall|f: FreshChoice, c: RecordView, h: Seq<RecordView>|
        admissible(a@.domains, a@.known, result@, f) && #[trigger] instantiates(result@, f, c, h)
        implies shortest_in_case(a@.domains, a@.known, c, result@.history.len(), fails) by {
        let first_coding = bridge::lemma_instance_embedding(a, g_ref, letters, alphabets, result, candidate, history, f, c, h);
        assert(inclusion::sat_by(first_coding.theta, implementation::constraint_of(g0@)));
        assert forall|c2: RecordView, h2: Seq<RecordView>|
            in_domains(a@.domains, c2, h2) && h2.len() < result@.history.len()
                && same_profile(a@.known, c, c2)
            implies !#[trigger] fails(c2, h2) by {
            let coding = bridge::lemma_pair_in_domains_with_padding(a, c2, h2, first_coding.theta);
            profile::lemma_same_profile_case(a, g0, c, h, c2, h2, first_coding, coding);
            bridge::lemma_policy_order_ready(a, left_template, by_templates, c2, h2);
            bridge::lemma_rule_violated(a.constants, left, left_lowered, left_template, left_n, coding, c2, h2);
            bridge::lemma_policy_denies(a.constants, by, by_lowered, by_templates, by_n, coding, c2, h2);
            assert(result@.history.len() == letters.len());
        }
    }
}

/// Drop-in strengthening of `policy_queries::lemma_covered_decision_full`: the loop supplies its
/// actual split constraint, whose codes are known by `decision_ready`. A Holds case is not
/// coverage of the entire split; a refuted case is `covered_spec`.
pub(crate) proof fn lemma_covered_decision_minimal(a: PolicyAnalyzer, rule: RuleId,
    ids: Seq<RuleId>, exclude: Option<RuleId>, input: verdict::NumericInput,
    g0: Constraint, decision: NumericDecision)
    requires analyzer_state_wf(a), stored_ordered(a), orders_declared(a@, policy_orders(a@.rules)),
        rule.0 < a.rules@.len(), valid_ids(a, ids),
        verdict::constraint_codes_wf(a.constants, g0@),
        input.left == inclusion::denial(queries::stored_numeric(a.rules@[rule.0 as int])),
        input.right == inclusion::firing_denials(views::ndomains(a.universes), queries::numeric_policy(a, ids, exclude),
            implementation::constraint_of(g0@)),
        inclusion::entails(views::ndomains(a.universes), implementation::constraint_of(g0@),
            inclusion::head_constraint(queries::stored_numeric(a.rules@[rule.0 as int]).head)),
        forall|pair: (Component, nat)| inclusion::head_pairs(queries::numeric_policy(a, ids, exclude)).contains(pair)
            ==> #[trigger] inclusion::decides(views::ndomains(a.universes), implementation::constraint_of(g0@), pair.0, pair.1),
        verdict::numeric_decision_ok(a, input, g0@, decision),
    ensures
        decision.inclusion is Holds ==> inclusion::included_under(views::ndomains(a.universes),
            implementation::constraint_of(g0@), input.left, input.right),
        !(decision.inclusion is Holds) ==> covered_spec(a@, rule@,
            queries::selected_rule_ids(ids, exclude), decision.inclusion@),
{
    queries::lemma_covered_decision(a, rule, ids, exclude, input, g0@, decision);
    queries::lemma_covered_decision_full(a, rule, ids, exclude, input, g0@, decision);
    queries::lemma_stored_rule(a, rule);
    queries::lemma_stored_policy(a, ids, exclude);
    let left = a.rules@[rule.0 as int];
    let by = queries::numeric_policy(a, ids, exclude);
    let d = views::ndomains(a.universes);
    inclusion::lemma_policy_case_outcome(d, by, queries::stored_numeric(left), implementation::constraint_of(g0@), decision.outcome@);
    if let Inclusion::Counterexample(c) = decision.inclusion {
        let (g_ref, letters, alphabets) = choose|g_ref: Constraint, letters: Seq<Letter>,
            alphabets: Seq<Set<model::Primitive>>|
            decision.outcome@ == search::Outcome::Refuted(implementation::constraint_of(g_ref@),
                exec::chain_assignments(letters, alphabets))
            && slots::reconstructed(a.constants, a.universes, g_ref, letters, alphabets, c);
        lemma_refutation_entails_start(d, implementation::constraint_of(g0@), implementation::constraint_of(g_ref@),
            input, exec::chain_assignments(letters, alphabets));
        queries::lemma_templates_ordered(a, ids, exclude);
        lemma_policy_shortest_in_case(a, left.original@, left.lowered@, left.numeric, queries::stored_numeric(left),
            queries::originals(a, ids, exclude), queries::lowered_templates(a, ids, exclude), queries::templates(a, ids, exclude), by,
            g0, g_ref, letters, alphabets, c);
        let p = rules_of(a@, queries::selected_rule_ids(ids, exclude));
        assert(p == bridge::rule_views(queries::originals(a, ids, exclude)));
        let fs = policy_orders(a@.rules);
        lemma_orders_declared(a@, fs);
        if cex_has_instance(a@.domains, a@.known, c@) {
            let r = a@.rules[rule@ as int];
            assert(!covers(Set::empty(), a@.domains, p, r));
            let (x, h) = choose|x: RecordView, h: Seq<RecordView>| in_domains(a@.domains, x, h)
                && #[trigger] rule_violated_view(r, x, h) && !denies_view(p, x, h);
            assert(inputs_int(fs, x, h));
            assert(!covers(fs, a@.domains, p, r));
        }
    }
}
} // verus!
