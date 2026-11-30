//! Decision preservation for removing every occurrence of a rule id, independently of policy
//! order and duplicate ids (`removal_preserves_decisions`). An absent id retains
//! the coverage-query interpretation.

use crate::spec::analyzer::{
    AnalyzerView, covered_spec, redundant_spec, removal_fails, removal_preserves_decisions,
    rules_of, uncovered, without_rule,
};
use history_semantics::verify::refinement::semantics;
use history_syntax::spec::records::RecordView;
use junco_core::spec::questions::{
    CexView, FreshChoice, InclusionView, admissible, cex_has_instance, covers, denies_view,
    every_instance, in_domains, instantiates,
};
use junco_core::spec::semantics::rule_violated_view;
use vstd::prelude::*;

verus! {
broadcast use vstd::seq::group_seq_lemmas;

/// Membership in the existing filter abstraction, without relying on closure identity.
pub proof fn lemma_without_rule_contains(policy: Seq<nat>, rule: nat, id: nat)
    ensures without_rule(policy, rule).contains(id) == (policy.contains(id) && id != rule),
    decreases policy.len(),
{
    reveal(Seq::filter);
    if policy.len() > 0 {
        lemma_without_rule_contains(policy.drop_last(), rule, id);
        assert(without_rule(policy, rule) == if policy.last() != rule {
            without_rule(policy.drop_last(), rule).push(policy.last())
        } else {
            without_rule(policy.drop_last(), rule)
        });
        assert(policy == policy.drop_last().push(policy.last()));
    }
}

/// Filtering removes exactly the violations contributed by the selected id, not by its position.
pub proof fn lemma_policy_denies_without_rule(a: AnalyzerView, rule: nat,
    policy: Seq<nat>, c: RecordView, h: Seq<RecordView>)
    requires rule < a.rules.len(),
        forall|i: int| 0 <= i < policy.len() ==> #[trigger] policy[i] < a.rules.len(),
    ensures denies_view(rules_of(a, policy), c, h)
        == (denies_view(rules_of(a, without_rule(policy, rule)), c, h)
            || (policy.contains(rule) && rule_violated_view(a.rules[rule as int], c, h))),
{
    let others = without_rule(policy, rule);
    let full = rules_of(a, policy);
    let filtered = rules_of(a, others);
    if denies_view(full, c, h) {
        let j = choose|j: int| 0 <= j < full.len() && #[trigger] rule_violated_view(full[j], c, h);
        if policy[j] == rule {
            assert(policy.contains(rule));
        } else {
            lemma_without_rule_contains(policy, rule, policy[j]);
            assert(others.contains(policy[j]));
            let k = choose|k: int| 0 <= k < others.len() && others[k] == policy[j];
            assert(filtered[k] == full[j]);
            assert(rule_violated_view(filtered[k], c, h));
        }
    }
    if denies_view(filtered, c, h) {
        let k = choose|k: int| 0 <= k < filtered.len() && #[trigger] rule_violated_view(filtered[k], c, h);
        assert(others.contains(others[k]));
        lemma_without_rule_contains(policy, rule, others[k]);
        let j = choose|j: int| 0 <= j < policy.len() && policy[j] == others[k];
        assert(full[j] == filtered[k]);
        assert(rule_violated_view(full[j], c, h));
    }
    if policy.contains(rule) && rule_violated_view(a.rules[rule as int], c, h) {
        let j = choose|j: int| 0 <= j < policy.len() && policy[j] == rule;
        assert(full[j] == a.rules[rule as int]);
        assert(rule_violated_view(full[j], c, h));
    }
}

/// If present, the selected rule can be moved to the end after deleting all its occurrences,
/// without changing the policy's existential denial semantics.
pub proof fn lemma_policy_denies_removal_push(a: AnalyzerView, rule: nat,
    policy: Seq<nat>, c: RecordView, h: Seq<RecordView>)
    requires rule < a.rules.len(), policy.contains(rule),
        forall|i: int| 0 <= i < policy.len() ==> #[trigger] policy[i] < a.rules.len(),
    ensures denies_view(rules_of(a, policy), c, h)
        == denies_view(rules_of(a, without_rule(policy, rule)).push(a.rules[rule as int]), c, h),
{
    lemma_policy_denies_without_rule(a, rule, policy, c, h);
    semantics::lemma_policy_denies_push(rules_of(a, without_rule(policy, rule)),
        a.rules[rule as int], c, h);
}

/// Instantiate the append-shaped redundancy theorem for arbitrary order/duplicates.
pub proof fn lemma_removal_iff_covered(a: AnalyzerView, rule: nat, policy: Seq<nat>)
    requires rule < a.rules.len(), policy.contains(rule),
        forall|i: int| 0 <= i < policy.len() ==> #[trigger] policy[i] < a.rules.len(),
    ensures covers(a.domains, rules_of(a, without_rule(policy, rule)), a.rules[rule as int])
        == removal_preserves_decisions(a, rule, policy),
{
    let others = rules_of(a, without_rule(policy, rule));
    let r = a.rules[rule as int];
    semantics::theorem_redundant_iff_covered();
    assert(covers(a.domains, others, r) <==> forall|c: RecordView, h: Seq<RecordView>|
        in_domains(a.domains, c, h)
            ==> (#[trigger] denies_view(others.push(r), c, h) == denies_view(others, c, h)));
    if covers(a.domains, others, r) {
        assert forall|c: RecordView, h: Seq<RecordView>| in_domains(a.domains, c, h)
            implies (#[trigger] denies_view(rules_of(a, policy), c, h)
                == denies_view(others, c, h)) by {
            lemma_policy_denies_removal_push(a, rule, policy, c, h);
        }
    }
    if removal_preserves_decisions(a, rule, policy) {
        assert forall|c: RecordView, h: Seq<RecordView>| in_domains(a.domains, c, h)
            implies (#[trigger] denies_view(others.push(r), c, h)
                == denies_view(others, c, h)) by {
            lemma_policy_denies_removal_push(a, rule, policy, c, h);
        }
    }
}

/// The coverage verdict for the other rules also describes the effect of removing the id.
pub proof fn lemma_redundant_decisions(a: AnalyzerView, rule: nat,
    policy: Seq<nat>, v: InclusionView)
    requires rule < a.rules.len(),
        forall|i: int| 0 <= i < policy.len() ==> #[trigger] policy[i] < a.rules.len(),
        covered_spec(a, rule, without_rule(policy, rule), v),
    ensures redundant_spec(a, rule, policy, v),
{
    let p = rules_of(a, without_rule(policy, rule));
    let r = a.rules[rule as int];
    match v {
        InclusionView::Holds => {
            if policy.contains(rule) {
                lemma_removal_iff_covered(a, rule, policy);
            } else {
                assert forall|c: RecordView, h: Seq<RecordView>| in_domains(a.domains, c, h)
                    implies (#[trigger] denies_view(rules_of(a, policy), c, h)
                        == denies_view(p, c, h)) by {
                    lemma_policy_denies_without_rule(a, rule, policy, c, h);
                }
            }
        },
        InclusionView::Counterexample(cex) => {
            if policy.contains(rule) {
                assert forall|f: FreshChoice, c: RecordView, h: Seq<RecordView>|
                    admissible(a.domains, a.known, cex, f) && #[trigger] instantiates(cex, f, c, h)
                    implies in_domains(a.domains, c, h) && removal_fails(a, rule, policy)(c, h) by {
                    assert(uncovered(p, r)(c, h));
                    lemma_policy_denies_without_rule(a, rule, policy, c, h);
                }
                if cex_has_instance(a.domains, a.known, cex) {
                    let (f, c, h) = choose|f: FreshChoice, c: RecordView, h: Seq<RecordView>|
                        admissible(a.domains, a.known, cex, f) && #[trigger] instantiates(cex, f, c, h);
                    assert(in_domains(a.domains, c, h) && removal_fails(a, rule, policy)(c, h));
                    assert(!removal_preserves_decisions(a, rule, policy));
                }
            }
        },
        InclusionView::Exhausted => {},
    }
}

/// A realizable coverage counterexample explicitly witnesses that removal changes a decision.
pub proof fn lemma_redundant_counterexample_refutes(a: AnalyzerView, rule: nat,
    policy: Seq<nat>, cex: CexView)
    requires rule < a.rules.len(), policy.contains(rule),
        forall|i: int| 0 <= i < policy.len() ==> #[trigger] policy[i] < a.rules.len(),
        covered_spec(a, rule, without_rule(policy, rule), InclusionView::Counterexample(cex)),
        cex_has_instance(a.domains, a.known, cex),
    ensures !removal_preserves_decisions(a, rule, policy),
{
    lemma_redundant_decisions(a, rule, policy, InclusionView::Counterexample(cex));
}
}
