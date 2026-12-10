//! Policy-head operand and split-case provenance for the executable query loop.
use super::*;
use super::{frontend::*, policy_firing, policy_queries as queries, reconstruction, verdict};
use crate::analyzer::{PolicyAnalyzer, RuleId};
use history_semantics::verify::refinement::{encoding, implementation, inclusion};
use history_syntax::Component;
use vstd::prelude::*;

verus! {

/// Collected head atoms provide each policy comparison and contain only known codes.
pub(crate) proof fn lemma_policy_operands(a: PolicyAnalyzer, ids: Seq<RuleId>,
    exclude: Option<RuleId>, atoms: Seq<Atom>, operands: Operands)
    requires analyzer_state_wf(a), valid_ids(a, ids), verdict::head_atoms_ok(a, ids, exclude, atoms),
        operands_of(operands, atoms), operands.register@.len() == (history_syntax::MAX_ARITY as nat),
    ensures operands.register@.len() == (history_syntax::MAX_ARITY as nat), operands.constants@.len() == (history_syntax::MAX_ARITY as nat),
        forall|p: (Component, nat)| #[trigger] inclusion::head_pairs(queries::numeric_policy(a, ids, exclude)).contains(p)
            ==> p.0.0 < (history_syntax::MAX_ARITY as nat) && operands.register[p.0.0 as int]
                && codes(operands.constants[p.0.0 as int].view()).contains(p.1),
        forall|i: int, v: nat| 0 <= i < (history_syntax::MAX_ARITY as nat)
            && #[trigger] codes(operands.constants[i].view()).contains(v)
            ==> v == 0 || reconstruction::code_field(a.constants, Component(i as u8), v),
        atoms_eq_closed(atoms),
{
    assert forall|j: int| 0 <= j < atoms.len() && #[trigger] atoms[j].greater implies atoms.contains(equality_atom(atoms[j])) by {
        assert(atoms[j].operand == atoms[j].operand);
    }
    let selected = queries::selected_ids(ids, exclude);
    let policy = queries::numeric_policy(a, ids, exclude);
    inclusion::lemma_head_pairs(policy);
    assert forall|i: int, v: nat| 0 <= i < (history_syntax::MAX_ARITY as nat)
        && #[trigger] codes(operands.constants[i].view()).contains(v)
        implies v == 0 || reconstruction::code_field(a.constants, Component(i as u8), v) by {
        lemma_codes(operands.constants[i].view());
        let x = choose|x: u32| operands.constants[i].view().contains(x) && x as nat == v;
        let j = choose|j: int| 0 <= j < atoms.len() && atoms[j].component == i
            && atoms[j].operand == Operand::Constant(x);
    }
    assert forall|p: (Component, nat)| #[trigger] inclusion::head_pairs(policy).contains(p)
        implies p.0.0 < (history_syntax::MAX_ARITY as nat) && operands.register[p.0.0 as int]
            && codes(operands.constants[p.0.0 as int].view()).contains(p.1) by {
        let j = choose|j: int| 0 <= j < policy.len()
            && encoding::n_head_field(policy[j].head, p.0) == Some(p.1);
        let id = selected[j];
        if let Some(excluded) = exclude {
            ids.lemma_filter_contains_rev(|id: RuleId| id.0 != excluded.0, id);
        }
        let pos = choose|pos: int| 0 <= pos < ids.len() && ids[pos] == id;
        let r = a.rules@[id.0 as int];
        let k = p.0.0 as int;
        assert(stored_rule_wf(a.constants, a.universes, r));
        assert(policy[j] == queries::stored_numeric(r));
        assert(policy[j].head == pins(r.numeric.head@));
        let x = verdict::head_comparison(r.numeric.head@[k])->Some_0;
        assert(x as nat == p.1);
        assert(atoms.contains(Atom { component: k as usize, operand: Operand::Constant(x), greater: false }));
        assert(atoms.contains(Atom { component: k as usize, operand: Operand::Register, greater: false }));
        assert(operands.constants[k].view().contains(x));
        lemma_codes(operands.constants[k].view());
    }
}

/// Every code introduced by split is from the existing case, operands, or a declared universe.
pub(crate) proof fn lemma_known_split_case_codes(a: PolicyAnalyzer, g: Constraint,
    operands: Operands, case: implementation::ConstraintView)
    requires analyzer_state_wf(a), shape_wf(g, operands, a.universes),
        verdict::constraint_codes_wf(a.constants, g@),
        split_views(g, operands, a.universes).contains(case),
        forall|i: int, v: nat| 0 <= i < (history_syntax::MAX_ARITY as nat)
            && #[trigger] codes(operands.constants[i].view()).contains(v)
            ==> v == 0 || reconstruction::code_field(a.constants, Component(i as u8), v),
    ensures verdict::constraint_codes_wf(a.constants, case),
{
    policy_firing::lemma_split_case_codes(g, operands, a.universes, case);
    assert forall|field: Component, v: nat| field.0 < case.len()
        && #[trigger] search_exec::register_names(implementation::register_of(case, field)).contains(v)
        implies reconstruction::code_field(a.constants, field, v) by {
        let i = field.0 as int;
        assert(implementation::register_of(case, field) == case[i]);
        assert(implementation::register_of(g@, field) == g@[i]);
        assert(field == Component(i as u8));
        if v != 0 {
            assert(register_codes(case[i]).contains(v)) by { match case[i] {
                implementation::RegisterView::Equals(_) => {}, implementation::RegisterView::Differs(_) => {},
            } }
            assert(register_codes(g@[i]).contains(v)
                || codes(operands.constants[i].view()).contains(v)
                || match domain_view(a.universes[i]) { Some(values) => values.contains(v), None => false });
            if register_codes(g@[i]).contains(v) {
                assert(verdict::constraint_codes_wf(a.constants, g@));
                assert(search_exec::register_names(implementation::register_of(g@, field)).contains(v)) by {
                    match g@[i] { implementation::RegisterView::Equals(_) => {}, implementation::RegisterView::Differs(_) => {} }
                }
            } else if codes(operands.constants[i].view()).contains(v) {
            } else {
                let ids = a.universes[i]->Some_0;
                lemma_codes((*ids)@);
                let j = choose|j: int| 0 <= j < (*ids)@.len() && (*ids)@[j] as nat == v;
                assert(a.constants.values@[v as int - 1].0 == field);
            }
        }
    }
}

/// A selected stored head is structurally decided by the policy split.
pub(crate) proof fn lemma_selected_head_ready(a: PolicyAnalyzer, ids: Seq<RuleId>,
    exclude: Option<RuleId>, index: int, start: Constraint, operands: Operands,
    case: implementation::ConstraintView)
    requires analyzer_state_wf(a), valid_ids(a, ids), 0 <= index < ids.len(),
        !verdict::excluded_id(ids[index], exclude),
        shape_wf(start, operands, a.universes), split_views(start, operands, a.universes).contains(case),
        forall|p: (Component, nat)| #[trigger] inclusion::head_pairs(queries::numeric_policy(a, ids, exclude)).contains(p)
            ==> p.0.0 < (history_syntax::MAX_ARITY as nat) && operands.register[p.0.0 as int]
                && codes(operands.constants[p.0.0 as int].view()).contains(p.1),
    ensures match a.rules@[ids[index].0 as int].constraint {
        Some(head) => policy_firing::head_firing_ready(case, head@), None => true,
    },
{
    let id = ids[index];
    let r = a.rules@[id.0 as int];
    let selected = queries::selected_ids(ids, exclude);
    let policy = queries::numeric_policy(a, ids, exclude);
    assert(stored_rule_wf(a.constants, a.universes, r));
    if let Some(excluded) = exclude {
        ids.lemma_filter_contains(|x: RuleId| x.0 != excluded.0, index);
    }
    assert(selected.contains(id));
    let j = choose|j: int| 0 <= j < selected.len() && selected[j] == id;
    assert(policy[j] == queries::stored_numeric(r));
    assert(policy[j].head == pins(r.numeric.head@));
    inclusion::lemma_head_pairs(policy);
    if let Some(head) = r.constraint {
        assert(head@.len() == (history_syntax::MAX_ARITY as nat));
        assert forall|k: int| 0 <= k < head@.len() implies match #[trigger] head@[k] {
            implementation::RegisterView::Equals(v) => operands.register[k]
                && codes(operands.constants[k].view()).contains(v),
            implementation::RegisterView::Differs(vs) => forall|v: nat| #[trigger] vs.contains(v)
                ==> operands.register[k] && codes(operands.constants[k].view()).contains(v),
        } by {
            let field = Component(k as u8);
            if let Some(x) = encoding::n_head_field(policy[j].head, field) {
                assert(inclusion::head_pairs(policy).contains((field, x)));
            }
            match r.numeric.head@[k] {
                junco_core::flat::FlatHead::Any => {}, junco_core::flat::FlatHead::Bind => {},
                junco_core::flat::FlatHead::Constant(_) => {},
            }
        }
        policy_firing::lemma_split_head_firing_ready(start, operands, a.universes, case, head@);
    }
}

} // verus!
