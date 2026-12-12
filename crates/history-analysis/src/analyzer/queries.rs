//! Coverage, redundancy, refinement and tail inclusion use the same numeric search.
#[cfg(verus_keep_ghost)]
use super::ordered::{
    lemma_covered_verdict, lemma_same_rules, lemma_strict_verdict, lemma_tail_orders,
    lemma_tail_verdict, lemma_transfer,
};
use super::{Inclusion, PolicyAnalyzer, RuleId, StoredRule, excluded};
use crate::constraint::{Atom, ConstId, Constraint, Operand, Operands, split};
use crate::tables::Tables;
use alloc::vec;
use alloc::vec::Vec;
use history_syntax::{Head, RegexExpr, Rule, RuleMode, Value};
use junco_core::{
    CompileError, HistoryError,
    flat::{FlatHead, FlatPair, FlatRegex, FlatRule},
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use {
    super::{ids_owned, lemma_ids_owned_concat, lemma_owned_valid},
    crate::{
        spec::analyzer::{
            ids_of, known_le, known_with, rule_known, rules_of, tail_constants, tail_rule,
            without_rule,
        },
        verify::{
            self as views, constraint_wf, frontend::*, policy_bridge as bridge,
            policy_firing as firing, policy_queries as policy_q, policy_removal as removal,
            verdict::*,
        },
    },
    history_semantics::{
        compile_verify as numeric,
        verify::refinement::{encoding, implementation, inclusion},
    },
    history_syntax::{
        Component, MAX_ARITY,
        spec::records::{FieldView, RecordView, RuleView, compatible},
    },
    junco_core::{
        compile::{registry_names, registry_ty},
        observation::SmallVecSpecFns,
        spec::{
            questions::{covers, inputs_int},
            semantics as sem,
        },
        verify::{encoding as enc, flatten as fl, record_language as rl},
    },
};

verus! {
broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas,
    vstd::seq_lib::lemma_seq_contains_after_push};
impl PolicyAnalyzer {
    /// Whether `by` covers every violation of the stored rule (`covered_spec`).
    pub fn covered(&self, rule: RuleId, by: &[RuleId]) -> (result: Result<Inclusion, HistoryError>)
        requires self.wf(),
        ensures junco_core::verify::history_specs::no_invariant_failure(result),
            ids_owned(self, seq![rule] + by@) ==> (result matches Err(error) ==> sem::resource_error(error)),
            !ids_owned(self, seq![rule] + by@) ==> result matches Err(HistoryError::UnknownId { .. }),
            ids_owned(self, seq![rule] + by@) ==> (result matches Ok(v)
                ==> crate::spec::analyzer::covered_spec(self@, rule@, ids_of(by@), v@)),
    {
        proof { lemma_ids_owned_concat(self, seq![rule], by@); }
        self.check_id(rule)?;
        self.check_ids(by)?;
        proof {
            assert(seq![rule][0] == rule);
            lemma_owned_valid(self, seq![rule]);
            lemma_owned_valid(self, by@);
        }
        let ordered = self.ordered()?;
        let target = match &ordered { Some(s) => s, None => self };
        proof {
            lemma_same_rules(*self, *target, by@);
            match &ordered {
                None => assert(orders_declared(self@, crate::spec::analyzer::policy_orders(self@.rules))),
                Some(s) => lemma_transfer(*self, s@),
            }
        }
        let result = target.covered_with(rule, by, None);
        proof {
            policy_q::lemma_selected_ids(*target, by@, None);
            if let Ok(v) = &result {
                if let Some(s) = &ordered { lemma_covered_verdict(*self, s@, rule@, ids_of(by@), (*v)@); }
            }
        }
        result
    }

    /// `Ok` iff `id` was issued by this analyzer and names one of its rules.
    fn check_id(&self, id: RuleId) -> (result: Result<(), HistoryError>)
        ensures result is Ok <==> ids_owned(self, seq![id]),
            result matches Err(error) ==> error matches HistoryError::UnknownId { .. },
    {
        proof { assert(seq![id][0] == id); }
        if id.1 == self.owner && id.0 < self.rules.len() { Ok(()) }
        else { Err(HistoryError::UnknownId { domain: "rule", id: id.0 as u64 }) }
    }

    /// `Ok` iff every id was issued by this analyzer and names one of its rules.
    fn check_ids(&self, ids: &[RuleId]) -> (result: Result<(), HistoryError>)
        ensures result is Ok <==> ids_owned(self, ids@),
            result matches Err(error) ==> error matches HistoryError::UnknownId { .. },
    {
        let mut i = 0;
        while i < ids.len()
            invariant i <= ids@.len(), ids_owned(self, ids@.take(i as int)),
            decreases ids@.len() - i,
        {
            let checked = self.check_id(ids[i]);
            if checked.is_err() {
                proof { assert(!ids_owned(self, ids@)) by { assert(seq![ids@[i as int]][0] == ids@[i as int]); } }
                return checked;
            }
            proof {
                assert(ids@.take(i as int + 1) =~= ids@.take(i as int).push(ids@[i as int]));
                assert(seq![ids@[i as int]][0] == ids@[i as int]);
            }
            i += 1;
        }
        proof { assert(ids@.take(i as int) =~= ids@); }
        Ok(())
    }

    /// Checks coverage after excluding every occurrence of `rule`, without a filtered allocation
    /// (`redundant_spec`; `Holds` proves removal preserves every decision).
    pub fn redundant(&self, rule: RuleId, policy: &[RuleId]) -> (result: Result<Inclusion, HistoryError>)
        requires self.wf(),
        ensures junco_core::verify::history_specs::no_invariant_failure(result),
            ids_owned(self, seq![rule] + policy@) ==> (result matches Err(error) ==> sem::resource_error(error)),
            !ids_owned(self, seq![rule] + policy@) ==> result matches Err(HistoryError::UnknownId { .. }),
            ids_owned(self, seq![rule] + policy@) ==> (result matches Ok(v)
                ==> crate::spec::analyzer::redundant_spec(self@, rule@, ids_of(policy@), v@)),
    {
        proof { lemma_ids_owned_concat(self, seq![rule], policy@); }
        self.check_id(rule)?;
        self.check_ids(policy)?;
        proof {
            assert(seq![rule][0] == rule);
            lemma_owned_valid(self, seq![rule]);
            lemma_owned_valid(self, policy@);
        }
        let ordered = self.ordered()?;
        let target = match &ordered { Some(s) => s, None => self };
        proof {
            lemma_same_rules(*self, *target, policy@);
            match &ordered {
                None => assert(orders_declared(self@, crate::spec::analyzer::policy_orders(self@.rules))),
                Some(s) => lemma_transfer(*self, s@),
            }
        }
        let result = target.covered_with(rule, policy, Some(rule))?;
        proof {
            policy_q::lemma_selected_ids(*target, policy@, Some(rule));
            assert(policy_q::selected_rule_ids(policy@, Some(rule)) == without_rule(rule_ids(policy@), rule@));
            let rest = without_rule(ids_of(policy@), rule@);
            assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] < self@.rules.len() by {
                assert(rest.contains(rest[i]));
                removal::lemma_without_rule_contains(ids_of(policy@), rule@, rest[i]);
            }
            if let Some(s) = ordered { lemma_covered_verdict(*self, s@, rule@, rest, result@); }
            removal::lemma_redundant_decisions(self@, rule@, rule_ids(policy@), result@);
        }
        Ok(result)
    }

    /// Whether `stricter` denies everything denied by `than` (`def:policy-refinement`:
    /// `at_least_as_strict_spec`).
    pub fn at_least_as_strict(&self, stricter: &[RuleId], than: &[RuleId])
        -> (result: Result<Inclusion, HistoryError>)
        requires self.wf(),
        ensures junco_core::verify::history_specs::no_invariant_failure(result),
            ids_owned(self, stricter@ + than@) ==> (result matches Err(error) ==> sem::resource_error(error)),
            !ids_owned(self, stricter@ + than@) ==> result matches Err(HistoryError::UnknownId { .. }),
            ids_owned(self, stricter@ + than@) ==> (result matches Ok(v)
                ==> crate::spec::analyzer::at_least_as_strict_spec(self@, ids_of(stricter@), ids_of(than@), v@)),
    {
        proof { lemma_ids_owned_concat(self, stricter@, than@); }
        self.check_ids(stricter)?;
        self.check_ids(than)?;
        proof { lemma_owned_valid(self, stricter@); lemma_owned_valid(self, than@); }
        let ordered = self.ordered()?;
        let target = match &ordered { Some(s) => s, None => self };
        proof {
            lemma_same_rules(*self, *target, stricter@);
            lemma_same_rules(*self, *target, than@);
            match &ordered {
                None => assert(orders_declared(self@, crate::spec::analyzer::policy_orders(self@.rules))),
                Some(s) => lemma_transfer(*self, s@),
            }
        }
        let result = target.strict_core(stricter, than);
        proof {
            if let Ok(v) = &result {
                if let Some(s) = &ordered { lemma_strict_verdict(*self, s@, ids_of(stricter@), ids_of(than@), (*v)@); }
            }
        }
        result
    }

    /// `at_least_as_strict_spec` on an order-ready analyzer, one coverage question per rule of `than`.
    fn strict_core(&self, stricter: &[RuleId], than: &[RuleId]) -> (result: Result<Inclusion, HistoryError>)
        requires analyzer_state_wf(*self), stored_ordered(*self), valid_ids(*self, stricter@), valid_ids(*self, than@),
            orders_declared(self@, crate::spec::analyzer::policy_orders(self@.rules)),
        ensures junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> sem::resource_error(error),
            result matches Ok(v) ==> crate::spec::analyzer::at_least_as_strict_spec(self@, ids_of(stricter@), ids_of(than@), v@),
    {
        let mut index = 0;
        while index < than.len()
            invariant index <= than@.len(), analyzer_state_wf(*self), stored_ordered(*self),
                orders_declared(self@, crate::spec::analyzer::policy_orders(self@.rules)),
                valid_ids(*self, stricter@), valid_ids(*self, than@),
                forall|j: int| 0 <= j < index ==> covers(crate::spec::analyzer::policy_orders(self@.rules), self@.domains,
                    rules_of(self@, rule_ids(stricter@)), self@.rules[than@[j]@ as int]),
            decreases than@.len() - index,
        {
            let inclusion = self.covered_with(than[index], stricter, None)?;
            proof { policy_q::lemma_selected_ids(*self, stricter@, None); }
            match inclusion {
                Inclusion::Holds => {},
                _ => {
                    proof {
                        assert(ids_of(than@)[index as int] == than@[index as int]@);
                        bridge::lemma_refinement_result(self@, ids_of(stricter@), ids_of(than@), index as int, inclusion@);
                    }
                    return Ok(inclusion);
                },
            }
            index += 1;
        }
        proof {
            bridge::lemma_refinement_holds(crate::spec::analyzer::policy_orders(self@.rules), self@,
                rule_ids(stricter@), rule_ids(than@));
        }
        Ok(Inclusion::Holds)
    }

    fn covered_with(&self, rule: RuleId, by: &[RuleId], exclude: Option<RuleId>)
        -> (result: Result<Inclusion, HistoryError>)
        requires analyzer_state_wf(*self), stored_ordered(*self),
            orders_declared(self@, crate::spec::analyzer::policy_orders(self@.rules)),
            rule.0 < self.rules@.len(), valid_ids(*self, by@),
        ensures junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> sem::resource_error(error),
            result matches Ok(v) ==> crate::spec::analyzer::covered_spec(self@, rule@, policy_q::selected_rule_ids(by@, exclude), v@),
    {
        let analyzed = &self.rules[rule.0];
        let ghost policy = policy_q::numeric_policy(*self, by@, exclude);
        let ghost left = policy_q::stored_numeric(*analyzed);
        proof {
            policy_q::lemma_stored_policy(*self, by@, exclude);
            views::table::lemma_structural_dag(analyzed.numeric);
            views::policy_source::lemma_numeric_rule(analyzed.numeric, analyzed.mode);
            assert(left.head =~= pins(analyzed.numeric.head@));
        }
        let constraint = match &analyzed.constraint {
            Some(g) => g,
            None => {
                proof {
                    assert(inclusion::n_covers(views::ndomains(self.universes), policy, left)) by {
                        assert forall|theta: junco_core::verify::history_specs::Subst,
                            word: Seq<junco_core::verify::history_specs::EventView>|
                            encoding::n_theta_ok(views::ndomains(self.universes), theta)
                            && encoding::n_history_in(views::ndomains(self.universes), word)
                            && encoding::n_rule_denies(left, theta, word)
                            implies encoding::n_policy_denies(policy, theta, word) by {
                            inclusion::lemma_rule_denies_iff(left, theta, word);
                        }
                    }
                    policy_q::lemma_covered_holds(*self, rule, by@, exclude);
                    assert forall|c: RecordView, h: Seq<RecordView>| #[trigger] inputs_int(Set::<FieldView>::empty(), c, h) by {}
                }
                return Ok(Inclusion::Holds);
            },
        };
        let atoms = self.policy_head_atoms(by, exclude);
        let operands = Operands::of(&atoms, self.universes.len());
        proof { views::policy_operands::lemma_policy_operands(*self, by@, exclude, atoms@, operands); }
        let cases = split(constraint, &operands, &self.universes)?;
        let ghost family = views::constraint_views(cases@).map(|v: implementation::ConstraintView| implementation::constraint_of(v));
        proof { firing::lemma_policy_split(*constraint, operands, self.universes, atoms@, cases@, policy); }
        let mut index = 0;
        while index < cases.len()
            invariant index <= cases@.len(), analyzer_state_wf(*self), stored_ordered(*self),
                orders_declared(self@, crate::spec::analyzer::policy_orders(self@.rules)),
                rule.0 < self.rules@.len(), valid_ids(*self, by@),
                policy == policy_q::numeric_policy(*self, by@, exclude),
                left == policy_q::stored_numeric(self.rules@[rule.0 as int]),
                stored_rule_wf(self.constants, self.universes, *analyzed),
                views::shape_wf(*constraint, operands, self.universes),
                constraint_codes_wf(self.constants, constraint@),
                implementation::constraint_of(constraint@) == inclusion::head_constraint(left.head),
                forall|pair: (Component, nat)| inclusion::head_pairs(policy).contains(pair)
                    ==> pair.0.0 < (history_syntax::MAX_ARITY as nat) && operands.register[pair.0.0 as int]
                        && views::codes(operands.constants[pair.0.0 as int].view()).contains(pair.1),
                forall|k: int, v: nat| 0 <= k < (history_syntax::MAX_ARITY as nat)
                    && views::codes(operands.constants[k].view()).contains(v)
                    ==> v == 0 || views::reconstruction::code_field(self.constants, Component(k as u8), v),
                views::constraint_views(cases@) == views::split_views(*constraint, operands, self.universes),
                inclusion::split_ok(views::ndomains(self.universes), inclusion::head_constraint(left.head),
                    inclusion::head_pairs(policy), family),
                family == views::constraint_views(cases@).map(|v: implementation::ConstraintView| implementation::constraint_of(v)),
                forall|j: int| 0 <= j < cases@.len() ==> constraint_wf(cases@[j]),
                forall|j: int| 0 <= j < index ==> inclusion::included_under(views::ndomains(self.universes),
                    implementation::constraint_of(cases@[j]@), inclusion::denial(left),
                    inclusion::firing_denials(views::ndomains(self.universes), policy, implementation::constraint_of(cases@[j]@))),
            decreases cases@.len() - index,
        {
            let case = &cases[index];
            proof {
                assert(cases@.to_set().contains(*case));
                assert(views::constraint_views(cases@).contains(case@));
                assert(family.contains(implementation::constraint_of(case@)));
            }
            #[cfg(verus_keep_ghost)]
            let difference = self.policy_difference(rule, by, exclude, case, constraint, &operands)?;
            #[cfg(not(verus_keep_ghost))]
            let difference = self.policy_difference(rule, by, exclude, case)?;
            let ghost input = NumericInput { left: inclusion::denial(left),
                right: inclusion::firing_denials(views::ndomains(self.universes), policy,
                    implementation::constraint_of(case@)) };
            #[cfg(verus_keep_ghost)]
            let decision = self.decide(case.copy(), difference, Ghost(input))?;
            #[cfg(not(verus_keep_ghost))]
            let decision = self.decide(case.copy(), difference)?;
            proof {
                crate::verify::policy_minimality::lemma_covered_decision_minimal(*self, rule, by@, exclude, input, *case, decision);
            }
            match decision.inclusion {
                Inclusion::Holds => {},
                _ => return Ok(decision.inclusion),
            }
            index += 1;
        }
        proof {
            inclusion::lemma_policy_reduction(views::ndomains(self.universes), policy, left, family);
            policy_q::lemma_covered_holds(*self, rule, by@, exclude);
            assert forall|c: RecordView, h: Seq<RecordView>| #[trigger] inputs_int(Set::<FieldView>::empty(), c, h) by {}
        }
        Ok(Inclusion::Holds)
    }

    fn policy_head_atoms(&self, by: &[RuleId], exclude: Option<RuleId>) -> (atoms: Vec<Atom>)
        requires analyzer_state_wf(*self), valid_ids(*self, by@),
        ensures head_atoms_ok(*self, by@, exclude, atoms@),
    {
        let mut atoms = Vec::new();
        let mut component = 0;
        while component < self.universes.len()
            invariant component <= self.universes@.len(), analyzer_state_wf(*self), valid_ids(*self, by@),
                views::atoms_wf(atoms@, (history_syntax::MAX_ARITY as nat)),
                forall|j: int| 0 <= j < atoms@.len() ==> #[trigger] atoms@[j].component < component,
                forall|j: int, k: int| 0 <= j < by@.len() && !excluded_id(by@[j], exclude) && 0 <= k < component
                    ==> match #[trigger] head_comparison(self.rules@[by@[j].0 as int].numeric.head@[k]) {
                        Some(v) => atoms@.contains(Atom { component: k as usize, operand: Operand::Constant(v), greater: false })
                            && atoms@.contains(Atom { component: k as usize, operand: Operand::Register, greater: false }), None => true,
                    },
                forall|j: int| 0 <= j < atoms@.len() ==> !atoms@[j].greater && match #[trigger] atoms@[j].operand {
                    Operand::Constant(v) => v == 0 || views::reconstruction::code_field(self.constants, Component(atoms@[j].component as u8), v as nat),
                    _ => true,
                },
            decreases self.universes@.len() - component,
        {
            let mut registered = false;
            let mut index = 0;
            while index < by.len()
                invariant index <= by@.len(), component < self.universes@.len(),
                    analyzer_state_wf(*self), valid_ids(*self, by@), views::atoms_wf(atoms@, (history_syntax::MAX_ARITY as nat)),
                    registered ==> atoms@.contains(Atom { component, operand: Operand::Register, greater: false }),
                    forall|j: int| 0 <= j < atoms@.len() ==> #[trigger] atoms@[j].component <= component,
                    forall|j: int, k: int| 0 <= j < by@.len() && !excluded_id(by@[j], exclude)
                        && 0 <= k <= component && (k < component || j < index)
                        ==> match #[trigger] head_comparison(self.rules@[by@[j].0 as int].numeric.head@[k]) {
                            Some(v) => atoms@.contains(Atom { component: k as usize, operand: Operand::Constant(v), greater: false })
                                && atoms@.contains(Atom { component: k as usize, operand: Operand::Register, greater: false }), None => true,
                        },
                    forall|j: int| 0 <= j < atoms@.len() ==> !atoms@[j].greater && match #[trigger] atoms@[j].operand {
                        Operand::Constant(v) => v == 0 || views::reconstruction::code_field(self.constants, Component(atoms@[j].component as u8), v as nat),
                        _ => true,
                    },
                decreases by@.len() - index,
            {
                let id = by[index];
                if !excluded(id, exclude) {
                    let other = &self.rules[id.0];
                    proof {
                        assert(stored_rule_wf(self.constants, self.universes, *other));
                        assert(other.numeric.head@.len() == (history_syntax::MAX_ARITY as nat));
                    }
                    let value = match other.numeric.head[component] {
                        FlatHead::Constant(value) => Some(value as ConstId),
                        FlatHead::Bind => Some(0), FlatHead::Any => None,
                    };
                    if let Some(value) = value {
                        if !registered {
                            let ghost previous = atoms@;
                            atoms.push(Atom { component, operand: Operand::Register, greater: false });
                            proof {
                                vstd::seq_lib::lemma_seq_contains_after_push(previous,
                                    Atom { component, operand: Operand::Register, greater: false },
                                    Atom { component, operand: Operand::Register, greater: false });
                            }
                            registered = true;
                        }
                        let ghost previous = atoms@;
                        proof { assert(previous.contains(Atom { component, operand: Operand::Register, greater: false })); }
                        atoms.push(Atom { component, operand: Operand::Constant(value), greater: false });
                        proof {
                            vstd::seq_lib::lemma_seq_contains_after_push(previous,
                                Atom { component, operand: Operand::Constant(value), greater: false },
                                Atom { component, operand: Operand::Register, greater: false });
                        }
                    }
                }
                index += 1;
            }
            component += 1;
        }
        atoms
    }

    /// Builds the difference against exactly the heads selected by one decided split case.
    fn policy_difference(&self, rule: RuleId, by: &[RuleId], exclude: Option<RuleId>,
        case: &Constraint,
        #[cfg(verus_keep_ghost)] start: &Constraint,
        #[cfg(verus_keep_ghost)] operands: &Operands) -> (result: Result<FlatPair<u64>, HistoryError>)
        requires analyzer_state_wf(*self), stored_ordered(*self),
            rule.0 < self.rules@.len(), valid_ids(*self, by@),
            views::shape_wf(*start, *operands, self.universes),
            views::split_views(*start, *operands, self.universes).contains(case@),
            constraint_wf(*case), constraint_codes_wf(self.constants, start@),
            inclusion::satisfiable(views::ndomains(self.universes), implementation::constraint_of(case@)),
            forall|pair: (Component, nat)| inclusion::head_pairs(policy_q::numeric_policy(*self, by@, exclude)).contains(pair)
                ==> pair.0.0 < (history_syntax::MAX_ARITY as nat) && operands.register@[pair.0.0 as int]
                    && views::codes(operands.constants@[pair.0.0 as int].view()).contains(pair.1),
            forall|k: int, v: nat| 0 <= k < operands.constants@.len()
                && views::codes(operands.constants@[k].view()).contains(v)
                ==> v == 0 || views::reconstruction::code_field(self.constants, Component(k as u8), v),
        ensures junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> sem::resource_error(error),
            result matches Ok(difference) ==> decision_ready(*self, NumericInput {
                left: inclusion::denial(policy_q::stored_numeric(self.rules@[rule.0 as int])),
                right: inclusion::firing_denials(views::ndomains(self.universes),
                    policy_q::numeric_policy(*self, by@, exclude), implementation::constraint_of(case@)),
            }, *case, difference),
    {
        let analyzed = &self.rules[rule.0];
        let ghost left = policy_q::stored_numeric(*analyzed);
        let mut tables = Tables::new(self.universes.len());
        let ghost empty = tables@;
        proof {
            views::table::lemma_structural_dag(analyzed.numeric);
            views::policy_source::lemma_numeric_rule(analyzed.numeric, analyzed.mode);
        }
        let denial = tables.denial(&analyzed.numeric, analyzed.mode)?;
        proof {
            lemma_append_payload(self.constants, empty, analyzed.numeric, tables@);
            assert(pair_ordered(*self, analyzed.numeric));
            lemma_append_ordered(*self, empty, analyzed.numeric, tables@);
            assert forall|theta: junco_core::verify::history_specs::Subst,
                word: Seq<junco_core::verify::history_specs::EventView>|
                junco_core::verify::history_specs::event_wf(theta, theta.len()) implies
                numeric::source_regex(tables@, denial as nat, theta, word)
                    == encoding::n_lang(theta, inclusion::denial(left), word) by {
                inclusion::lemma_denial_lang(left, theta, word);
            }
        }
        let mut matching: Vec<u32> = Vec::new();
        let mut index = 0;
        while index < by.len()
            invariant index <= by@.len(), analyzer_state_wf(*self), stored_ordered(*self), pair_ordered(*self, tables@),
                valid_ids(*self, by@), rule.0 < self.rules@.len(), views::table::dag(tables@),
                denial < tables.regexes@.len(), source_codes_wf(self.constants, tables@),
                views::shape_wf(*start, *operands, self.universes),
                views::split_views(*start, *operands, self.universes).contains(case@),
                constraint_wf(*case), inclusion::satisfiable(views::ndomains(self.universes), implementation::constraint_of(case@)),
                forall|pair: (Component, nat)| inclusion::head_pairs(policy_q::numeric_policy(*self, by@, exclude)).contains(pair)
                    ==> pair.0.0 < (history_syntax::MAX_ARITY as nat) && operands.register@[pair.0.0 as int]
                        && views::codes(operands.constants@[pair.0.0 as int].view()).contains(pair.1),
                forall|j: int| 0 <= j < matching@.len() ==> matching@[j] < tables.regexes@.len(),
                covering_prefix(*self, by@, exclude, index as int, *case, tables@, matching@),
                forall|theta: junco_core::verify::history_specs::Subst, word: Seq<junco_core::verify::history_specs::EventView>|
                    junco_core::verify::history_specs::event_wf(theta, theta.len())
                    ==> numeric::source_regex(tables@, denial as nat, theta, word)
                        == encoding::n_lang(theta, inclusion::denial(left), word),
            decreases by@.len() - index,
        {
            let other = by[index];
            let ghost before_tables = tables@;
            let ghost before_roots = matching@;
            let ghost mut added = None::<u32>;
            if !excluded(other, exclude) {
                proof {
                    views::policy_operands::lemma_selected_head_ready(*self, by@, exclude,
                        index as int, *start, *operands, case@);
                }
                let theirs = &self.rules[other.0];
                proof {
                    assert(stored_rule_wf(self.constants, self.universes, *theirs));
                    assert(policy_q::stored_numeric(*theirs).head =~= pins(theirs.numeric.head@));
                }
                if let Some(head) = &theirs.constraint {
                    proof {
                        firing::lemma_head_firing_exact(views::ndomains(self.universes), case@, head@);
                    }
                    if case.entails(head) {
                        let ghost previous = tables@;
                        proof {
                            views::table::lemma_structural_dag(theirs.numeric);
                            views::policy_source::lemma_numeric_rule(theirs.numeric, theirs.mode);
                        }
                        let root = tables.denial(&theirs.numeric, theirs.mode)?;
                        proof {
                            lemma_append_payload(self.constants, previous, theirs.numeric, tables@);
                            assert(pair_ordered(*self, theirs.numeric));
                            lemma_append_ordered(*self, previous, theirs.numeric, tables@);
                        }
                        proof {
                            added = Some(root);
                            assert(policy_q::stored_numeric(*theirs).head =~= pins(theirs.numeric.head@));
                            assert forall|theta: junco_core::verify::history_specs::Subst,
                                word: Seq<junco_core::verify::history_specs::EventView>|
                                junco_core::verify::history_specs::event_wf(theta, theta.len()) implies
                                numeric::source_regex(tables@, root as nat, theta, word)
                                    == encoding::n_lang(theta, inclusion::denial(policy_q::stored_numeric(*theirs)), word) by {
                                inclusion::lemma_denial_lang(policy_q::stored_numeric(*theirs), theta, word);
                            }
                        }
                        matching.push(root);
                    }
                } else {
                    proof { firing::lemma_unsatisfiable_head_does_not_fire(views::ndomains(self.universes),
                        implementation::constraint_of(case@), inclusion::head_constraint(policy_q::stored_numeric(*theirs).head)); }
                }
            }
            proof {
                lemma_covering_step(*self, by@, exclude, index as int, *case, before_tables,
                    before_roots, tables@, matching@, added);
            }
            index += 1;
        }
        let ghost roots = matching@;
        let ghost before_union = tables@;
        let covering = tables.push(FlatRegex::Union(matching))?;
        proof { views::table::lemma_frame_languages(before_union, tables@); }
        let ghost assembled = tables@;
        proof {
            assert(covering as nat == before_union.regexes@.len());
            assert forall|j: int| 0 <= j < roots.len() implies roots[j] < covering by {}
            match assembled.regexes@[covering as int] {
                FlatRegex::Union(children) => { assert(children@ == roots); },
                _ => { assert(false); },
            }
        }
        let difference = tables.difference(denial, covering)?;
        proof {
            views::policy_operands::lemma_known_split_case_codes(*self, *start, *operands, case@);
            assert forall|theta: junco_core::verify::history_specs::Subst, word: Seq<junco_core::verify::history_specs::EventView>|
                junco_core::verify::history_specs::event_wf(theta, theta.len()) implies
                numeric::source_regex(assembled, covering as nat, theta, word)
                    == encoding::n_lang(theta, inclusion::firing_denials(views::ndomains(self.universes),
                        policy_q::numeric_policy(*self, by@, exclude), implementation::constraint_of(case@)), word) by {
                policy_q::lemma_firing_prefix(*self, by@, exclude, *case, theta, word);
                reveal_with_fuel(numeric::source_regex, 1);
                assert forall|j: int| 0 <= j < roots.len() implies
                    numeric::source_regex(assembled, roots[j] as nat, theta, word)
                        == numeric::source_regex(before_union, roots[j] as nat, theta, word) by {}
                let children = match assembled.regexes@[covering as int] {
                    FlatRegex::Union(children) => children,
                    _ => arbitrary(),
                };
                assert(children@ == roots);
                if numeric::source_regex(assembled, covering as nat, theta, word) {
                    let j = choose|j: int| 0 <= j < children@.len() && children@[j] < covering
                        && numeric::source_regex(assembled, children@[j] as nat, theta, word);
                    assert(numeric::source_regex(before_union, roots[j] as nat, theta, word));
                }
                if exists|j: int| 0 <= j < roots.len()
                    && #[trigger] numeric::source_regex(before_union, roots[j] as nat, theta, word) {
                    let j = choose|j: int| 0 <= j < roots.len()
                        && numeric::source_regex(before_union, roots[j] as nat, theta, word);
                    assert(numeric::source_regex(assembled, children@[j] as nat, theta, word));
                    assert(numeric::source_regex(assembled, covering as nat, theta, word));
                }
                assert(numeric::source_regex(assembled, covering as nat, theta, word)
                    == (exists|j: int| 0 <= j < roots.len()
                        && #[trigger] numeric::source_regex(before_union, roots[j] as nat, theta, word)));
            }
        }
        Ok(difference)
    }

    /// Checks both tails under the same head. A counterexample has minimum history length.
    /// A failed lowering can retain field registrations and constants accepted before the error.
    #[allow(clippy::vec_init_then_push, reason = "`verus!` erases `Ghost(..)` arguments only outside macros like `vec!`")]
    pub fn tail_included(&mut self, head: &Head, left: &RegexExpr, right: &RegexExpr)
        -> (result: Result<Inclusion, CompileError>)
        requires old(self).wf(),
        ensures final(self).wf(), final(self).owner() == old(self).owner(),
            final(self)@.domains == old(self)@.domains, final(self)@.rules == old(self)@.rules,
            fl::registry_from(old(self).registry_view(),final(self).registry_view(),tail_rule(head@,left@,right@)),
            known_le(old(self)@.known, final(self)@.known),
            known_le(final(self)@.known, known_with(old(self)@.known,tail_constants(head@,left@,right@))),
            junco_core::verify::history_specs::no_invariant_compile_failure(result),
            result matches Err(e) ==> fl::compile_error(e,tail_rule(head@,left@,right@),old(self).registry_view(),MAX_ARITY as nat),
            sem::head_tails_wf(head@,left@,right@)
                && compatible(registry_ty(old(self).registry_view()), sem::rule_ty(tail_rule(head@,left@,right@)))
                && (registry_names(old(self).registry_view()) + sem::rule_fields(tail_rule(head@,left@,right@))).len() <= MAX_ARITY
                ==> (result is Ok || (result matches Err(CompileError::Runtime(e)) && sem::resource_error(e))),
            result matches Ok(v) ==> sem::head_tails_wf(head@,left@,right@)
                && final(self)@.known == known_with(old(self)@.known,tail_constants(head@,left@,right@))
                && crate::spec::analyzer::tail_included_spec(final(self)@,head@,left@,right@,v@),
    {
        let ghost before = *self;
        let ghost left_rule = Rule { mode: RuleMode::Forbid, head: *head, tail: *left, last: None };
        let ghost right_rule = Rule { mode: RuleMode::Forbid, head: *head, tail: *right, last: None };
        let left_result = self.lower_parts(RuleMode::Forbid, head, left);
        let (left_numeric, left_flat) = match left_result {
            Ok(pair) => pair,
            Err(e) => {
                proof {
                    tail_proof::registry_growth(head@,left@,right@,before.registry_view(),self.registry_view(),self.registry_view());
                    tail_proof::query_error(head@,left@,right@,before.registry_view(),before.registry_view(),false,e);
                    tail_proof::known_growth(before@.known,self@.known,self@.known,rule_known(left_rule@),rule_known(right_rule@));
                }
                return Err(e);
            },
        };
        let ghost first = *self;
        let right_result = self.lower_parts(RuleMode::Forbid, head, right);
        proof {
            tail_proof::registry_growth(head@,left@,right@,before.registry_view(),first.registry_view(),self.registry_view());
            tail_proof::known_growth(before@.known,first@.known,self@.known,rule_known(left_rule@),rule_known(right_rule@));
        }
        let (right_numeric, right_flat) = match right_result {
            Ok(pair) => pair,
            Err(e) => {
                proof { tail_proof::query_error(head@,left@,right@,before.registry_view(),first.registry_view(),true,e); }
                return Err(e);
            },
        };
        proof {
            lemma_lowered_frame(first.constants,self.constants,left_rule,left_flat,left_numeric);
            tail_proof::well_formed(left_rule,right_rule,left_flat,right_flat,self.registry_view());
        }
        let mut tails: Vec<StoredRule> = Vec::new();
        tails.push(self.stored_tail(&left_flat, left_numeric, Ghost(left_rule)));
        tails.push(self.stored_tail(&right_flat, right_numeric, Ghost(right_rule)));
        let flats = vec![left_flat, right_flat];
        let result = match self.tails_verdict(tails, flats) {
            Ok(v) => v,
            Err(e) => return Err(CompileError::Runtime(e)),
        };
        proof { assert(junco_core::spec::semantics::head_tails_wf(head@, left@, right@)); }
        Ok(result)
    }

    /// A lowered tail in stored-rule form.
    fn stored_tail(&self, #[allow(unused_variables, reason = "read only by proofs")] flat: &FlatRule<Value>, numeric: FlatPair<u64>, Ghost(r): Ghost<Rule>) -> (out: StoredRule)
        requires analyzer_state_wf(*self), r.mode == RuleMode::Forbid,
            fl::flattened(r, *flat, self.registry_view()), flat.source.head@.len() == MAX_ARITY,
            enc::lowering(flat.source, numeric, views::constant_book(self.constants), rl::value_equality()),
            rl::compiled(r, numeric, self.registry_view(), views::constant_book(self.constants)),
            junco_core::flat::verify::structural_wf(numeric), numeric_head_wf(numeric.head@),
            numeric.head@.len() == MAX_ARITY,
        ensures stored_rule_wf(self.constants, self.universes, out), out.original@ == r, out.flat@ == *flat,
    {
        proof { lemma_lowered_payload(self.constants, flat.source, numeric); }
        let constraint = Constraint::head(&numeric.head, &self.universes);
        proof { if let Some(g) = &constraint { lemma_head_payload(self.constants, numeric.head@, *g); } }
        StoredRule {
            #[cfg(verus_keep_ghost)] original: Ghost(r),
            #[cfg(verus_keep_ghost)] flat: Ghost(*flat),
            numeric, constraint, mode: RuleMode::Forbid,
        }
    }

    /// Decides tail inclusion with the two lowered tails standing in as the stored rules, so `ordered`
    /// derives the view for their `>` fields. Leaves the analyzer unchanged.
    fn tails_verdict(&mut self, mut tails: Vec<StoredRule>, mut flats: Vec<FlatRule<Value>>)
        -> (result: Result<Inclusion, HistoryError>)
        requires old(self).wf(), tails@.len() == 2, flats@.len() == 2,
            forall|i: int| 0 <= i < 2 ==> stored_rule_wf(old(self).constants, old(self).universes, #[trigger] tails@[i])
                && flats@[i] == tails@[i].flat@ && tails@[i].original@.mode == RuleMode::Forbid
                && tails@[i].original@.last is None,
            tails@[0].original@.head@ == tails@[1].original@.head@,
        ensures *final(self) == *old(self),
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> sem::resource_error(error),
            result matches Ok(v) ==> crate::spec::analyzer::tail_included_spec(old(self)@, tails@[0].original@.head@,
                tails@[0].original@.tail@, tails@[1].original@.tail@, v@),
    {
        let ghost lowered = *self;
        let ghost given = tails@;
        let ghost head = given[0].original@.head@;
        let ghost left = given[0].original@.tail@;
        let ghost right = given[1].original@.tail@;
        proof {
            assert(given[0].original@@ == (RuleView { mode: RuleMode::Forbid, head, tail: left, last: None }));
            assert(given[1].original@@ == (RuleView { mode: RuleMode::Forbid, head, tail: right, last: None }));
        }
        // The tails stand in as the stored rules so `ordered` derives the view for their `>` fields.
        core::mem::swap(&mut self.rules, &mut tails);
        core::mem::swap(&mut self.flats, &mut flats);
        let ghost tailed = *self;
        proof {
            assert forall|i: int| 0 <= i < self.rules@.len() implies stored_rule_wf(self.constants, self.universes, #[trigger] self.rules@[i]) by {}
            assert(tailed@.rules =~= seq![given[0].original@@, given[1].original@@]);
        }
        let ordered = self.ordered();
        core::mem::swap(&mut self.rules, &mut tails);
        core::mem::swap(&mut self.flats, &mut flats);
        proof { assert(*self == lowered); }
        let ordered = ordered?;
        let decided = match &ordered {
            None => {
                proof {
                    assert(pair_ordered(tailed, tails@[0].numeric) && pair_ordered(tailed, tails@[1].numeric));
                    lemma_tail_orders(head, left, right);
                    assert(orders_declared(self@, crate::spec::analyzer::tail_orders(left, right)));
                }
                self.tail_decision(&tails[0], &tails[1])
            },
            Some(s) => {
                proof {
                    assert(s@.rules.len() == s.rules@.len());
                    assert(s@.rules[0] == tails@[0].original@@ && s@.rules[1] == tails@[1].original@@);
                    assert(s.rules@[0].original@.tail@ == left && s.rules@[1].original@.tail@ == right);
                    lemma_tail_orders(head, left, right);
                    lemma_transfer(tailed, s@);
                }
                s.tail_decision(&s.rules[0], &s.rules[1])
            },
        };
        let result = decided?;
        proof {
            if let Some(s) = ordered { lemma_tail_verdict(tailed, self@, s@, head, left, right, result@); }
        }
        Ok(result)
    }

    /// Tail inclusion between two stored-form tails under their common head (`tail_included_spec`).
    fn tail_decision(&self, left: &StoredRule, right: &StoredRule) -> (result: Result<Inclusion, HistoryError>)
        requires analyzer_state_wf(*self), stored_rule_wf(self.constants, self.universes, *left),
            stored_rule_wf(self.constants, self.universes, *right),
            pair_ordered(*self, left.numeric), pair_ordered(*self, right.numeric),
            left.original@.head@ == right.original@.head@,
            orders_declared(self@, crate::spec::analyzer::tail_orders(left.original@.tail@, right.original@.tail@)),
        ensures junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> sem::resource_error(error),
            result matches Ok(v) ==> crate::spec::analyzer::tail_included_spec(self@, left.original@.head@,
                left.original@.tail@, right.original@.tail@, v@),
    {
        let left_numeric = &left.numeric;
        let right_numeric = &right.numeric;
        let ghost input = TailInput { left: left.original@, right: right.original@,
            left_numeric: *left_numeric, right_numeric: *right_numeric };
        proof {
            lemma_lowered_payload(self.constants, left.flat@.source, *left_numeric);
            assert(tail_input_wf(self.constants, input));
        }
        proof {
            assert(pins(left_numeric.head@) =~= crate::verify::record_numeric::template_head(*left_numeric));
        }
        let result = match Constraint::head(&left_numeric.head, &self.universes) {
            Some(constraint) => {
                proof { lemma_head_payload(self.constants, left_numeric.head@, constraint); }
                let mut tables = Tables::new(self.universes.len());
                let ghost empty = tables@;
                proof {
                    views::table::lemma_structural_dag(*left_numeric);
                    views::table::lemma_structural_dag(*right_numeric);
                    assert(views::table::dag(tables@));
                    assert(source_codes_wf(self.constants, tables@));
                }
                let left_root = tables.append(left_numeric)?;
                proof {
                    lemma_append_payload(self.constants, empty, *left_numeric, tables@);
                    lemma_append_ordered(*self, empty, *left_numeric, tables@);
                }
                let ghost first_tables = tables@;
                let right_root = tables.append(right_numeric)?;
                proof {
                    lemma_append_payload(self.constants, first_tables, *right_numeric, tables@);
                    lemma_append_ordered(*self, first_tables, *right_numeric, tables@);
                    assert forall|theta: junco_core::verify::history_specs::Subst, word: Seq<junco_core::verify::history_specs::EventView>|
                        numeric::source_regex(tables@, left_root as nat, theta, word)
                            == numeric::source_regex(*left_numeric, left_numeric.root as nat, theta, word) by {}
                }
                let ghost assembled = tables@;
                let difference = tables.difference(left_root, right_root)?;
                let ghost numeric_input = NumericInput {
                    left: views::policy_source::source_model(difference, difference.root as nat),
                    right: junco_core::verify::history_specs::Regex::Empty,
                };
                proof {
                    assert(source_codes_wf(self.constants, difference));
                    assert(difference_source(input, difference));
                    views::policy_source::lemma_source_model(difference);
                    assert(numeric_difference(numeric_input, difference));
                    assert(difference_language(input, numeric_input.left));
                    assert(decision_ready(*self, numeric_input, constraint, difference));
                }
                #[cfg(verus_keep_ghost)]
                let decided = self.decide(constraint, difference, Ghost(numeric_input))?;
                #[cfg(not(verus_keep_ghost))]
                let decided = self.decide(constraint, difference)?;
                proof { lemma_tail_decision_full(*self, input, numeric_input, constraint@, decided); }
                decided.inclusion
            }
            None => {
                proof {
                    lemma_no_candidates(*self, input);
                    assert forall|c: RecordView, h: Seq<RecordView>| #[trigger] inputs_int(Set::<FieldView>::empty(), c, h) by {}
                }
                Inclusion::Holds
            }
        };
        Ok(result)
    }
}
}

#[cfg(verus_keep_ghost)]
mod tail_proof {
    use crate::spec::analyzer::{known_le, known_with, tail_rule};
    use history_syntax::{MAX_ARITY, Rule, RuleMode, Ty, Value, spec::records::*};
    use junco_core::{
        CompileError,
        compile::*,
        flat::FlatRule,
        spec::{questions::KnownView, semantics as sem},
        verify::{dsl, flatten as fl},
    };
    use vstd::prelude::*;

    verus! {
    broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};

    pub(super) proof fn known_growth(base: KnownView, mid: KnownView, end: KnownView, l: KnownView, r: KnownView)
        requires known_le(base, mid), known_le(mid, known_with(base, l)),
            known_le(mid, end), known_le(end, known_with(mid, r)),
        ensures known_le(base, end), known_le(end, known_with(base, known_with(l, r))),
            mid == known_with(base,l) && end == known_with(mid,r) ==> end == known_with(base,known_with(l,r)),
    {
        let ab = known_with(base,l); let lr = known_with(l,r);
        let x = known_with(ab,r); let y = known_with(base,lr);
        assert(x.dom() =~= y.dom());
        assert forall|k: FieldView| #[trigger] x.contains_key(k) implies x[k] == y[k] by {
            assert(x[k] =~= y[k]);
        }
        assert(x =~= y);
        assert forall|k: FieldView| #[trigger] end.contains_key(k) implies end[k].subset_of(y[k]) by {
            assert(known_with(mid,r).contains_key(k));
            assert(end[k].subset_of(known_with(mid,r)[k]));
            if mid.contains_key(k) { assert(mid[k].subset_of(ab[k])); }
        }
        assert forall|k: FieldView| #[trigger] base.contains_key(k) implies base[k].subset_of(end[k]) by {
            assert(base[k].subset_of(mid[k])); assert(mid[k].subset_of(end[k]));
        }
    }

    proof fn query_rows(h: HeadView, l: RegexView, r: RegexView)
        ensures sem::rule_occurrences(tail_rule(h,l,r)) == h + sem::regex_occurrences(l) + sem::regex_occurrences(r),
    {
        let both = seq![l,r];
        let rows = both.map_values(|t: RegexView| sem::regex_occurrences(t));
        dsl::lemma_regex_occurrences(RegexView::Union(both));
        assert(rows =~= seq![sem::regex_occurrences(l), sem::regex_occurrences(r)]);
        reveal_with_fuel(Seq::flatten, 3);
        assert(rows.drop_first()[0] == sem::regex_occurrences(r));
        assert(rows.drop_first().drop_first() =~= Seq::<HeadView>::empty());
        assert(rows.drop_first().flatten() =~= sem::regex_occurrences(r));
        assert(rows.flatten() =~= sem::regex_occurrences(l) + sem::regex_occurrences(r));
        assert(h + rows.flatten() =~= h + sem::regex_occurrences(l) + sem::regex_occurrences(r));
    }

    /// The two flattenings share one registry. Therefore their combined occurrences fit
    /// in that registry and all constants of either tail agree on their field's type.
    pub(super) proof fn well_formed(l: Rule, r: Rule, lf: FlatRule<Value>, rf: FlatRule<Value>, fields: RegistryView)
        requires l.head@ == r.head@, fl::flattened(l,lf,fields), fl::flattened(r,rf,fields),
            lf.source.head@.len() == MAX_ARITY, rf.source.head@.len() == MAX_ARITY,
        ensures sem::head_tails_wf(l.head@,l.tail@,r.tail@),
    {
        let h = l.head@; let left = sem::regex_occurrences(l.tail@); let right = sem::regex_occurrences(r.tail@);
        let joint = tail_rule(h,l.tail@,r.tail@); let rows = sem::rule_occurrences(joint);
        let names = fields.map_values(|p:(FieldView, Option<Ty>)| p.0);
        query_rows(h,l.tail@,r.tail@);
        fl::lemma_regex_installed(lf.source.tests@,lf.source.regexes@,lf.source.root as nat,l.tail@,h,fields, MAX_ARITY as nat);
        fl::lemma_regex_installed(rf.source.tests@,rf.source.regexes@,rf.source.root as nat,r.tail@,h,fields, MAX_ARITY as nat);
        names.to_set_ensures();
        assert forall|i:int| 0 <= i < rows.len() implies fl::row_installed(#[trigger] rows[i],fields) by {
            if i < h.len() { assert(h[i] == rows[i]); assert(h.contains(rows[i])); }
            else if i < h.len() + left.len() { assert(left[i-h.len()] == rows[i]); assert(left.contains(rows[i])); }
            else { assert(right[i-h.len()-left.len()] == rows[i]); assert(right.contains(rows[i])); }
        }
        fl::lemma_orders_typed(lf.source.tests@,lf.source.regexes@,lf.source.root as nat,l.tail@,h,fields, MAX_ARITY as nat);
        fl::lemma_orders_typed(rf.source.tests@,rf.source.regexes@,rf.source.root as nat,r.tail@,h,fields, MAX_ARITY as nat);
        let parts = sem::regex_child_orders(seq![l.tail@, r.tail@]);
        assert(sem::rule_orders(joint) == parts.flatten());
        assert forall|f: FieldView| #[trigger] sem::rule_orders(joint).contains(f)
            implies registry_ty(fields).contains_key(f) && registry_ty(fields)[f] == Ty::Int by {
            dsl::lemma_flatten_contains(parts, f);
            let i = choose|i:int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(f);
            if i == 0 { assert(parts[i] == sem::regex_orders(l.tail@)); } else { assert(parts[i] == sem::regex_orders(r.tail@)); }
        }
        dsl::lemma_rule_types(joint, registry_ty(fields));
        dsl::lemma_rule_field_bound(joint,names);
        let both = seq![l.tail@, r.tail@];
        assert forall|i:int| 0 <= i < both.len() implies sem::regex_scoped(#[trigger] both[i], h) by { if i != 0 { assert(i == 1); } }
    }

    proof fn subquery(joint: RuleView, part: RuleView)
        requires forall|i:int| 0 <= i < sem::rule_occurrences(part).len() ==>
            sem::rule_occurrences(joint).contains(#[trigger] sem::rule_occurrences(part)[i]),
        ensures sem::rule_fields(part).subset_of(sem::rule_fields(joint)),
            forall|row:(FieldView,PatternView)| #[trigger] sem::rule_occurrences(part).contains(row) ==>
                sem::rule_occurrences(joint).contains(row),
    {
        let p = sem::rule_occurrences(part); let q = sem::rule_occurrences(joint);
        let pn = sem::occurrence_names(p); let qn = sem::occurrence_names(q);
        pn.to_set_ensures(); qn.to_set_ensures();
        assert forall|row:(FieldView,PatternView)| #[trigger] p.contains(row) implies q.contains(row) by { assert(p[p.index_of(row)] == row); }
        assert forall|f:FieldView| sem::rule_fields(part).contains(f) implies sem::rule_fields(joint).contains(f) by {
            let i = pn.index_of(f); assert(p[i].0 == f); assert(q.contains(p[i]));
            assert(qn[q.index_of(p[i])] == f);
        }
    }

    proof fn query_parts(h:HeadView, l:RegexView, r:RegexView)
        ensures ({ let j = tail_rule(h,l,r); let a = RuleView{mode:RuleMode::Forbid,head:h,tail:l,last:None}; let b = RuleView{mode:RuleMode::Forbid,head:h,tail:r,last:None};
            &&& sem::rule_fields(a).subset_of(sem::rule_fields(j)) && sem::rule_fields(b).subset_of(sem::rule_fields(j))
            &&& forall|row:(FieldView,PatternView)| #[trigger] sem::rule_occurrences(a).contains(row) ==> sem::rule_occurrences(j).contains(row)
            &&& forall|row:(FieldView,PatternView)| #[trigger] sem::rule_occurrences(b).contains(row) ==> sem::rule_occurrences(j).contains(row)
            &&& forall|x:(FieldView,Ty)| #[trigger] sem::rule_types(a).contains(x) ==> sem::rule_types(j).contains(x)
            &&& forall|x:(FieldView,Ty)| #[trigger] sem::rule_types(b).contains(x) ==> sem::rule_types(j).contains(x)
        }),
    {
        let joint = tail_rule(h,l,r); let rows = sem::rule_occurrences(joint);
        let left = RuleView{mode:RuleMode::Forbid,head:h,tail:l,last:None}; let right = RuleView{mode:RuleMode::Forbid,head:h,tail:r,last:None};
        let ls = sem::rule_occurrences(left); let rs = sem::rule_occurrences(right);
        query_rows(h,l,r);
        assert forall|i:int| 0 <= i < ls.len() implies rows.contains(#[trigger] ls[i]) by { assert(rows[i] == ls[i]); }
        subquery(joint,left);
        assert forall|i:int| 0 <= i < rs.len() implies rows.contains(#[trigger] rs[i]) by {
            if i < h.len() { assert(rows[i] == rs[i]); } else { assert(rows[i + sem::regex_occurrences(l).len()] == rs[i]); }
        }
        subquery(joint,right);
        let parts = sem::regex_child_orders(seq![l, r]);
        assert(sem::rule_orders(joint) == parts.flatten());
        assert(parts[0] == sem::regex_orders(l)); assert(parts[1] == sem::regex_orders(r));
        assert forall|f: FieldView| #[trigger] sem::rule_orders(left).contains(f) implies sem::rule_orders(joint).contains(f) by {
            dsl::lemma_flatten_contains(parts, f);
        }
        assert forall|f: FieldView| #[trigger] sem::rule_orders(right).contains(f) implies sem::rule_orders(joint).contains(f) by {
            dsl::lemma_flatten_contains(parts, f);
        }
        dsl::lemma_types_sub(left, joint);
        dsl::lemma_types_sub(right, joint);
    }

    /// Join the field provenance of both increments, including a partial second lowering.
    pub(super) proof fn registry_growth(h:HeadView, l:RegexView, r:RegexView, entry:RegistryView, mid:RegistryView, end:RegistryView)
        requires registry_wf(entry,MAX_ARITY as nat), registry_wf(mid,MAX_ARITY as nat), registry_wf(end,MAX_ARITY as nat),
            fl::registry_from(entry,mid, RuleView{mode:RuleMode::Forbid,head:h,tail:l,last:None}),
            fl::registry_from(mid,end, RuleView{mode:RuleMode::Forbid,head:h,tail:r,last:None}),
        ensures fl::registry_from(entry,end,tail_rule(h,l,r)),
    {
        let joint = tail_rule(h,l,r); let rows = sem::rule_occurrences(joint);
        let left = RuleView{mode:RuleMode::Forbid,head:h,tail:l,last:None}; let right = RuleView{mode:RuleMode::Forbid,head:h,tail:r,last:None};
        query_parts(h,l,r);
        lemma_registry_transitive(entry,mid,end); lemma_registry_monotone(mid,end,MAX_ARITY as nat);
        assert forall|k: FieldView| #[trigger] registry_ty(end).contains_key(k) && !registry_ty(entry).contains_key(k)
            implies fl::occurrence_has_type(joint,k,registry_ty(end)[k]) by {
            if registry_ty(mid).contains_key(k) { assert(fl::occurrence_has_type(left,k,registry_ty(end)[k])); }
            else { assert(fl::occurrence_has_type(right,k,registry_ty(end)[k])); }
        }
    }

    /// A right-tail type conflict may refer to a name first typed by the left tail.
    pub(super) proof fn query_error(h:HeadView, l:RegexView, r:RegexView, entry:RegistryView, mid:RegistryView,
        second:bool, err:CompileError)
        requires registry_wf(entry,MAX_ARITY as nat), registry_wf(mid,MAX_ARITY as nat),
            second ==> fl::registry_from(entry,mid, RuleView{mode:RuleMode::Forbid,head:h,tail:l,last:None}),
            !second ==> entry == mid,
            fl::compile_error(err,RuleView{mode:RuleMode::Forbid,head:h,tail:if second {r} else {l},last:None},mid,MAX_ARITY as nat),
        ensures fl::compile_error(err,tail_rule(h,l,r),entry,MAX_ARITY as nat),
    {
        let joint = tail_rule(h,l,r); let rows = sem::rule_occurrences(joint);
        let left = RuleView{mode:RuleMode::Forbid,head:h,tail:l,last:None}; let right = RuleView{mode:RuleMode::Forbid,head:h,tail:r,last:None};
        let part = if second {right} else {left};
        query_parts(h,l,r);
        lemma_registry_monotone(entry,mid,MAX_ARITY as nat);
        match err {
            CompileError::FieldCapacity {..} => {
                let a = registry_names(mid) + sem::rule_fields(part); let b = registry_names(entry) + sem::rule_fields(joint);
                assert(a.subset_of(b)); vstd::set_lib::lemma_len_subset(a,b);
            },
            CompileError::FieldType {field,expected,found} => {
                let f = field@;
                let ts = sem::rule_types(joint);
                assert(fl::occurrence_has_type(joint, f, found));
                if !(registry_ty(entry).contains_key(f) && registry_ty(entry)[f] == expected) {
                    let source = if fl::occurrence_has_type(part,f,expected) {part} else {left};
                    assert(fl::occurrence_has_type(source,f,expected));
                    assert(fl::occurrence_has_type(joint,f,expected));
                    if sem::rule_consistently_typed(joint) { dsl::lemma_type_row(joint, ts.index_of((f,expected))); }
                }
                if sem::rule_consistently_typed(joint) { dsl::lemma_type_row(joint, ts.index_of((f,found))); }
            },
            CompileError::UnboundVariable {..} => {
                let both = seq![l,r]; assert(both[0] == l); assert(both[1] == r);
            },
            _ => {},
        }
    }
    }
}
