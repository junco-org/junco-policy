//! Numeric search and projection of its witnesses onto registered record fields.
use super::{
    Counterexample, GRAPH_BYTES, Inclusion, NumericDecision, PolicyAnalyzer, Slot, Symbolic,
    SymbolicRecord,
};
use crate::constraint::{Class, ConstId, Constraint, Letter, RegisterConstraint};
use crate::search::{SearchOutcome, search};
#[cfg(verus_keep_ghost)]
use crate::verify::{
    self as views, frontend::constants_wf, reconstruction, search_exec as exec, verdict::*,
};
use alloc::vec::Vec;
use history_semantics::SymbolicLanguage;
#[cfg(verus_keep_ghost)]
use history_semantics::{
    compile_verify as numeric, symbolic_language_verify as facade,
    verify::refinement::{encoding, implementation, search as paper},
};
use history_syntax::MAX_ARITY;
#[cfg(verus_keep_ghost)]
use junco_core::{
    FieldResolver, kernel::verify as model, observation::SmallVecSpecFns, spec::semantics as sem,
};
use junco_core::{HistoryError, flat::FlatPair};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
verus! { broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas}; }

verus! {
impl PolicyAnalyzer {
    /// Decides whether `difference` is empty under `constraint`.
    pub(super) fn decide(
        &self,
        constraint: Constraint,
        difference: FlatPair<u64>,
        #[cfg(verus_keep_ghost)] Ghost(input): Ghost<NumericInput>,
    ) -> (result: Result<NumericDecision, HistoryError>)
        requires decision_ready(*self, input, constraint, difference),
        ensures result matches Ok(v) ==> numeric_decision_ok(*self, input, constraint@, v),
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> sem::resource_error(error),
    {
        proof {
            assert(numeric::source_dag_wf(difference)) by { reveal(views::table::dag); }
            facade::lemma_aligned_compile_budget(GRAPH_BYTES);
        }
        let mut language = match SymbolicLanguage::compile(&difference, GRAPH_BYTES) {
            Ok(language) => language,
            Err(HistoryError::GraphBudget { .. }) => return Ok(NumericDecision {
                inclusion: Inclusion::Exhausted,
                #[cfg(verus_keep_ghost)]
                outcome: Ghost(paper::Outcome::Exhausted) }),
            Err(error) => return Err(error),
        };
        let ghost original = language;
        let ghost start = paper::Item { constraint: implementation::constraint_of(constraint@),
            state: model::lift_regex(facade::graph(language), facade::root(language)) };
        let ghost vocabulary = exec::root_vocabulary(language, self.universes, constraint@);
        proof {
            lemma_root_payload(*self, language, difference, constraint@);
            lemma_pair_atoms_ordered(*self, difference,
                history_semantics::symbolic_verify::regex_primitives(model::lift_regex(facade::graph(language), facade::root(language))));
            assert(views::constraint_unique::universes_distinct(self.universes));
            assert forall|theta: junco_core::verify::history_specs::Subst, word: Seq<junco_core::verify::history_specs::EventView>|
                junco_core::verify::history_specs::event_wf(theta, theta.len()) implies
                    history_semantics::verify::refinement::encoding::n_lang(theta, start.state, word)
                        == (encoding::n_lang(theta, input.left, word)
                            && !encoding::n_lang(theta, input.right, word)) by {
                assert(model::regex_lang(facade::graph(language), theta, facade::root(language), word)
                    == numeric::source_regex(difference, difference.root as nat, theta, word));
                reveal(model::regex_lang);
            }
            assert(paper::initial_ok(start.state, input.left, input.right));
        }
        let outcome = match search(&mut language, &self.universes, constraint) {
            Ok(outcome) => outcome,
            Err(HistoryError::GraphBudget { .. }) => return Ok(NumericDecision {
                inclusion: Inclusion::Exhausted,
                #[cfg(verus_keep_ghost)]
                outcome: Ghost(paper::Outcome::Exhausted) }),
            Err(error) => return Err(error),
        };
        proof {
            lemma_result_outcome(views::ndomains(self.universes), start, exec::outcome_view(outcome));
            lemma_refutation_input(*self, start, outcome, vocabulary);
            lemma_outcome_difference(views::ndomains(self.universes), start,
                input, exec::outcome_view(outcome));
        }
        match outcome {
            SearchOutcome::Holds => {
                Ok(NumericDecision { inclusion: Inclusion::Holds,
                    #[cfg(verus_keep_ghost)]
                    outcome: Ghost(paper::Outcome::Holds) })
            }
            SearchOutcome::Refuted(refutation) => {
                #[cfg(verus_keep_ghost)]
                let counterexample = self.counterexample(&refutation.constraint, &refutation.letters, refutation.alphabets)?;
                #[cfg(not(verus_keep_ghost))]
                let counterexample = self.counterexample(&refutation.constraint, &refutation.letters)?;
                let result = NumericDecision { inclusion: Inclusion::Counterexample(counterexample),
                    #[cfg(verus_keep_ghost)]
                    outcome: Ghost(exec::outcome_view(outcome)) };
                proof {
                    reveal(exec::refutation_ready);
                    lemma_numeric_refutation(*self, input, constraint@, refutation.constraint,
                        refutation.letters@, refutation.alphabets@, result);
                }
                Ok(result)
            }
        }
    }
}
}

impl PolicyAnalyzer {
    /// Builds a candidate and history from a refuting constraint and letter sequence.
    ///
    /// A register takes the constant the constraint pins it to, the first remaining value of a
    /// finite domain, or a fresh value. A component that a letter leaves unmatched takes a fresh
    /// value, distinct from every other one; a finite component never is unmatched. Fails with
    /// [`HistoryError::IdExhausted`] if the fresh values do not fit `usize`.
    #[verus_verify]
    #[verus_spec(result =>
        requires crate::verify::reconstruction::reconstruction_input(self.constants,
            self.universes, *constraint, letters@, alphabets@),
        ensures result matches Ok(c) ==> crate::verify::reconstruction::reconstructed(self.constants,
            self.universes, *constraint, letters@, alphabets@, c),
            junco_core::verify::history_specs::no_invariant_failure(result),
            result matches Err(error) ==> sem::resource_error(error))]
    fn counterexample(
        &self,
        constraint: &Constraint,
        letters: &[Letter],
        #[cfg(verus_keep_ghost)] alphabets: Ghost<Seq<Set<junco_core::kernel::verify::Primitive>>>,
    ) -> Result<Counterexample, HistoryError> {
        #[cfg(verus_keep_ghost)]
        use crate::verify::{
            component_at, component_index, domain_view, lemma_codes, lemma_constraint_possible,
            reconstruction::*, register_possible, register_sat,
        };
        proof! {
            lemma_known_codes(self.constants);
            lemma_constraint_possible(*constraint, self.universes);
        }
        let arity = self.universes.len();
        let mut fresh: usize = 0;
        let mut candidate = [Slot::Fresh(0); MAX_ARITY];
        let mut component: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            arity == self.universes@.len(), arity == MAX_ARITY,
            1 <= arity <= MAX_ARITY,
            component <= arity, fresh <= component,
            reconstruction_input(self.constants, self.universes, *constraint, letters@, alphabets@),
            forall|k: int| 0 <= k < component ==> candidate_field_ok(self.constants,
                self.universes, *constraint, k, candidate[k]@),
            forall|k: int| #![trigger candidate[k]@] 0 <= k < component ==> (candidate[k]@ matches
                history_semantics::verify::refinement::implementation::SlotView::Fresh(n) ==> n < fresh),
            forall|k: int| 0 <= k < arity ==> register_possible(constraint.0[k], self.universes[k]),
            decreases arity - component,
        ))]
        while component < arity {
            proof! {
                lemma_input_field(self.constants, self.universes, *constraint,
                    letters@, alphabets@, component);
            }
            let register = &constraint.0[component];
            let slot = match (register, &self.universes[component]) {
                (RegisterConstraint::Equals(value), _) => Slot::Constant(*value),
                (RegisterConstraint::Differs(_), Some(values)) => {
                    let slice: &[ConstId] = values;
                    proof! { lemma_codes(slice@); }
                    match register.witness(slice) {
                        Some(value) => Slot::Constant(value),
                        None => {
                            proof! {
                                let v = choose|v: nat| crate::verify::codes(slice@).contains(v)
                                    && register_sat(register@, v);
                                let i = choose|i: int| 0 <= i < slice@.len() && slice@[i] as nat == v;
                                assert(false);
                            }
                            panic!("constraints are satisfiable in their universe")
                        }
                    }
                }
                (RegisterConstraint::Differs(_), None) => {
                    let slot = Slot::Fresh(fresh);
                    fresh = match fresh.checked_add(1) {
                        Some(next) => next,
                        None => {
                            return Err(HistoryError::IdExhausted {
                                domain: "fresh value",
                            });
                        }
                    };
                    slot
                }
            };
            proof! {
                let field = component_at(component);
                assert(component_index(field) == component);
                lemma_register_known(self.constants, field, constraint.0[component as int]@);
                assert(candidate_field_ok(self.constants, self.universes, *constraint, component as int, slot@));
            }
            candidate[component] = slot;
            component += 1;
        }
        let candidate_values = self.components(&candidate[..arity]);
        let mut values = Vec::<SymbolicRecord>::with_capacity(letters.len());
        proof_decl! {
            let ghost mut slots_history: Seq<Seq<history_semantics::verify::refinement::implementation::SlotView>>
                = Seq::empty();
        }
        let mut index: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            arity == self.universes@.len(), arity == MAX_ARITY,
            1 <= arity <= MAX_ARITY,
            index <= letters@.len(), values@.len() == index, slots_history.len() == index,
            candidate_values@ == components_of_slots(self.constants, slot_views(candidate@.take(arity as int))),
            forall|i: int| 0 <= i < index ==> values@[i]@ == components_of_slots(self.constants, slots_history[i]),
            fresh <= arity * (index + 1),
            reconstruction_input(self.constants, self.universes, *constraint, letters@, alphabets@),
            slot_wf(self.constants, slot_views(candidate@.take(arity as int))),
            forall|k: int| 0 <= k < arity ==> candidate_field_ok(self.constants,
                self.universes, *constraint, k, candidate[k]@),
            forall|k: int| #![trigger candidate[k]@] 0 <= k < arity ==> (candidate[k]@ matches
                history_semantics::verify::refinement::implementation::SlotView::Fresh(n) ==> n < fresh),
            forall|i: int| 0 <= i < index ==> slot_wf(self.constants, slots_history[i])
                && forall|k: int| 0 <= k < arity ==> history_field_matches(slot_views(candidate@.take(arity as int)), letters@[i]@,
                    k, slots_history[i][k]) && slot_domain(slots_history[i][k], domain_view(self.universes[k])),
            forall|i: int, k: int| #![trigger slots_history[i][k]] 0 <= i < index && 0 <= k < arity
                ==> (slots_history[i][k] matches
                    history_semantics::verify::refinement::implementation::SlotView::Fresh(n) ==> n < fresh),
            decreases letters@.len() - index,
        ))]
        while index < letters.len() {
            let letter = &letters[index];
            proof! {
                assert(letter@ == letters@[index as int]@);
                assert(letter_codes_ok(self.constants, crate::verify::ndomains(self.universes),
                    letter@, alphabets@[index as int]));
            }
            let mut slots = [Slot::Fresh(0); MAX_ARITY];
            let mut component: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            arity == self.universes@.len(), arity == MAX_ARITY,
            1 <= arity <= MAX_ARITY,
                component <= arity, index < letters@.len(), values@.len() == index, slots_history.len() == index,
                fresh <= arity * (index + 1) + component,
                reconstruction_input(self.constants, self.universes, *constraint, letters@, alphabets@),
                letter@ == letters@[index as int]@,
                letter_codes_ok(self.constants, crate::verify::ndomains(self.universes),
                    letter@, alphabets@[index as int]),
                slot_wf(self.constants, slot_views(candidate@.take(arity as int))),
                forall|k: int| 0 <= k < arity ==> candidate_field_ok(self.constants,
                    self.universes, *constraint, k, candidate[k]@),
                forall|k: int| #![trigger candidate[k]@] 0 <= k < arity ==> (candidate[k]@ matches
                    history_semantics::verify::refinement::implementation::SlotView::Fresh(n) ==> n < fresh),
                forall|k: int| 0 <= k < component ==> history_field_matches(slot_views(candidate@.take(arity as int)), letter@,
                    k, slots[k]@) && slot_domain(slots[k]@, domain_view(self.universes[k])) && match slots[k]@ {
                        history_semantics::verify::refinement::implementation::SlotView::Code(v) =>
                            code_field(self.constants, component_at(k as usize), v), _ => true },
                forall|i: int| #![trigger slots_history[i]] 0 <= i < index
                    ==> slot_wf(self.constants, slots_history[i]),
                forall|i: int, k: int| #![trigger slots_history[i][k]] 0 <= i < index && 0 <= k < arity
                    ==> (slots_history[i][k] matches
                        history_semantics::verify::refinement::implementation::SlotView::Fresh(n) ==> n < fresh),
                forall|k: int| #![trigger slots[k]@] 0 <= k < component ==> (slots[k]@ matches
                    history_semantics::verify::refinement::implementation::SlotView::Fresh(n) ==> n < fresh),
                decreases arity - component,
            ))]
            while component < arity {
                let slot = match letter.class(component) {
                    Some(Class::Constant(value)) => Slot::Constant(value),
                    Some(Class::Register) => candidate[component],
                    None => {
                        let slot = Slot::Fresh(fresh);
                        fresh = match fresh.checked_add(1) {
                            Some(next) => next,
                            None => {
                                return Err(HistoryError::IdExhausted {
                                    domain: "fresh value",
                                });
                            }
                        };
                        slot
                    }
                };
                proof! {
                    assert(history_field_matches(slot_views(candidate@.take(arity as int)), letter@, component as int, slot@));
                    lemma_history_field(self.constants, self.universes, slot_views(candidate@.take(arity as int)),
                        letter@, alphabets@[index as int], component, slot@);
                }
                slots[component] = slot;
                component += 1;
            }
            values.push(self.components(&slots[..arity]));
            proof! {
                slots_history = slots_history.push(slot_views(slots@.take(arity as int)));
                assert(fresh <= arity * (index + 2)) by(nonlinear_arith)
                    requires fresh <= arity * (index + 1) + arity;
            }
            index += 1;
        }
        let result = Counterexample {
            candidate: candidate_values,
            history: values,
        };
        proof! {
            assert(constructed(self.constants, self.universes, *constraint, letters@, slot_views(candidate@.take(arity as int)), slots_history));
            assert(result@.history =~= slots_history.map(
                |i: int, row: Seq<history_semantics::verify::refinement::implementation::SlotView>|
                    components_of_slots(self.constants, row)));
            assert(result@ == cex_of_slots(self.constants, slot_views(candidate@.take(arity as int)), slots_history));
            lemma_reconstruction(self.constants, self.universes, *constraint, letters@, alphabets@,
                slot_views(candidate@.take(arity as int)), slots_history);
            assert(reconstructed(self.constants, self.universes, *constraint, letters@, alphabets@, result));
        }
        Ok(result)
    }
}

verus! {
impl PolicyAnalyzer {
    fn components(&self, slots: &[Slot]) -> (out: SymbolicRecord)
        requires reconstruction::slot_wf(self.constants, reconstruction::slot_views(slots@)),
            constants_wf(self.constants),
        ensures out@ == reconstruction::components_of_slots(self.constants, reconstruction::slot_views(slots@)),
    {
        let fields = self.constants.registry.entries();
        let ghost view = reconstruction::slot_views(slots@);
        let mut values = Vec::with_capacity(fields.len());
        let mut i = 0;
        while i < fields.len()
            invariant i <= fields.len(), fields@ == self.constants.registry.rows(),
                fields.len() <= slots.len(),
                reconstruction::slot_wf(self.constants, view), view == reconstruction::slot_views(slots@),
                reconstruction::symbol_views(values@) == reconstruction::project_prefix(self.constants, view, i as nat),
            decreases fields.len() - i,
        {
            let ghost before = values@;
            match slots[i] {
                Slot::Constant(code) => {
                    assert(view[i as int] == slots@[i as int]@);
                    assert(reconstruction::code_field(self.constants, views::component_at(i), code as nat));
                    values.push((fields[i].0.clone(), Symbolic::Constant(self.constants.values[code as usize - 1].1.clone())));
                },
                Slot::Fresh(n) => values.push((fields[i].0.clone(), Symbolic::Fresh(n as u64))),
            }
            assert(reconstruction::symbol_views(values@) =~= reconstruction::project_prefix(self.constants, view, (i+1) as nat));
            i += 1;
        }
        SymbolicRecord(values)
    }
}
}
