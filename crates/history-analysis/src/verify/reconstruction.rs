//! Slot and letter coherence shared by search and counterexample reconstruction.

use super::frontend::{constants_wf, universes_wf};
use super::{
    component_at, component_index, constraint_wf, domain_view, lemma_constraint_sat, ndomains,
    register_entails, register_sat,
};
use crate::analyzer::{Constants, Counterexample, Inclusion, Slot, Symbolic, SymbolicRecord};
use crate::constraint::{Constraint, Letter, Universes};
use alloc::string::String;
use history_semantics::verify::refinement::{encoding, implementation, inclusion, search};
use history_syntax::{
    Component,
    spec::records::{FieldView, field_names},
};
use junco_core::FieldResolver;
use junco_core::kernel::verify as model;
use junco_core::spec::questions as analyzer;
use junco_core::verify::history_specs::{self as language};
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::std_specs::vec::group_vec_axioms,
    vstd::set::group_set_lemmas};

pub(crate) open spec fn code_field(constants: Constants, field: Component,
    code: nat) -> bool
{
    code == 0 || (code <= constants.values@.len() && constants.values@[code as int - 1].0 == field)
}

pub(crate) open spec fn slot_wf(constants: Constants,
    slots: Seq<implementation::SlotView>) -> bool
{
    slots.len() == history_syntax::MAX_ARITY
        && forall|i: int| #![trigger slots[i]] 0 <= i < slots.len() ==> match slots[i] {
        implementation::SlotView::Code(v) => code_field(constants, component_at(i as usize), v),
        implementation::SlotView::Fresh(_) => true,
    }
}

pub(crate) open spec fn letter_coherent(final_constraint: implementation::ConstraintView,
    letter: implementation::LetterView, atoms: Set<model::Primitive>) -> bool
{
    &&& 1 <= final_constraint.len() <= history_syntax::MAX_ARITY
    &&& letter.classes.len() == final_constraint.len()
    &&& letter.registers.len() == final_constraint.len()
    &&& forall|p: model::Primitive| #[trigger] atoms.contains(p) ==> encoding::atom_field(p).0 < final_constraint.len()
        && match encoding::atom_term(p) {
            model::GTerm::Variable(c2) => encoding::atom_field(p) == c2,
            model::GTerm::Constant(_) => true,
            model::GTerm::Absent => false,
        }
    // An order atom reads a single named value, and its register operand is pinned.
    &&& forall|p: model::Primitive| #[trigger] atoms.contains(p) && p is Gt ==>
        (implementation::letter_class(letter, encoding::atom_field(p)) matches Some(implementation::ClassView::Constant(_)))
        && (encoding::atom_term(p) is Variable ==>
            implementation::letter_register(letter, encoding::atom_field(p)) is Constant)
    &&& forall|c: Component| #![trigger implementation::letter_register(letter, c)]
        c.0 < final_constraint.len() ==> match implementation::letter_register(letter, c) {
            implementation::ClassView::Constant(v) => implementation::register_of(
                final_constraint, c) == implementation::RegisterView::Equals(v),
            implementation::ClassView::Register =>
                (atoms.contains(model::Primitive::Eq(c, model::GTerm::Variable(c)))
                    || implementation::letter_class(letter, c)
                        == Some(implementation::ClassView::Register)) ==> {
                    &&& forall|v: nat| #[trigger] atoms.contains(
                        model::Primitive::Eq(c, model::GTerm::Constant(v)))
                        ==> register_entails(implementation::register_of(final_constraint, c),
                            implementation::RegisterView::Differs(Set::empty().insert(v)))
                    &&& implementation::letter_class(letter, c)
                        matches Some(implementation::ClassView::Constant(v))
                        ==> register_entails(implementation::register_of(final_constraint, c),
                            implementation::RegisterView::Differs(Set::empty().insert(v)))
                },
        }
    &&& forall|c: Component| c.0 < final_constraint.len() && #[trigger] implementation::letter_class(letter, c)
        == Some(implementation::ClassView::Register)
        ==> implementation::letter_register(letter, c) == implementation::ClassView::Register
}

/// Coherence on fewer atoms.
pub(crate) proof fn lemma_letter_coherent_restrict(final_constraint: implementation::ConstraintView,
    letter: implementation::LetterView, a: Set<model::Primitive>, b: Set<model::Primitive>)
    requires letter_coherent(final_constraint, letter, a), b.subset_of(a),
    ensures letter_coherent(final_constraint, letter, b),
{
    assert forall|p: model::Primitive| #[trigger] b.contains(p) implies a.contains(p) by {}
}

pub(crate) open spec fn letter_codes_ok(constants: Constants,
    domains: encoding::NDomains, letter: implementation::LetterView,
    atoms: Set<model::Primitive>) -> bool
{
    &&& domains.len() == (history_syntax::MAX_ARITY as nat)
    &&& letter.classes.len() == domains.len() && letter.registers.len() == domains.len()
    &&& forall|c: Component| #![trigger implementation::letter_class(letter, c)]
        c.0 < domains.len() ==> match implementation::letter_class(letter, c) {
            None => encoding::n_domain(domains, c) is None,
            Some(implementation::ClassView::Register) => true,
            Some(implementation::ClassView::Constant(v)) => code_field(constants, c, v)
                && (encoding::n_domain(domains, c) matches Some(values) ==> values.contains(v)),
        }
    &&& forall|c: Component| c.0 < domains.len() ==> (#[trigger] implementation::letter_register(letter, c)
        matches implementation::ClassView::Constant(v) ==> code_field(constants, c, v))
    &&& forall|p: model::Primitive| #[trigger] atoms.contains(p) ==> match encoding::atom_term(p) {
        model::GTerm::Constant(v) => code_field(constants, encoding::atom_field(p), v),
        model::GTerm::Variable(_) => true,
        model::GTerm::Absent => false,
    }
}

impl View for Slot {
    type V = implementation::SlotView;
    open(crate) spec fn view(&self) -> Self::V {
        match self { Slot::Constant(v) => implementation::SlotView::Code(*v as nat),
            Slot::Fresh(n) => implementation::SlotView::Fresh(*n as nat) }
    }
}

impl View for Symbolic {
    type V = analyzer::SymbolicView;
    open spec fn view(&self) -> Self::V {
        match self { Symbolic::Constant(v) => analyzer::SymbolicView::Constant(*v),
            Symbolic::Fresh(n) => analyzer::SymbolicView::Fresh(*n as nat) }
    }
}

/// Symbolic values and their field names in emitted order.
pub open spec fn symbol_views(rows: Seq<(String, Symbolic)>) -> analyzer::SymbolicRecordView {
    rows.map_values(|p: (String, Symbolic)| (p.0, p.1@))
}

impl View for SymbolicRecord {
    type V = analyzer::SymbolicRecordView;
    open spec fn view(&self) -> Self::V { symbol_views(self.0@) }
}

/// `CexView`: the symbolic candidate and history.
impl View for Counterexample {
    type V = analyzer::CexView;
    open spec fn view(&self) -> Self::V {
        analyzer::CexView { candidate: self.candidate@,
            history: self.history@.map(|i: int, c: SymbolicRecord| c@) }
    }
}

/// `InclusionView`: the verdict the `*_spec` predicates are stated over.
impl View for Inclusion {
    type V = analyzer::InclusionView;
    open spec fn view(&self) -> Self::V {
        match self { Inclusion::Holds => analyzer::InclusionView::Holds,
            Inclusion::Exhausted => analyzer::InclusionView::Exhausted,
            Inclusion::Counterexample(c) => analyzer::InclusionView::Counterexample(c@) }
    }
}

pub(crate) open spec fn slot_views(slots: Seq<Slot>) -> Seq<implementation::SlotView> {
    slots.map(|i: int, slot: Slot| slot@)
}

pub(crate) open spec fn slot_symbol(c: Constants, slot: implementation::SlotView) -> Option<analyzer::SymbolicView> {
    match slot {
        implementation::SlotView::Fresh(n) => Some(analyzer::SymbolicView::Fresh(n)),
        implementation::SlotView::Code(v) => if v == 0 { None }
            else { Some(analyzer::SymbolicView::Constant(c.values@[v as int - 1].1)) },
    }
}

pub(crate) open spec fn project_prefix(c: Constants, slots: Seq<implementation::SlotView>, n: nat)
    -> analyzer::SymbolicRecordView
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        let prev = project_prefix(c, slots, (n-1) as nat);
        match slot_symbol(c, slots[n-1]) { None => prev,
            Some(s) => prev.push((c.registry.rows()[n-1].0, s)) }
    }
}

pub(crate) open spec fn components_of_slots(c: Constants, slots: Seq<implementation::SlotView>)
    -> analyzer::SymbolicRecordView { project_prefix(c, slots, c.registry.fields().len()) }

pub(crate) open spec fn cex_of_slots(constants: Constants,
    candidate: Seq<implementation::SlotView>, history: Seq<Seq<implementation::SlotView>>)
    -> analyzer::CexView
{
    analyzer::CexView { candidate: components_of_slots(constants, candidate),
        history: history.map(|i: int, slots: Seq<implementation::SlotView>|
            components_of_slots(constants, slots)) }
}

pub(crate) open spec fn used_at(candidate: Seq<implementation::SlotView>,
    history: Seq<Seq<implementation::SlotView>>, field: int) -> ISet<nat>
{
    ISet::new(|n: nat| candidate[field] == implementation::SlotView::Fresh(n)
        || exists|i: int| 0 <= i < history.len()
            && #[trigger] history[i][field] == implementation::SlotView::Fresh(n))
}

pub(crate) open spec fn known_codes(constants: Constants) -> Set<nat> {
    Seq::new(constants.values@.len() + 1, |i: int| i as nat).to_set()
}

pub(crate) open spec fn register_codes_ok(constants: Constants, field: Component,
    register: implementation::RegisterView) -> bool
{
    match register {
        implementation::RegisterView::Equals(v) => code_field(constants, field, v),
        implementation::RegisterView::Differs(values) => forall|v: nat|
            #[trigger] values.contains(v) ==> v == 0 || code_field(constants, field, v),
    }
}

pub(crate) open spec fn reconstruction_input(constants: Constants,
    universes: Universes, constraint: Constraint, letters: Seq<Letter>,
    alphabets: Seq<Set<model::Primitive>>) -> bool
{
    &&& constants_wf(constants) && universes_wf(constants, universes)
    &&& constraint_wf(constraint)
    &&& constraint.0@.len() == universes@.len()
    &&& inclusion::satisfiable(ndomains(universes), implementation::constraint_of(constraint@))
    &&& alphabets.len() == letters.len()
    &&& forall|c: Component| c.0 < constraint.0@.len() ==> register_codes_ok(constants, c,
        implementation::register_of(constraint@, c))
    &&& forall|i: int| #![trigger letters[i]] 0 <= i < letters.len()
        ==> letter_coherent(constraint@, letters[i]@, alphabets[i])
            && letter_codes_ok(constants, ndomains(universes), letters[i]@, alphabets[i])
}

pub(crate) open spec fn slot_register(slot: implementation::SlotView,
    register: implementation::RegisterView, known: Set<nat>) -> bool
{
    match (slot, register) {
        (implementation::SlotView::Code(v), implementation::RegisterView::Equals(w)) => v == w,
        (implementation::SlotView::Code(v), implementation::RegisterView::Differs(values)) => !values.contains(v),
        (implementation::SlotView::Fresh(_), implementation::RegisterView::Equals(_)) => false,
        (implementation::SlotView::Fresh(_), implementation::RegisterView::Differs(values)) => values.subset_of(known),
    }
}

pub(crate) open spec fn slot_domain(slot: implementation::SlotView,
    domain: Option<Set<nat>>) -> bool
{
    match slot {
        implementation::SlotView::Code(v) => match domain { None => true, Some(values) => values.contains(v) },
        implementation::SlotView::Fresh(_) => domain is None,
    }
}

pub(crate) open spec fn candidate_field_ok(constants: Constants,
    universes: Universes, constraint: Constraint, field: int, slot: implementation::SlotView) -> bool
{
    &&& 0 <= field < (history_syntax::MAX_ARITY as nat) && universes@.len() == (history_syntax::MAX_ARITY as nat) && constraint.0@.len() == (history_syntax::MAX_ARITY as nat)
    &&& slot_register(slot, constraint.0[field]@, known_codes(constants))
    &&& slot_domain(slot, domain_view(universes[field]))
    &&& match slot {
        implementation::SlotView::Code(v) => code_field(constants, component_at(field as usize), v),
        implementation::SlotView::Fresh(n) => n < (history_syntax::MAX_ARITY as nat),
    }
}

pub(crate) open spec fn history_field_matches(candidate: Seq<implementation::SlotView>,
    letter: implementation::LetterView, field: int, slot: implementation::SlotView) -> bool
{
    0 <= field < candidate.len() && letter.classes.len() == candidate.len()
        && match implementation::letter_class(letter, component_at(field as usize)) {
        Some(implementation::ClassView::Constant(v)) => slot == implementation::SlotView::Code(v),
        Some(implementation::ClassView::Register) => slot == candidate[field],
        None => slot matches implementation::SlotView::Fresh(n)
            && (candidate[field] matches implementation::SlotView::Fresh(m) ==> n != m),
    }
}

pub(crate) open spec fn constructed(constants: Constants, universes: Universes,
    constraint: Constraint, letters: Seq<Letter>, candidate: Seq<implementation::SlotView>,
    history: Seq<Seq<implementation::SlotView>>) -> bool
{
    &&& slot_wf(constants, candidate)
    &&& forall|k: int| 0 <= k < candidate.len() ==> candidate_field_ok(constants, universes, constraint, k, candidate[k])
    &&& history.len() == letters.len()
    &&& forall|i: int| 0 <= i < history.len() ==> slot_wf(constants, history[i])
        && forall|k: int| 0 <= k < candidate.len() ==> history_field_matches(candidate, letters[i]@, k, history[i][k])
            && slot_domain(history[i][k], domain_view(universes[k]))
}

pub(crate) open spec fn reconstructed(constants: Constants, universes: Universes,
    constraint: Constraint, letters: Seq<Letter>, alphabets: Seq<Set<model::Primitive>>,
    result: Counterexample) -> bool
{
    exists|candidate: Seq<implementation::SlotView>, history: Seq<Seq<implementation::SlotView>>|
        constructed(constants, universes, constraint, letters, candidate, history)
        && result@ == cex_of_slots(constants, candidate, history)
        && implementation::reconstruction_ok(ndomains(universes),
            implementation::constraint_of(constraint@),
            super::search_exec::chain_assignments(letters, alphabets), candidate, history,
            known_codes(constants))
}

pub(crate) proof fn lemma_known_codes(constants: Constants)
    ensures forall|v: nat| #[trigger] known_codes(constants).contains(v)
        == (v <= constants.values@.len()),
{
    let seq = Seq::new(constants.values@.len() + 1, |i: int| i as nat);
    assert forall|v: nat| #[trigger] known_codes(constants).contains(v)
        == (v <= constants.values@.len()) by {
        if seq.contains(v) {
            let i = choose|i: int| 0 <= i < seq.len() && seq[i] == v;
        } else if v <= constants.values@.len() {
            assert(seq[v as int] == v);
        }
    }
}

pub(crate) proof fn lemma_slot_register(slot: implementation::SlotView,
    register: implementation::RegisterView, known: Set<nat>, fresh: spec_fn(nat) -> nat)
    requires slot_register(slot, register, known), implementation::fresh_codes_ok(fresh, known),
    ensures register_sat(register, implementation::slot_value(slot, fresh)),
{
    match (slot, register) {
        (implementation::SlotView::Fresh(n), implementation::RegisterView::Differs(values)) => {
            if values.contains(fresh(n)) { assert(known.contains(fresh(n))); }
        },
        _ => {},
    }
}

pub(crate) proof fn lemma_slots_field(slots: Seq<implementation::SlotView>,
    field: Component, fresh: spec_fn(nat) -> nat)
    requires field.0 < slots.len(),
    ensures language::field_value(implementation::slots_event(slots, fresh), field)
        == implementation::slot_value(slots[component_index(field) as int], fresh),
{}

pub(crate) proof fn lemma_candidate_slots(constants: Constants, universes: Universes,
    constraint: Constraint, candidate: Seq<implementation::SlotView>, fresh: spec_fn(nat) -> nat)
    requires candidate.len() == (history_syntax::MAX_ARITY as nat), 1 <= (history_syntax::MAX_ARITY as nat) <= history_syntax::MAX_ARITY,
        universes@.len() == candidate.len(), constraint.0@.len() == candidate.len(),
        forall|k: int| 0 <= k < candidate.len() ==> candidate_field_ok(constants, universes, constraint, k, candidate[k]),
        implementation::fresh_codes_ok(fresh, known_codes(constants)),
    ensures inclusion::sat_by(implementation::slots_event(candidate, fresh), implementation::constraint_of(constraint@)),
        encoding::n_event_in(ndomains(universes), implementation::slots_event(candidate, fresh)),
{
    let theta = implementation::slots_event(candidate, fresh);
    assert forall|k: int| 0 <= k < candidate.len() implies register_sat(constraint@[k], theta[k]) by {
        lemma_slot_register(candidate[k], constraint.0[k]@, known_codes(constants), fresh);
    }
    lemma_constraint_sat(constraint@, theta);
    assert forall|k: int| #![trigger ndomains(universes)[k]] 0 <= k < universes@.len() implies
        (ndomains(universes)[k] matches Some(values) ==> values.contains(theta[k])) by {
        match candidate[k] {
            implementation::SlotView::Code(_) => {},
            implementation::SlotView::Fresh(_) => {},
        }
    }
}

pub(crate) proof fn lemma_excludes(register: implementation::RegisterView, value: nat, code: nat)
    requires register_sat(register, value),
        register_entails(register, implementation::RegisterView::Differs(Set::empty().insert(code))),
    ensures value != code,
{
    match register { implementation::RegisterView::Equals(_) => {},
        implementation::RegisterView::Differs(_) => {} }
}

pub(crate) proof fn lemma_letter_slots(constants: Constants, universes: Universes,
    constraint: Constraint, letter: implementation::LetterView, atoms: Set<model::Primitive>,
    candidate: Seq<implementation::SlotView>, row: Seq<implementation::SlotView>,
    fresh: spec_fn(nat) -> nat)
    requires candidate.len() == (history_syntax::MAX_ARITY as nat), row.len() == candidate.len(),
        universes@.len() == candidate.len(), constraint.0@.len() == candidate.len(),
        forall|k: int| 0 <= k < candidate.len() ==> candidate_field_ok(constants, universes, constraint, k, candidate[k])
            && history_field_matches(candidate, letter, k, row[k]),
        letter_coherent(constraint@, letter, atoms),
        letter_codes_ok(constants, ndomains(universes), letter, atoms),
        implementation::fresh_codes_ok(fresh, known_codes(constants)),
    ensures search::realizes(implementation::slots_event(candidate, fresh),
        implementation::slots_event(row, fresh), implementation::letter_assignment(letter, atoms)),
        encoding::n_event_in(ndomains(universes), implementation::slots_event(row, fresh)),
{
    lemma_known_codes(constants);
    lemma_candidate_slots(constants, universes, constraint, candidate, fresh);
    let theta = implementation::slots_event(candidate, fresh);
    let event = implementation::slots_event(row, fresh);
    lemma_constraint_sat(constraint@, theta);
    assert forall|p: model::Primitive| #[trigger] atoms.contains(p)
        implies implementation::letter_holds(letter, p) == model::primitive_holds(theta, p, event) by {
        let c = encoding::atom_field(p);
        let k = component_index(c) as int;
        let r = implementation::register_of(constraint@, c);
        lemma_slots_field(candidate, c, fresh);
        lemma_slots_field(row, c, fresh);
        assert(register_sat(r, language::field_value(theta, c)));
        match p {
            model::Primitive::Eq(_, model::GTerm::Constant(v)) => {
                assert(known_codes(constants).contains(v));
                match implementation::letter_class(letter, c) {
                    Some(implementation::ClassView::Constant(w)) => {},
                    Some(implementation::ClassView::Register) => {
                        lemma_excludes(r, language::field_value(theta, c), v);
                    },
                    None => { let n = row[k]->Fresh_0; assert(!known_codes(constants).contains(fresh(n))); },
                }
            },
            model::Primitive::Eq(_, model::GTerm::Variable(c2)) => {
                assert(c2 == c);
                match implementation::letter_class(letter, c) {
                    Some(implementation::ClassView::Register) => {},
                    Some(implementation::ClassView::Constant(v)) => {
                        match implementation::letter_register(letter, c) {
                            implementation::ClassView::Constant(w) => {},
                            implementation::ClassView::Register => {
                                lemma_excludes(r, language::field_value(theta, c), v);
                            },
                        }
                    },
                    None => {
                        let n = row[k]->Fresh_0;
                        match candidate[k] {
                            implementation::SlotView::Code(v) => { assert(known_codes(constants).contains(v)); },
                            implementation::SlotView::Fresh(m) => { assert(m != n); assert(fresh(m) != fresh(n)); },
                        }
                    },
                }
            },
            model::Primitive::Eq(_, model::GTerm::Absent) => {},
            model::Primitive::Gt(_, model::GTerm::Variable(c2)) => {
                assert(c2 == c);
                if let implementation::ClassView::Constant(b) = implementation::letter_register(letter, c) {
                    assert(r == implementation::RegisterView::Equals(b));
                }
            },
            model::Primitive::Gt(_, _) => {},
        }
    }
    assert forall|k: int| #![trigger ndomains(universes)[k]] 0 <= k < universes@.len() implies
        (ndomains(universes)[k] matches Some(values) ==> values.contains(event[k])) by {
        let c = component_at(k as usize);
        lemma_slots_field(row, c, fresh);
        assert(encoding::n_domain(ndomains(universes), c) == ndomains(universes)[k]);
        match implementation::letter_class(letter, c) {
            None => {},
            Some(implementation::ClassView::Constant(v)) => {},
            Some(implementation::ClassView::Register) => { lemma_slots_field(candidate, c, fresh); },
        }
    }
}

pub(crate) proof fn lemma_reconstruction(constants: Constants, universes: Universes,
    constraint: Constraint, letters: Seq<Letter>, alphabets: Seq<Set<model::Primitive>>,
    candidate: Seq<implementation::SlotView>, history: Seq<Seq<implementation::SlotView>>)
    requires reconstruction_input(constants, universes, constraint, letters, alphabets),
        constructed(constants, universes, constraint, letters, candidate, history),
    ensures implementation::reconstruction_ok(ndomains(universes),
        implementation::constraint_of(constraint@), super::search_exec::chain_assignments(letters, alphabets),
        candidate, history, known_codes(constants)),
{
    assert forall|fresh: spec_fn(nat) -> nat| #[trigger] implementation::fresh_codes_ok(fresh, known_codes(constants))
        implies {
            let theta = implementation::slots_event(candidate, fresh);
            let u = history.map(|i: int, row: Seq<implementation::SlotView>| implementation::slots_event(row, fresh));
            encoding::n_theta_ok(ndomains(universes), theta) ==> inclusion::sat_by(theta,
                implementation::constraint_of(constraint@))
                && search::follows(ndomains(universes), super::search_exec::chain_assignments(letters, alphabets), theta, u)
        } by {
        lemma_candidate_slots(constants, universes, constraint, candidate, fresh);
        assert forall|i: int| 0 <= i < history.len() implies
            search::realizes(implementation::slots_event(candidate, fresh), implementation::slots_event(history[i], fresh),
                implementation::letter_assignment(letters[i]@, alphabets[i]))
                && encoding::n_event_in(ndomains(universes), implementation::slots_event(history[i], fresh)) by {
            lemma_letter_slots(constants, universes, constraint, letters[i]@, alphabets[i], candidate, history[i], fresh);
        }
    }
}

proof fn lemma_projection_prefix(c: Constants, slots: Seq<implementation::SlotView>, n: nat)
    requires constants_wf(c), slot_wf(c, slots), n <= c.registry.fields().len(),
    ensures ({ let row = project_prefix(c, slots, n); let fs = c.registry.fields();
        &&& row.len() <= n && field_names(row).no_duplicates()
        &&& forall|f: FieldView| #[trigger] field_names(row).contains(f) ==> exists|j: int| 0 <= j < n && fs[j].0 == f
        &&& forall|i: int| 0 <= i < n ==> analyzer::symbol_at(row, fs[i].0) == slot_symbol(c, slots[i]) }),
    decreases n,
{
    c.registry.lemma_fields();
    if n > 0 {
        let j = n-1;
        lemma_projection_prefix(c, slots, j as nat);
        let fs = c.registry.fields();
        let prev = project_prefix(c, slots, j as nat);
        let row = project_prefix(c, slots, n);
        let names = field_names(prev);
        let key = fs[j].0;
        if names.contains(key) {
            let i = choose|i: int| 0 <= i < j && fs[i].0 == key;
            assert(fs[i].0 != fs[j].0);
        }
        if slot_symbol(c, slots[j]) is Some {
            let next = field_names(row);
            assert(row == prev.push((c.registry.rows()[j].0, slot_symbol(c, slots[j]).unwrap())));
            assert(next =~= names.push(key));
            assert(next.no_duplicates());
            assert forall|f: FieldView| next.contains(f) implies exists|k: int| 0 <= k < n && fs[k].0 == f by {
                if f == key { assert(fs[j].0 == f); } else {
                    assert(names.contains(f));
                    let k = choose|k: int| 0 <= k < j && fs[k].0 == f;
                }
            }
            assert forall|i: int| 0 <= i < n implies analyzer::symbol_at(row, fs[i].0) == slot_symbol(c, slots[i]) by {
                let f = fs[i].0;
                if i < j { assert(analyzer::symbol_at(prev, f) == slot_symbol(c, slots[i])); }
                if next.contains(f) {
                    let k = next.index_of(f);
                    assert(analyzer::symbol_at(row, f) == Some(row[k].1));
                    assert(next[k] == f);
                    if i < j {
                        assert(f != key); assert(k < names.len()); assert(names[k] == f);
                        assert(names.contains(f));
                        assert(names.index_of(f) == k);
                        assert(row[k] == prev[k]);
                        assert(analyzer::symbol_at(prev, f) == Some(row[k].1));
                    } else { assert(k == names.len()); assert(row[k].1 == slot_symbol(c, slots[j]).unwrap()); }
                } else {
                    assert(next[names.len() as int] == key); assert(next.contains(key));
                    assert(i < j);
                    if names.contains(f) { let k = names.index_of(f); assert(next[k] == f); }
                    assert(analyzer::symbol_at(prev, f) is None);
                }
            }
        } else {
            assert(row == prev);
            assert forall|i: int| 0 <= i < n implies analyzer::symbol_at(row, fs[i].0) == slot_symbol(c, slots[i]) by {
                if i < j { assert(analyzer::symbol_at(prev, fs[i].0) == slot_symbol(c, slots[i])); }
            }
        }
    }
}

pub(crate) proof fn lemma_components_of_slots(c: Constants, slots: Seq<implementation::SlotView>)
    requires constants_wf(c), slot_wf(c, slots),
    ensures ({ let row = components_of_slots(c, slots); let fs = c.registry.fields();
        &&& row.len() <= fs.len() && field_names(row).no_duplicates()
        &&& forall|f: FieldView| #[trigger] field_names(row).contains(f) ==> exists|j: int| 0 <= j < fs.len() && fs[j].0 == f
        &&& forall|i: int| 0 <= i < fs.len() ==> analyzer::symbol_at(row, fs[i].0) == slot_symbol(c, slots[i]) }),
{ lemma_projection_prefix(c, slots, c.registry.fields().len()); }

pub(crate) proof fn lemma_used_at(c: Constants,
    candidate: Seq<implementation::SlotView>, history: Seq<Seq<implementation::SlotView>>)
    requires constants_wf(c), slot_wf(c, candidate),
        forall|i: int| 0 <= i < history.len() ==> slot_wf(c, history[i]),
    ensures forall|k: int| 0 <= k < c.registry.fields().len() ==> used_at(candidate, history, k)
        == analyzer::fresh_used(cex_of_slots(c, candidate, history), c.registry.fields()[k].0),
{
    let cex = cex_of_slots(c, candidate, history);
    lemma_components_of_slots(c, candidate);
    assert forall|k: int| 0 <= k < c.registry.fields().len() implies used_at(candidate, history, k)
        == analyzer::fresh_used(cex, c.registry.fields()[k].0) by {
        let f = c.registry.fields()[k].0;
        assert forall|i: int, n: nat| 0 <= i < history.len() implies analyzer::uses(cex.history[i], f, n)
            == (history[i][k] == implementation::SlotView::Fresh(n)) by { lemma_components_of_slots(c, history[i]); }
        assert forall|n: nat| used_at(candidate, history, k).contains(n) == analyzer::fresh_used(cex, f).contains(n) by {
            assert(analyzer::symbol_at(cex.candidate, f) == slot_symbol(c, candidate[k]));
            if exists|i: int| 0 <= i < history.len() && #[trigger] history[i][k] == implementation::SlotView::Fresh(n) {
                let i = choose|i: int| 0 <= i < history.len() && #[trigger] history[i][k] == implementation::SlotView::Fresh(n);
                assert(analyzer::uses(cex.history[i], f, n));
            } else if exists|i: int| 0 <= i < cex.history.len() && #[trigger] analyzer::uses(cex.history[i], f, n) {
                let i = choose|i: int| 0 <= i < cex.history.len() && #[trigger] analyzer::uses(cex.history[i], f, n);
                assert(history[i][k] == implementation::SlotView::Fresh(n));
            }
        }
        assert(used_at(candidate, history, k) =~= analyzer::fresh_used(cex, f));
    }
}

pub(crate) proof fn lemma_code_payload(constants: Constants, field: Component, code: nat)
    requires constants_wf(constants), code_field(constants, field, code), code > 0,
    ensures code <= u32::MAX,
        super::constant_book(constants)[junco_core::flat::verify::field_index(field)].contains(
            (constants.values@[code as int - 1].1, code as u64)),
        known_codes(constants).contains(code),
{
    lemma_known_codes(constants);
    super::frontend::lemma_field_book(constants, field, code);
}

pub(crate) proof fn lemma_register_known(constants: Constants, field: Component,
    register: implementation::RegisterView)
    requires register_codes_ok(constants, field, register),
    ensures match register {
        implementation::RegisterView::Equals(v) => known_codes(constants).contains(v),
        implementation::RegisterView::Differs(values) => values.subset_of(known_codes(constants)),
    },
{
    lemma_known_codes(constants);
    match register {
        implementation::RegisterView::Equals(v) => {},
        implementation::RegisterView::Differs(values) => {
            assert forall|v: nat| #[trigger] values.contains(v)
                implies known_codes(constants).contains(v) by {};
        },
    }
}

pub(crate) proof fn lemma_field_views(constraint: Constraint, universes: Universes, field: usize)
    requires field < constraint.0@.len(), field < universes@.len(), field < history_syntax::MAX_ARITY,
    ensures implementation::register_of(constraint@, component_at(field)) == constraint.0[field as int]@,
        encoding::n_domain(ndomains(universes), component_at(field)) == domain_view(universes[field as int]),
        component_index(component_at(field)) == field,
{}

pub(crate) proof fn lemma_input_field(constants: Constants, universes: Universes,
    constraint: Constraint, letters: Seq<Letter>, alphabets: Seq<Set<model::Primitive>>, field: usize)
    requires reconstruction_input(constants, universes, constraint, letters, alphabets), field < (history_syntax::MAX_ARITY as nat),
    ensures register_codes_ok(constants, component_at(field), constraint.0[field as int]@),
        super::register_possible(constraint.0[field as int], universes[field as int]),
        encoding::n_domain(ndomains(universes), component_at(field)) == domain_view(universes[field as int]),
{
    lemma_field_views(constraint, universes, field);
    super::lemma_constraint_possible(constraint, universes);
    assert(register_codes_ok(constants, component_at(field),
        implementation::register_of(constraint@, component_at(field))));
}

pub(crate) proof fn lemma_history_field(constants: Constants, universes: Universes,
    candidate: Seq<implementation::SlotView>, letter: implementation::LetterView,
    atoms: Set<model::Primitive>, field: usize, slot: implementation::SlotView)
    requires field < (history_syntax::MAX_ARITY as nat), slot_wf(constants, candidate), universes@.len() == (history_syntax::MAX_ARITY as nat),
        slot_domain(candidate[field as int], domain_view(universes[field as int])),
        letter_codes_ok(constants, ndomains(universes), letter, atoms),
        history_field_matches(candidate, letter, field as int, slot),
    ensures slot_domain(slot, domain_view(universes[field as int])),
        slot matches implementation::SlotView::Code(v) ==> code_field(constants, component_at(field), v),
{
    assert(encoding::n_domain(ndomains(universes), component_at(field))
        == domain_view(universes[field as int]));
    match implementation::letter_class(letter, component_at(field)) {
        None => {}, Some(implementation::ClassView::Constant(v)) => {},
        Some(implementation::ClassView::Register) => {},
    }
}
}
