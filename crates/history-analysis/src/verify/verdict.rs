//! Numeric decision certificates, reconstruction provenance, and the tail-inclusion client.

use super::frontend::*;
use super::reconstruction::code_field;
use super::search_exec::{self as exec, root_vocabulary};
use super::*;
use super::{policy_bridge as bridge, reconstruction as slots, record_numeric as typed};
use crate::analyzer::{Constants, PolicyAnalyzer};
use crate::analyzer::{Counterexample, Inclusion, NumericDecision};
use crate::spec::analyzer::{tail_fails, tail_included_spec, tail_orders};
use history_semantics::{
    SymbolicLanguage, compile_verify as numeric, symbolic_language_verify as facade,
    symbolic_verify as symbolic,
};
use history_syntax::spec::records::{FieldView, RecordView};
use history_syntax::{Rule, Value};
use junco_core::compile::FieldResolver;
use junco_core::flat::{FlatHead, FlatPair, FlatTerm, FlatTest};
use junco_core::spec::questions::{
    FreshChoice, InclusionView, admissible, cex_has_instance, in_domains, inputs_int, instantiates,
    shortest, tails_included,
};
use junco_core::verify::{encoding as enc, record_language as rl};
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas};

pub(crate) open spec fn test_fields_bounded<C>(test: FlatTest<C>, arity: nat) -> bool {
    match test {
        FlatTest::Atom { field, term: FlatTerm::Variable(variable), .. }
        | FlatTest::Gt { field, term: FlatTerm::Variable(variable), .. } =>
            field.0 < arity && variable.0 < arity,
        FlatTest::Atom { field, .. } | FlatTest::Gt { field, .. } => field.0 < arity,
        _ => true,
    }
}

/// Numeric table heads may be all `Any`; only field bounds, not binder declarations, are needed.
pub(crate) open spec fn source_fields_bounded<C>(source: FlatPair<C>) -> bool {
    1 <= source.head@.len() <= history_syntax::MAX_ARITY
        && forall|i: int| 0 <= i < source.tests@.len() ==>
            test_fields_bounded(#[trigger] source.tests@[i], source.head@.len())
}

pub(crate) proof fn lemma_source_fields_bounded(source: FlatPair<u64>)
    requires source_fields_bounded(source),
    ensures search::atoms_bounded(numeric::source_primitives(source), source.head@.len()),
{
    assert forall|p: model::Primitive| numeric::source_primitives(source).contains(p) implies
        encoding::atom_field(p).0 < source.head@.len()
        && (encoding::atom_term(p) matches model::GTerm::Variable(v) ==> v.0 < source.head@.len()) by {
        numeric::lemma_source_primitive_prefix(source, source.tests@.len(), p);
        let i = choose|i: int| #![trigger source.tests@[i]] 0 <= i < source.tests@.len()
            && numeric::flat_primitive(source.tests@[i]) == Some(p);
        assert(test_fields_bounded(source.tests@[i], source.head@.len()));
    }
}

pub(crate) open spec fn source_codes_wf(c: Constants, source: FlatPair<u64>) -> bool {
    &&& source.head@.len() == (history_syntax::MAX_ARITY as nat)
    &&& source_fields_bounded(source)
    &&& forall|i: int| #![trigger source.tests@[i]] 0 <= i < source.tests@.len()
        ==> match source.tests@[i] {
            FlatTest::Atom { field, term: FlatTerm::Constant(v), .. }
            | FlatTest::Gt { field, term: FlatTerm::Constant(v), .. } => v > 0 && code_field(c, field, v as nat),
            FlatTest::Atom { field, term: FlatTerm::Variable(variable), .. }
            | FlatTest::Gt { field, term: FlatTerm::Variable(variable), .. } => field == variable,
            FlatTest::Atom { term: FlatTerm::Absent, .. } | FlatTest::Gt { term: FlatTerm::Absent, .. } => false,
            _ => true,
        }
}

pub(crate) open spec fn head_codes_wf(c: Constants, head: Seq<FlatHead<u64>>) -> bool {
    head.len() == (history_syntax::MAX_ARITY as nat) && forall|i: int| #![trigger head[i]] 0 <= i < head.len() ==> match head[i] {
        FlatHead::Constant(v) => v > 0 && code_field(c, enc::field_at(i), v as nat),
        _ => true,
    }
}

pub(crate) open spec fn constraint_codes_wf(c: Constants, g: implementation::ConstraintView) -> bool {
    &&& g.len() == (history_syntax::MAX_ARITY as nat)
    &&& forall|field: Component, v: nat| field.0 < g.len()
        && #[trigger] exec::register_names(implementation::register_of(g, field)).contains(v)
            ==> code_field(c, field, v)
}

/// The codes of a lowered rule, before absence tests become constants.
pub(crate) open spec fn lowered_test_codes(c: Constants, t: FlatTest<u64>) -> bool {
    match t {
        FlatTest::Atom { field, term: FlatTerm::Constant(v), .. }
        | FlatTest::Gt { field, term: FlatTerm::Constant(v), .. } => v > 0 && code_field(c, field, v as nat),
        FlatTest::Atom { field, term: FlatTerm::Variable(variable), .. }
        | FlatTest::Gt { field, term: FlatTerm::Variable(variable), .. } => field == variable,
        FlatTest::Gt { term: FlatTerm::Absent, .. } => false,
        _ => true,
    }
}

/// A lowered rule made total (`total_of`) carries the codes of its source and no absence test.
pub(crate) proof fn lemma_lowered_payload(c: Constants, source: FlatPair<Value>, lowered: FlatPair<u64>,
    target: FlatPair<u64>)
    requires constants_wf(c), enc::lowering(source, lowered, constant_book(c), rl::value_equality()),
        source.head@.len() == (history_syntax::MAX_ARITY as nat), junco_core::flat::verify::structural_wf(source),
        total_of(lowered, target),
    ensures source_codes_wf(c, target), head_codes_wf(c, target.head@), source_fields_bounded(target),
{
    lemma_lowered_codes(c, source, lowered);
    assert forall|i: int| #![trigger target.tests@[i]] 0 <= i < target.tests@.len()
        implies match target.tests@[i] {
            FlatTest::Atom { field, term: FlatTerm::Constant(v), .. }
            | FlatTest::Gt { field, term: FlatTerm::Constant(v), .. } => v > 0 && code_field(c, field, v as nat),
            FlatTest::Atom { field, term: FlatTerm::Variable(variable), .. }
            | FlatTest::Gt { field, term: FlatTerm::Variable(variable), .. } => field == variable,
            FlatTest::Atom { term: FlatTerm::Absent, .. } | FlatTest::Gt { term: FlatTerm::Absent, .. } => false,
            _ => true,
        } && test_fields_bounded(target.tests@[i], target.head@.len()) by {
        assert(target.tests@[i] == total_test(lowered.tests@[i]));
        assert(lowered_test_codes(c, lowered.tests@[i]));
        assert(test_fields_bounded(lowered.tests@[i], lowered.head@.len()));
    }
}

proof fn lemma_lowered_codes(c: Constants, source: FlatPair<Value>, target: FlatPair<u64>)
    requires constants_wf(c), enc::lowering(source, target, constant_book(c), rl::value_equality()),
        source.head@.len() == (history_syntax::MAX_ARITY as nat), junco_core::flat::verify::structural_wf(source),
    ensures forall|i: int| 0 <= i < target.tests@.len() ==> #[trigger] lowered_test_codes(c, target.tests@[i]),
        head_codes_wf(c, target.head@), source_fields_bounded(target),
{
    assert forall|i: int| 0 <= i < target.tests@.len()
        implies #[trigger] lowered_test_codes(c, target.tests@[i]) by {
        if let FlatTest::Atom { field, term: FlatTerm::Constant(v), .. }
            | FlatTest::Gt { field, term: FlatTerm::Constant(v), .. } = target.tests@[i] {
            let value = match source.tests@[i] {
                FlatTest::Atom { term: FlatTerm::Constant(value), .. }
                | FlatTest::Gt { term: FlatTerm::Constant(value), .. } => value,
                _ => arbitrary(),
            };
            lemma_encoded_code(c, field, value, v);
        } else {
            assert(junco_core::flat::verify::test_wf(source.head@, source.tests@[i], i as nat));
            match (source.tests@[i], target.tests@[i]) {
                (FlatTest::Atom { .. }, FlatTest::Atom { .. }) => {},
                (FlatTest::Gt { .. }, FlatTest::Gt { .. }) => {},
                _ => {},
            }
        }
    }
    assert forall|i: int| #![trigger target.head@[i]] 0 <= i < target.head@.len() implies match target.head@[i] {
        FlatHead::Constant(v) => v > 0 && code_field(c, enc::field_at(i), v as nat), _ => true,
    } by {
        if let FlatHead::Constant(v) = target.head@[i] {
            let value = match source.head@[i] { FlatHead::Constant(value) => value, _ => arbitrary() };
            lemma_encoded_code(c, enc::field_at(i), value, v);
        }
    }
    assert forall|i: int| 0 <= i < target.tests@.len() implies
        test_fields_bounded(target.tests@[i], target.head@.len()) by {
        assert(junco_core::flat::verify::test_wf(source.head@, source.tests@[i], i as nat));
        match (source.tests@[i], target.tests@[i]) {
            (FlatTest::Atom { .. }, FlatTest::Atom { .. }) => {},
            _ => {},
        }
    }
}

pub(crate) proof fn lemma_append_payload(c: Constants, before: FlatPair<u64>,
    source: FlatPair<u64>, after: FlatPair<u64>)
    requires source_codes_wf(c, before), source_codes_wf(c, source), table::frame(before, after),
        table::tests_copied(source, after, before.tests@.len(), source.tests@.len()),
        after.tests@.len() == before.tests@.len() + source.tests@.len(),
        source_fields_bounded(before), source_fields_bounded(source),
        after.head@.len() == before.head@.len(), after.head@.len() == source.head@.len(),
    ensures source_codes_wf(c, after), source_fields_bounded(after),
{
    assert forall|i: int| #![trigger after.tests@[i]] 0 <= i < after.tests@.len() implies
        test_fields_bounded(after.tests@[i], after.head@.len())
            && match after.tests@[i] {
                FlatTest::Atom { field, term: FlatTerm::Constant(v), .. }
                | FlatTest::Gt { field, term: FlatTerm::Constant(v), .. } => v > 0 && code_field(c, field, v as nat),
                FlatTest::Atom { field, term: FlatTerm::Variable(variable), .. }
                | FlatTest::Gt { field, term: FlatTerm::Variable(variable), .. } => field == variable,
                FlatTest::Atom { term: FlatTerm::Absent, .. } | FlatTest::Gt { term: FlatTerm::Absent, .. } => false,
                _ => true,
            } by {
        if i < before.tests@.len() { assert(after.tests@[i] == before.tests@[i]); }
        else {
            let j = i - before.tests@.len();
            assert(table::test_shift(source.tests@[j], after.tests@[i], before.tests@.len()));
            match (source.tests@[j], after.tests@[i]) {
                (FlatTest::Atom { .. }, FlatTest::Atom { .. }) => {},
                (FlatTest::Gt { .. }, FlatTest::Gt { .. }) => {}, _ => {},
            }
        }
    }
}

/// Appending an order-ready pair to order-ready tables keeps them order-ready.
pub(crate) proof fn lemma_append_ordered(a: PolicyAnalyzer, before: FlatPair<u64>,
    source: FlatPair<u64>, after: FlatPair<u64>)
    requires pair_ordered(a, before), pair_ordered(a, source), table::frame(before, after),
        table::tests_copied(source, after, before.tests@.len(), source.tests@.len()),
        after.tests@.len() == before.tests@.len() + source.tests@.len(),
    ensures pair_ordered(a, after),
{
    assert forall|i: int| 0 <= i < after.tests@.len() implies (#[trigger] after.tests@[i] matches FlatTest::Gt { field, .. } ==>
        field.0 < a.universes@.len() && a.universes[field.0 as int] is Some && ascending_at(a.constants, field.0 as int)) by {
        if i < before.tests@.len() {
            assert(after.tests@[i] == before.tests@[i]);
        } else {
            let k = i - before.tests@.len();
            assert(table::test_shift(source.tests@[k], after.tests@[i], before.tests@.len()));
        }
    }
}

/// Every `Gt` primitive of an order-ready pair reads a component with a declared universe.
pub(crate) proof fn lemma_pair_atoms_ordered(a: PolicyAnalyzer, p: FlatPair<u64>, ps: Set<model::Primitive>)
    requires pair_ordered(a, p), ps.subset_of(numeric::source_primitives(p)),
    ensures search::atoms_ordered(ndomains(a.universes), ps),
{
    assert forall|q: model::Primitive| #[trigger] ps.contains(q) && q is Gt
        implies encoding::n_domain(ndomains(a.universes), encoding::atom_field(q)) is Some by {
        numeric::lemma_source_primitive_prefix(p, p.tests@.len(), q);
        let i = choose|i: int| 0 <= i < p.tests@.len() && numeric::flat_primitive(p.tests@[i]) == Some(q);
        assert(p.tests@[i] is Gt);
    }
}

pub(crate) proof fn lemma_root_payload(a: PolicyAnalyzer, l: SymbolicLanguage,
    source: FlatPair<u64>, g: implementation::ConstraintView)
    requires source_codes_wf(a.constants, source), universes_wf(a.constants, a.universes),
        constants_wf(a.constants),
        constraint_codes_wf(a.constants, g),
        source_fields_bounded(source), source.head@.len() == a.universes@.len(),
        symbolic::regex_primitives(model::lift_regex(facade::graph(l), facade::root(l)))
            .subset_of(numeric::source_primitives(source)),
    ensures g.len() == a.universes@.len(),
        root_vocabulary(l, a.universes, g).len() == (history_syntax::MAX_ARITY as nat),
        search::atoms_bounded(symbolic::regex_primitives(model::lift_regex(facade::graph(l), facade::root(l))), a.universes@.len()),
        facade::primitives_search_safe(symbolic::regex_primitives(model::lift_regex(facade::graph(l), facade::root(l)))),
        forall|field: Component, v: nat|
            field.0 < a.universes@.len() && root_vocabulary(l, a.universes, g)[component_index(field) as int].contains(v)
                ==> code_field(a.constants, field, v),
{
    let ps = symbolic::regex_primitives(model::lift_regex(facade::graph(l), facade::root(l)));
    facade::lemma_primitive_codes_mono(ps, numeric::source_primitives(source));
    lemma_source_fields_bounded(source);
    assert forall|p: model::Primitive| ps.contains(p) implies encoding::atom_field(p).0 < a.universes@.len()
        && (encoding::atom_term(p) matches model::GTerm::Variable(v) ==> v.0 < a.universes@.len()) by {
        assert(numeric::source_primitives(source).contains(p));
    }
    assert forall|p: model::Primitive| ps.contains(p) implies match encoding::atom_term(p) {
        model::GTerm::Constant(v) => v <= u32::MAX,
        model::GTerm::Variable(v) => encoding::atom_field(p) == v,
        model::GTerm::Absent => false,
    } by {
        numeric::lemma_source_primitive_prefix(source, source.tests@.len(), p);
        let i = choose|i: int| #![trigger source.tests@[i]] 0 <= i < source.tests@.len()
            && numeric::flat_primitive(source.tests@[i]) == Some(p);
        match source.tests@[i] {
            FlatTest::Atom { field, term: FlatTerm::Constant(v), .. }
            | FlatTest::Gt { field, term: FlatTerm::Constant(v), .. } => {
                assert(code_field(a.constants, field, v as nat));
            },
            FlatTest::Atom { field, term: FlatTerm::Variable(v), .. }
            | FlatTest::Gt { field, term: FlatTerm::Variable(v), .. } => { assert(field == v); },
            _ => {},
        }
    }
    assert forall|field: Component, v: nat|
        field.0 < a.universes@.len() && root_vocabulary(l, a.universes, g)[component_index(field) as int].contains(v)
        implies code_field(a.constants, field, v) by {
        let k = component_index(field) as int;
        if facade::primitive_codes(ps, field).contains(v) {
            numeric::lemma_source_code_member(source, field, v);
            let i = choose|i: int| #![trigger source.tests@[i]] 0 <= i < source.tests@.len()
                && match source.tests@[i] {
                    FlatTest::Atom { field: f, term: FlatTerm::Constant(code), .. }
                    | FlatTest::Gt { field: f, term: FlatTerm::Constant(code), .. } => f == field && code as nat == v,
                    FlatTest::Atom { field: f, term: FlatTerm::Absent, .. }
                    | FlatTest::Gt { field: f, term: FlatTerm::Absent, .. } => f == field && v == 0,
                    _ => false,
                };
            match source.tests@[i] {
                FlatTest::Atom { field: f, term: FlatTerm::Constant(code), .. }
                | FlatTest::Gt { field: f, term: FlatTerm::Constant(code), .. } => {
                    assert(code_field(a.constants, f, code as nat));
                    assert(code_field(a.constants, field, v));
                },
                _ => {},
            }
        } else if exec::domain_values(a.universes[k]).contains(v) {
            if let Some(ids) = a.universes[k] {
                let id = choose|id: u32| (*ids)@.to_set().contains(id) && id as nat == v;
                let j = choose|j: int| 0 <= j < (*ids)@.len() && (*ids)@[j] == id;
                assert(a.constants.values@[id as int - 1].0 == field);
                assert(0 < id <= a.constants.values@.len());
                assert(code_field(a.constants, field, v));
            }
        } else {
            assert(exec::register_names(implementation::register_of(g, field)).contains(v));
            assert(code_field(a.constants, field, v));
        }
    }
}

}

verus! {
pub(crate) struct TailInput {
    pub left: Rule,
    pub right: Rule,
    pub left_lowered: FlatPair<u64>,
    pub right_lowered: FlatPair<u64>,
    pub left_numeric: FlatPair<u64>,
    pub right_numeric: FlatPair<u64>,
}

pub(crate) open spec fn tail_input_wf(c: Constants, i: TailInput) -> bool {
    &&& i.left.head@ == i.right.head@
    &&& i.left_numeric.head@.len() == history_syntax::MAX_ARITY
    &&& i.right_numeric.head@.len() == history_syntax::MAX_ARITY
    &&& rl::compiled(i.left, i.left_lowered, c.registry.fields(), constant_book(c))
    &&& rl::compiled(i.right, i.right_lowered, c.registry.fields(), constant_book(c))
    &&& total_of(i.left_lowered, i.left_numeric) && total_of(i.right_lowered, i.right_numeric)
}

pub(crate) open spec fn difference_source(i: TailInput, p: FlatPair<u64>) -> bool {
    forall|theta: Subst, w: Seq<EventView>| numeric::source_regex(p, p.root as nat, theta, w)
        == (numeric::source_regex(i.left_numeric, i.left_numeric.root as nat, theta, w)
            && !numeric::source_regex(i.right_numeric, i.right_numeric.root as nat, theta, w))
}

pub(crate) open spec fn difference_language(i: TailInput, q: language::Regex<model::Test>) -> bool {
    forall|theta: Subst, w: Seq<EventView>| language::event_wf(theta, theta.len()) ==> encoding::n_lang(theta, q, w)
        == (numeric::source_regex(i.left_numeric, i.left_numeric.root as nat, theta, w)
            && !numeric::source_regex(i.right_numeric, i.right_numeric.root as nat, theta, w))
}

pub(crate) open spec fn tail_ready(a: PolicyAnalyzer, i: TailInput, q: language::Regex<model::Test>) -> bool {
    analyzer_state_wf(a) && tail_input_wf(a.constants, i) && difference_language(i, q)
        && pair_ordered(a, i.left_numeric) && pair_ordered(a, i.right_numeric)
}


pub(crate) proof fn lemma_numeric_head_sat(h: encoding::NHead, theta: Subst)
    requires h.len() == theta.len(), h.len() <= history_syntax::MAX_ARITY,
    ensures inclusion::sat_by(theta, inclusion::head_constraint(h)) == encoding::n_head_matches(h, theta),
{
    inclusion::lemma_head_sat(h, theta);
}

pub(crate) proof fn lemma_empty_language(theta: Subst, w: Seq<EventView>)
    ensures !encoding::n_lang(theta, language::Regex::<model::Test>::Empty, w),
{ reveal_with_fuel(language::numeric_lang, 1); }

pub(crate) proof fn lemma_result_outcome(d: encoding::NDomains, start: search::Item, outcome: search::Outcome)
    requires exec::search_result(d, start, outcome),
    ensures search::outcome_ok(d, start.constraint, start.state, language::Regex::Empty, outcome),
{
    reveal(exec::search_result);
    assert(search::initial_ok(start.state, start.state, language::Regex::Empty)) by {
        assert forall|theta: Subst, w: Seq<EventView>| language::event_wf(theta, theta.len())
            implies encoding::n_lang(theta, start.state, w)
                == (encoding::n_lang(theta, start.state, w) && !encoding::n_lang(theta, language::Regex::Empty, w)) by {
            lemma_empty_language(theta, w);
        }
    }
}

/// A failing real pair embeds into a numeric inclusion counterexample of the same length.
proof fn lemma_embed_failure(a: PolicyAnalyzer, i: TailInput, q: language::Regex<model::Test>,
    c: RecordView, h: Seq<RecordView>)
    -> (coding: typed::NatCoding)
    requires tail_ready(a, i, q), in_domains(a@.domains, c, h),
        tail_fails(i.left.head@, i.left.tail@, i.right.tail@)(c, h),
    ensures inclusion::inclusion_cex(ndomains(a.universes), inclusion::head_constraint(typed::template_head(i.left_numeric)),
        q, language::Regex::Empty, coding.theta, coding.w), coding.w.len() == h.len(),
{
    let coding = bridge::lemma_pair_in_domains(a, c, h);
    typed::lemma_pair_order_ready(a, i.left_numeric, c, h);
    typed::lemma_pair_order_ready(a, i.right_numeric, c, h);
    typed::lemma_source_failure(i.left, i.right, i.left_lowered, i.right_lowered, i.left_numeric, i.right_numeric, a.constants, coding, c, h);
    lemma_numeric_head_sat(typed::template_head(i.left_numeric), coding.theta);
    lemma_empty_language(coding.theta, coding.w);
    coding
}

pub(crate) proof fn lemma_holds(a: PolicyAnalyzer, i: TailInput, q: language::Regex<model::Test>)
    requires tail_ready(a, i, q), inclusion::included_under(ndomains(a.universes),
        inclusion::head_constraint(typed::template_head(i.left_numeric)), q, language::Regex::Empty),
    ensures tails_included(Set::empty(), a@.domains, i.left.head@, i.left.tail@, i.right.tail@),
{
    assert forall|c: RecordView, h: Seq<RecordView>| in_domains(a@.domains, c, h)
        implies !tail_fails(i.left.head@, i.left.tail@, i.right.tail@)(c, h) by {
        if tail_fails(i.left.head@, i.left.tail@, i.right.tail@)(c, h) {
            let coding = lemma_embed_failure(a, i, q, c, h);
        }
    }
}

pub(crate) proof fn lemma_shortest(a: PolicyAnalyzer, i: TailInput, q: language::Regex<model::Test>, n: nat)
    requires tail_ready(a, i, q), inclusion::no_cex_shorter(ndomains(a.universes),
        inclusion::head_constraint(typed::template_head(i.left_numeric)), q, language::Regex::Empty, n),
    ensures shortest(a@.domains, n, tail_fails(i.left.head@, i.left.tail@, i.right.tail@)),
{
    assert forall|c: RecordView, h: Seq<RecordView>| in_domains(a@.domains, c, h) && h.len() < n
        implies !tail_fails(i.left.head@, i.left.tail@, i.right.tail@)(c, h) by {
        if tail_fails(i.left.head@, i.left.tail@, i.right.tail@)(c, h) {
            let coding = lemma_embed_failure(a, i, q, c, h);
        }
    }
}

pub(crate) proof fn lemma_no_candidates(a: PolicyAnalyzer, i: TailInput)
    requires analyzer_state_wf(a), tail_input_wf(a.constants, i),
        pair_ordered(a, i.left_numeric), pair_ordered(a, i.right_numeric),
        !inclusion::satisfiable(ndomains(a.universes), inclusion::head_constraint(typed::template_head(i.left_numeric))),
    ensures tails_included(Set::empty(), a@.domains, i.left.head@, i.left.tail@, i.right.tail@),
{
    assert forall|c: RecordView, h: Seq<RecordView>| in_domains(a@.domains, c, h)
        implies !tail_fails(i.left.head@, i.left.tail@, i.right.tail@)(c, h) by {
        if tail_fails(i.left.head@, i.left.tail@, i.right.tail@)(c, h) {
            let coding = bridge::lemma_pair_in_domains(a, c, h);
            typed::lemma_pair_order_ready(a, i.left_numeric, c, h);
            typed::lemma_pair_order_ready(a, i.right_numeric, c, h);
            typed::lemma_source_failure(i.left, i.right, i.left_lowered, i.right_lowered, i.left_numeric, i.right_numeric, a.constants, coding, c, h);
            let theta = coding.theta;
            lemma_numeric_head_sat(typed::template_head(i.left_numeric), theta);
            assert(inclusion::satisfiable(ndomains(a.universes), inclusion::head_constraint(typed::template_head(i.left_numeric))));
        }
    }
}

/// Every admissible realization refutes inclusion, and no failing history is shorter.
pub(crate) proof fn lemma_counterexample(a: PolicyAnalyzer, i: TailInput, q: language::Regex<model::Test>,
    g: Constraint, letters: Seq<Letter>, alphabets: Seq<Set<model::Primitive>>, result: Counterexample)
    requires tail_ready(a, i, q), orders_declared(a@, tail_orders(i.left.tail@, i.right.tail@)),
        slots::reconstructed(a.constants, a.universes, g, letters, alphabets, result),
        search::outcome_ok(ndomains(a.universes), inclusion::head_constraint(typed::template_head(i.left_numeric)), q,
            language::Regex::Empty, search::Outcome::Refuted(implementation::constraint_of(g@), exec::chain_assignments(letters, alphabets))),
    ensures tail_included_spec(a@, i.left.head@, i.left.tail@, i.right.tail@, InclusionView::Counterexample(result@)),
{
    let (candidate, history) = choose|candidate: Seq<implementation::SlotView>, history: Seq<Seq<implementation::SlotView>>|
        #[trigger] slots::constructed(a.constants, a.universes, g, letters, candidate, history)
            && result@ == slots::cex_of_slots(a.constants, candidate, history)
            && implementation::reconstruction_ok(ndomains(a.universes), implementation::constraint_of(g@),
                exec::chain_assignments(letters, alphabets), candidate, history, slots::known_codes(a.constants));
    let fails = tail_fails(i.left.head@, i.left.tail@, i.right.tail@);
    let fs = tail_orders(i.left.tail@, i.right.tail@);
    lemma_orders_declared(a@, fs);
    assert forall|f: FreshChoice, c: RecordView, h: Seq<RecordView>|
        admissible(a@.domains, a@.known, result@, f) && #[trigger] instantiates(result@, f, c, h)
        implies in_domains(a@.domains, c, h) && fails(c, h) by {
        let coding = bridge::lemma_instance_embedding(a, g, letters, alphabets, result, candidate, history, f, c, h);
        let theta = coding.theta;
        let w = coding.w;
        assert(inclusion::inclusion_cex(ndomains(a.universes), inclusion::head_constraint(typed::template_head(i.left_numeric)),
            q, language::Regex::Empty, theta, w));
        lemma_numeric_head_sat(typed::template_head(i.left_numeric), theta);
        typed::lemma_pair_order_ready(a, i.left_numeric, c, h);
        typed::lemma_pair_order_ready(a, i.right_numeric, c, h);
        typed::lemma_source_failure(i.left, i.right, i.left_lowered, i.right_lowered, i.left_numeric, i.right_numeric, a.constants, coding, c, h);
    }
    bridge::lemma_reconstructed_has_instance(a, g, letters, alphabets, result);
    if cex_has_instance(a@.domains, a@.known, result@) {
        let (f, c, h) = choose|f: FreshChoice, c: RecordView, h: Seq<RecordView>|
            admissible(a@.domains, a@.known, result@, f) && #[trigger] instantiates(result@, f, c, h);
        assert(in_domains(a@.domains, c, h) && fails(c, h));
        assert(inputs_int(fs, c, h));
        assert(!tails_included(fs, a@.domains, i.left.head@, i.left.tail@, i.right.tail@));
    }
    lemma_shortest(a, i, q, exec::chain_assignments(letters, alphabets).len());
    assert(result@.history.len() == exec::chain_assignments(letters, alphabets).len());
}
}

verus! {
/// The numeric languages compared by a search. They need not share a head or a mode.
pub(crate) struct NumericInput {
    pub left: language::Regex<model::Test>,
    pub right: language::Regex<model::Test>,
}


pub(crate) open spec fn numeric_difference(i: NumericInput, p: FlatPair<u64>) -> bool {
    forall|theta: Subst, w: Seq<EventView>| language::event_wf(theta, theta.len()) ==>
        numeric::source_regex(p, p.root as nat, theta, w)
            == (encoding::n_lang(theta, i.left, w) && !encoding::n_lang(theta, i.right, w))
}

pub(crate) open spec fn numeric_decision_ok(a: PolicyAnalyzer, i: NumericInput,
    g: implementation::ConstraintView, result: NumericDecision) -> bool {
    &&& search::outcome_ok(ndomains(a.universes), implementation::constraint_of(g),
        i.left, i.right, result.outcome@)
    &&& match result.inclusion {
        Inclusion::Holds => result.outcome@ == search::Outcome::Holds,
        Inclusion::Exhausted => result.outcome@ == search::Outcome::Exhausted,
        Inclusion::Counterexample(c) => exists|refutation: Constraint, letters: Seq<Letter>,
            alphabets: Seq<Set<model::Primitive>>|
            result.outcome@ == search::Outcome::Refuted(implementation::constraint_of(refutation@),
                exec::chain_assignments(letters, alphabets))
            && slots::reconstructed(a.constants, a.universes, refutation, letters, alphabets, c),
    }
}

pub(crate) proof fn lemma_numeric_refutation(a: PolicyAnalyzer, i: NumericInput,
    start: implementation::ConstraintView, g: Constraint, letters: Seq<Letter>,
    alphabets: Seq<Set<model::Primitive>>, decision: NumericDecision)
    requires search::outcome_ok(ndomains(a.universes), implementation::constraint_of(start),
            i.left, i.right, decision.outcome@),
        decision.outcome@ == search::Outcome::Refuted(implementation::constraint_of(g@), exec::chain_assignments(letters, alphabets)),
        decision.inclusion matches Inclusion::Counterexample(c)
            && slots::reconstructed(a.constants, a.universes, g, letters, alphabets, c),
    ensures numeric_decision_ok(a, i, start, decision),
{
    if let Inclusion::Counterexample(c) = decision.inclusion {
        assert(exists|g1: Constraint, ls: Seq<Letter>, atoms: Seq<Set<model::Primitive>>|
            decision.outcome@ == search::Outcome::Refuted(implementation::constraint_of(g1@), exec::chain_assignments(ls, atoms))
            && slots::reconstructed(a.constants, a.universes, g1, ls, atoms, c)) by {
            assert(slots::reconstructed(a.constants, a.universes, g, letters, alphabets, c));
        }
    }
}

pub(crate) proof fn lemma_outcome_difference(d: encoding::NDomains, start: search::Item,
    i: NumericInput, outcome: search::Outcome)
    requires search::initial_ok(start.state, i.left, i.right),
        exec::search_result(d, start, outcome),
    ensures search::outcome_ok(d, start.constraint, i.left, i.right, outcome),
{
    reveal(exec::search_result);
}

/// Compose the numeric decision with the named-record question.
pub(crate) proof fn lemma_tail_decision_full(a: PolicyAnalyzer, i: TailInput,
    n: NumericInput, g: implementation::ConstraintView, decision: NumericDecision)
    requires tail_ready(a, i, n.left), n.right == language::Regex::Empty,
        orders_declared(a@, tail_orders(i.left.tail@, i.right.tail@)),
        implementation::constraint_of(g) == inclusion::head_constraint(typed::template_head(i.left_numeric)),
        numeric_decision_ok(a, n, g, decision),
    ensures tail_included_spec(a@, i.left.head@, i.left.tail@, i.right.tail@, decision.inclusion@),
{
    match decision.inclusion {
        Inclusion::Holds => {
            lemma_holds(a, i, n.left);
            assert forall|c: RecordView, h: Seq<RecordView>| #[trigger] inputs_int(Set::<FieldView>::empty(), c, h) by {}
        },
        Inclusion::Exhausted => {},
        Inclusion::Counterexample(c) => {
            let (refutation, letters, alphabets) = choose|refutation: Constraint, letters: Seq<Letter>,
                alphabets: Seq<Set<model::Primitive>>|
                decision.outcome@ == search::Outcome::Refuted(implementation::constraint_of(refutation@),
                    exec::chain_assignments(letters, alphabets))
                && slots::reconstructed(a.constants, a.universes, refutation, letters, alphabets, c);
            lemma_counterexample(a, i, n.left, refutation, letters, alphabets, c);
        },
    }
}
}

verus! {
pub(crate) open spec fn decision_ready(a: PolicyAnalyzer, i: NumericInput, g: Constraint,
    difference: FlatPair<u64>) -> bool {
    &&& analyzer_state_wf(a)
    &&& source_codes_wf(a.constants, difference) && numeric_difference(i, difference)
    &&& constraint_wf(g) && constraint_codes_wf(a.constants, g@)
    &&& source_fields_bounded(difference)
    &&& difference.head@.len() == (history_syntax::MAX_ARITY as nat)
    &&& g@.len() == a.universes@.len() && difference.head@.len() == a.universes@.len()
    &&& table::dag(difference) && difference.root < difference.regexes@.len()
    &&& inclusion::satisfiable(ndomains(a.universes), implementation::constraint_of(g@))
    &&& pair_ordered(a, difference)
}


pub(crate) proof fn lemma_head_payload(c: Constants, head: Seq<FlatHead<u64>>,
    g: Constraint)
    requires head_codes_wf(c, head), g.0@.len() == head.len(),
        forall|i: int| 0 <= i < head.len() ==> g.0[i]@ == head_register(head[i]),
    ensures constraint_codes_wf(c, g@),
{
    assert forall|field: Component, v: nat| field.0 < g.0@.len()
        && exec::register_names(implementation::register_of(g@, field)).contains(v)
        implies code_field(c, field, v) by {
        let k = component_index(field) as int;
        match head[k] { FlatHead::Constant(_) => {}, FlatHead::Bind => {}, FlatHead::Any => {} }
    }
}

pub(crate) proof fn lemma_refutation_input(a: PolicyAnalyzer, start: search::Item,
    outcome: crate::search::SearchOutcome, vocabulary: Seq<Set<nat>>)
    requires analyzer_state_wf(a), exec::search_result(ndomains(a.universes), start, exec::outcome_view(outcome)),
        exec::refutation_ready(outcome, a.universes, vocabulary),
        forall|field: Component, v: nat| field.0 < vocabulary.len() && vocabulary[component_index(field) as int].contains(v)
            ==> code_field(a.constants, field, v),
    ensures match outcome {
        crate::search::SearchOutcome::Holds => true,
        crate::search::SearchOutcome::Refuted(r) => slots::reconstruction_input(a.constants, a.universes,
            r.constraint, r.letters@, r.alphabets@),
    },
{
    reveal(exec::refutation_ready);
    lemma_result_outcome(ndomains(a.universes), start, exec::outcome_view(outcome));
    if let crate::search::SearchOutcome::Refuted(r) = outcome {
        assert(vocabulary.len() == a.universes@.len());
        assert(vocabulary.len() == (history_syntax::MAX_ARITY as nat));
        assert(r.constraint@.len() == vocabulary.len());
        assert forall|field: Component| field.0 < r.constraint.0@.len() implies slots::register_codes_ok(a.constants, field,
            implementation::register_of(r.constraint@, field)) by {
            assert forall|v: nat| exec::register_names(implementation::register_of(r.constraint@, field)).contains(v)
                implies code_field(a.constants, field, v) by {}
            match implementation::register_of(r.constraint@, field) {
                implementation::RegisterView::Equals(_) => {}, implementation::RegisterView::Differs(_) => {},
            }
        }
        assert forall|j: int| 0 <= j < r.letters@.len() implies
            slots::letter_codes_ok(a.constants, ndomains(a.universes), r.letters@[j]@, r.alphabets@[j]) by {
            exec::lemma_letter_payload(a.constants, vocabulary, a.universes, r.letters@[j]@, r.alphabets@[j]);
        }
        assert(inclusion::satisfiable(ndomains(a.universes), implementation::constraint_of(r.constraint@)));
    }
}
}

verus! {
pub(crate) open spec fn excluded_id(id: crate::analyzer::RuleId, exclude: Option<crate::analyzer::RuleId>) -> bool {
    match exclude { Some(other) => id.0 == other.0, None => false }
}

pub(crate) open spec fn head_comparison(head: FlatHead<u64>) -> Option<u32> {
    match head { FlatHead::Any | FlatHead::Bind => None, FlatHead::Constant(c) => Some(c as u32) }
}

pub(crate) open spec fn head_atoms_ok(a: PolicyAnalyzer, ids: Seq<crate::analyzer::RuleId>,
    exclude: Option<crate::analyzer::RuleId>, atoms: Seq<crate::constraint::Atom>) -> bool {
    &&& atoms_wf(atoms, (history_syntax::MAX_ARITY as nat))
    &&& forall|j: int, k: int| 0 <= j < ids.len() && !excluded_id(ids[j], exclude) && 0 <= k < (history_syntax::MAX_ARITY as nat)
        ==> match #[trigger] head_comparison(a.rules@[ids[j].0 as int].numeric.head@[k]) {
            Some(v) => atoms.contains(crate::constraint::Atom { component: k as usize,
                operand: crate::constraint::Operand::Constant(v), greater: false })
                && atoms.contains(crate::constraint::Atom { component: k as usize,
                    operand: crate::constraint::Operand::Register, greater: false }), None => true,
        }
    &&& forall|j: int| 0 <= j < atoms.len() ==> !atoms[j].greater && match #[trigger] atoms[j].operand {
        crate::constraint::Operand::Constant(v) => code_field(a.constants, Component(atoms[j].component as u8), v as nat),
        _ => true,
    }
}

pub(crate) open spec fn firing_prefix(a: PolicyAnalyzer, ids: Seq<crate::analyzer::RuleId>,
    exclude: Option<crate::analyzer::RuleId>, n: int, g: Constraint, theta: Subst, word: Seq<EventView>) -> bool {
    exists|j: int| 0 <= j < n && !excluded_id(ids[j], exclude)
        && inclusion::entails(ndomains(a.universes), implementation::constraint_of(g@),
            inclusion::head_constraint(super::policy_queries::stored_numeric(a.rules@[ids[j].0 as int]).head))
        && #[trigger] encoding::n_lang(theta,
            inclusion::denial(super::policy_queries::stored_numeric(a.rules@[ids[j].0 as int])), word)
}

/// Meaning of the union roots already accumulated by the borrowed-policy loop.
pub(crate) open spec fn covering_prefix(a: PolicyAnalyzer, ids: Seq<crate::analyzer::RuleId>,
    exclude: Option<crate::analyzer::RuleId>, n: int, g: Constraint, p: FlatPair<u64>, roots: Seq<u32>) -> bool {
    forall|theta: Subst, word: Seq<EventView>| language::event_wf(theta, theta.len()) ==>
        ((exists|j: int| 0 <= j < roots.len() && #[trigger] numeric::source_regex(p, roots[j] as nat, theta, word))
        == #[trigger] firing_prefix(a, ids, exclude, n, g, theta, word))
}

pub(crate) proof fn lemma_covering_step(a: PolicyAnalyzer,
    ids: Seq<crate::analyzer::RuleId>, exclude: Option<crate::analyzer::RuleId>, index: int, g: Constraint,
    before: FlatPair<u64>, roots: Seq<u32>, after: FlatPair<u64>, next: Seq<u32>, added: Option<u32>)
    requires 0 <= index < ids.len(), covering_prefix(a, ids, exclude, index, g, before, roots),
        forall|j: int, theta: Subst, w: Seq<EventView>| 0 <= j < roots.len()
            ==> numeric::source_regex(before, roots[j] as nat, theta, w)
                == numeric::source_regex(after, roots[j] as nat, theta, w),
        match added {
            Some(root) => !excluded_id(ids[index], exclude)
                && inclusion::entails(ndomains(a.universes), implementation::constraint_of(g@),
                    inclusion::head_constraint(super::policy_queries::stored_numeric(a.rules@[ids[index].0 as int]).head))
                && next == roots.push(root)
                && forall|theta: Subst, w: Seq<EventView>| language::event_wf(theta, theta.len()) ==>
                    numeric::source_regex(after, root as nat, theta, w)
                        == encoding::n_lang(theta, inclusion::denial(super::policy_queries::stored_numeric(a.rules@[ids[index].0 as int])), w),
            None => next == roots && (excluded_id(ids[index], exclude)
                || !inclusion::entails(ndomains(a.universes), implementation::constraint_of(g@),
                    inclusion::head_constraint(super::policy_queries::stored_numeric(a.rules@[ids[index].0 as int]).head))),
        },
    ensures covering_prefix(a, ids, exclude, index + 1, g, after, next),
{
    assert forall|theta: Subst, w: Seq<EventView>| language::event_wf(theta, theta.len()) implies
        ((exists|j: int| 0 <= j < next.len() && #[trigger] numeric::source_regex(after, next[j] as nat, theta, w))
            == #[trigger] firing_prefix(a, ids, exclude, index + 1, g, theta, w)) by {
        let r = super::policy_queries::stored_numeric(a.rules@[ids[index].0 as int]);
        let fires = !excluded_id(ids[index], exclude)
            && inclusion::entails(ndomains(a.universes), implementation::constraint_of(g@), inclusion::head_constraint(r.head));
        assert(firing_prefix(a, ids, exclude, index + 1, g, theta, w)
            == (firing_prefix(a, ids, exclude, index, g, theta, w)
                || (fires && encoding::n_lang(theta, inclusion::denial(r), w)))) by {
            if firing_prefix(a, ids, exclude, index + 1, g, theta, w) {
                let j = choose|j: int| 0 <= j < index + 1 && !excluded_id(ids[j], exclude)
                    && inclusion::entails(ndomains(a.universes), implementation::constraint_of(g@),
                        inclusion::head_constraint(super::policy_queries::stored_numeric(a.rules@[ids[j].0 as int]).head))
                    && encoding::n_lang(theta, inclusion::denial(super::policy_queries::stored_numeric(a.rules@[ids[j].0 as int])), w);
                if j < index { assert(firing_prefix(a, ids, exclude, index, g, theta, w)); }
            }
        }
        if exists|j: int| 0 <= j < next.len() && #[trigger] numeric::source_regex(after, next[j] as nat, theta, w) {
            let j = choose|j: int| 0 <= j < next.len() && numeric::source_regex(after, next[j] as nat, theta, w);
            if j < roots.len() {
                assert(numeric::source_regex(before, roots[j] as nat, theta, w));
                assert(firing_prefix(a, ids, exclude, index, g, theta, w));
            } else {
                assert(added is Some && j == roots.len());
            }
        }
        if firing_prefix(a, ids, exclude, index, g, theta, w) {
            let j = choose|j: int| 0 <= j < roots.len() && numeric::source_regex(before, roots[j] as nat, theta, w);
            assert(numeric::source_regex(after, next[j] as nat, theta, w));
        }
        if fires && encoding::n_lang(theta, inclusion::denial(r), w) {
            assert(added is Some);
            assert(numeric::source_regex(after, next[roots.len() as int] as nat, theta, w));
        }
    }
}
}
