//! Transfer of candidate constraint satisfaction across equal constant profiles.

use super::frontend::*;
use super::{self as views, record_numeric as typed, verdict};
use crate::analyzer::PolicyAnalyzer;
use crate::constraint::Constraint;
use history_semantics::verify::refinement::{implementation, inclusion};
use history_syntax::spec::records::RecordView;
use junco_core::compile::{FieldResolver, lemma_registry_at};
use junco_core::spec::questions::same_profile;
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas,
    vstd::std_specs::vec::group_vec_axioms};

/// On registered fields, a literal can distinguish only absence and named constants.
/// The second embedding copies the first candidate's semantically irrelevant padding.
pub(crate) proof fn lemma_same_profile_case(a: PolicyAnalyzer, g: Constraint,
    first: RecordView, h: Seq<RecordView>, second: RecordView, h2: Seq<RecordView>,
    first_coding: typed::NatCoding, second_coding: typed::NatCoding)
    requires analyzer_state_wf(a), verdict::constraint_codes_wf(a.constants, g@),
        typed::pair_covered(a.constants, first_coding, first, h),
        typed::pair_covered(a.constants, second_coding, second, h2),
        forall|k: int| a.constants.registry.fields().len() <= k < g@.len() ==>
            first_coding.theta[k] == #[trigger] second_coding.theta[k],
        same_profile(a@.known, first, second),
        inclusion::sat_by(first_coding.theta, implementation::constraint_of(g@)),
    ensures inclusion::sat_by(second_coding.theta, implementation::constraint_of(g@)),
{
    views::lemma_constraint_view(g@);
    assert forall|l: inclusion::Literal| implementation::constraint_of(g@).contains(l)
        implies inclusion::literal_holds(second_coding.theta, l) by {
        let k = l.component.0 as int;
        let fields = a.constants.registry.fields();
        assert(inclusion::literal_holds(first_coding.theta, l));
        if k < fields.len() {
            let name = fields[k].0;
            lemma_registry_at(fields, history_syntax::MAX_ARITY as nat, k);
            assert(a@.known.contains_key(name));
            assert(first.contains_key(name) == second.contains_key(name));
            if l.value == 0 {
                assert((first_coding.theta[k] == 0) == !first.contains_key(name));
                assert((second_coding.theta[k] == 0) == !second.contains_key(name));
            } else {
                assert(views::search_exec::register_names(implementation::register_of(g@, l.component)).contains(l.value));
                typed::lemma_value_is_code(a.constants, first_coding, first, h, l.component, l.value);
                typed::lemma_value_is_code(a.constants, second_coding, second, h2, l.component, l.value);
                let v = a.constants.values@[l.value as int - 1].1@;
                lemma_known_member(a.constants, name, v);
                assert(a@.known[name].contains(v));
            }
        }
    }
}
} // verus!
