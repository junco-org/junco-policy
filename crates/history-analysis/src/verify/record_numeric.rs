//! A finite coding for each record pair. The candidate is assigned first and fits in u64;
//! a history can distinguish arbitrarily many values. Only registered names are observable.

use super::{constant_book, frontend::*, reconstruction as slots};
use crate::analyzer::{Constants, PolicyAnalyzer};
use history_semantics::compile_verify as numeric;
use history_semantics::verify::refinement::{encoding, implementation as imp};
use history_syntax::spec::records::*;
use history_syntax::{Comparison, Component, MAX_ARITY, Rule, Ty, Value};
use junco_core::compile::FieldResolver;
use junco_core::flat::{FlatHead, FlatPair, FlatRegex, FlatRule, FlatTerm, FlatTest};
use junco_core::spec::{questions as ask, semantics as dsl};
use junco_core::verify::{
    encoding as enc, flatten as fl, history_specs as kernel, record_language as rec,
};
use kernel::{EventView, Subst};
use vstd::prelude::*;

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::map::group_map_lemmas, vstd::set::group_set_lemmas,
    vstd::std_specs::vec::group_vec_axioms};

pub(crate) struct NatCoding { pub theta: Subst, pub w: Seq<EventView> }

/// `n` codes the record `r`, which carries every declared field.
pub(crate) open spec fn row_covered(c: Constants, r: RecordView, n: EventView) -> bool {
    &&& n.len() == MAX_ARITY
    &&& forall|k: int| #![trigger n[k]] 0 <= k < c.registry.fields().len() ==>
        n[k] != 0 && r.contains_key(c.registry.fields()[k].0)
    &&& forall|j: int| 0 <= j < c.values@.len() ==> {
        let (coord,v) = #[trigger] c.values@[j];
        let k = c.registry.fields()[coord.0 as int].0;
        n[coord.0 as int] == j + 1 <==> r.contains_key(k) && r[k] == v@
    }
}

/// The tail can compare a history field with its candidate binding, never with another
/// history position. No equality on unnamed padding, or concrete witness for `r`, is needed.
pub(crate) open spec fn history_row(c: Constants, q: RecordView, theta: Subst) -> spec_fn(RecordView, EventView) -> bool {
    |r: RecordView, n: EventView| row_covered(c,r,n) && forall|i: int|
        0 <= i < c.registry.fields().len() && q.contains_key(c.registry.fields()[i].0) ==>
        (#[trigger] n[i] == theta[i] <==> r.contains_key(c.registry.fields()[i].0)
            && r[c.registry.fields()[i].0] == q[c.registry.fields()[i].0])
}

pub(crate) open spec fn pair_covered(c: Constants, coding: NatCoding, q: RecordView, h: Seq<RecordView>) -> bool {
    row_covered(c,q,coding.theta) && kernel::event_wf(coding.theta, MAX_ARITY as nat)
        && enc::pointwise(h,coding.w,history_row(c,q,coding.theta))
}

pub(crate) open spec fn row_total(c: Constants, r: RecordView) -> bool {
    forall|k: int| 0 <= k < c.registry.fields().len() ==> r.contains_key(#[trigger] c.registry.fields()[k].0)
}

pub(crate) open spec fn pair_total(c: Constants, q: RecordView, h: Seq<RecordView>) -> bool {
    row_total(c, q) && forall|i: int| 0 <= i < h.len() ==> row_total(c, #[trigger] h[i])
}

/// Inputs within the declaration carry every declared field.
pub(crate) proof fn lemma_in_domains_total(a: PolicyAnalyzer, q: RecordView, h: Seq<RecordView>)
    requires analyzer_state_wf(a), ask::in_domains(a@.domains, q, h),
    ensures pair_total(a.constants, q, h),
{
    let fields = a.constants.registry.fields();
    assert forall|r: RecordView| #[trigger] ask::event_in(a@.domains, r) implies row_total(a.constants, r) by {
        assert forall|k: int| 0 <= k < fields.len() implies r.contains_key(#[trigger] fields[k].0) by {
            junco_core::compile::lemma_registry_at(fields, MAX_ARITY as nat, k);
            assert(a@.domains.contains_key(fields[k].0));
        }
    }
    assert forall|i: int| 0 <= i < h.len() implies row_total(a.constants, #[trigger] h[i]) by {
        assert(ask::event_in(a@.domains, h[i]));
    }
}

pub(crate) proof fn lemma_value_is_code(c: Constants, coding: NatCoding, q: RecordView, h: Seq<RecordView>, field: Component, id: nat)
    requires constants_wf(c), pair_covered(c,coding,q,h), 0 < id, slots::code_field(c,field,id),
    ensures field.0 < c.registry.fields().len(), (coding.theta[field.0 as int] == id <==>
        q.contains_key(c.registry.fields()[field.0 as int].0) && q[c.registry.fields()[field.0 as int].0] == c.values@[id as int - 1].1@),
{ assert(c.values@[id as int - 1].0 == field); }

pub(crate) open spec fn matches_entry(c: Constants, k: int, v: ValueView, j: int) -> bool {
    0 <= j < c.values@.len() && c.values@[j].0.0 == k && c.values@[j].1@ == v
}

/// Known codes are the real book indices plus one. For each field start the remaining
/// classes with the candidate; subsequent fresh classes use their first history occurrence.
spec fn present_code(c: Constants, q: RecordView, h: Seq<RecordView>, k: int, v: ValueView) -> nat {
    if exists|j: int| matches_entry(c,k,v,j) {
        let j = choose|j: int| matches_entry(c,k,v,j);
        (j + 1) as nat
    } else {
        let name = c.registry.fields()[k].0;
        if q.contains_key(name) && q[name] == v { c.values@.len() + 1 }
        else {
            let vs = h.map_values(|r: RecordView| if r.contains_key(name) { Some(r[name]) } else { None });
            c.values@.len() + 2 + vs.index_of(Some(v)) as nat
        }
    }
}

proof fn lemma_present_code(c: Constants, q: RecordView, h: Seq<RecordView>, k: int, v: ValueView)
    requires constants_wf(c), 0 <= k < c.registry.fields().len(),
    ensures present_code(c,q,h,k,v) > 0,
        forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k ==>
            (present_code(c,q,h,k,v) == j + 1 <==> c.values@[j].1@ == v),
        ({ let f = c.registry.fields()[k].0; q.contains_key(f) && q[f] == v ==> present_code(c,q,h,k,v) <= c.values@.len() + 1 }),
        (!(exists|j: int| matches_entry(c,k,v,j)) ==> present_code(c,q,h,k,v) > c.values@.len()),
{
    if exists|j: int| matches_entry(c,k,v,j) {
        let i = choose|j: int| matches_entry(c,k,v,j);
        assert forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k implies
            (i == j <==> c.values@[j].1@ == v) by {
            if i < j { assert(c.values@[i].1@ != c.values@[j].1@); }
            if j < i { assert(c.values@[j].1@ != c.values@[i].1@); }
        }
    } else {
        assert forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k implies c.values@[j].1@ != v by {
            if c.values@[j].1@ == v { assert(matches_entry(c,k,v,j)); }
        }
    }
}

spec fn encode_row(c: Constants, q: RecordView, h: Seq<RecordView>, r: RecordView, pad: Subst) -> EventView {
    Seq::new(MAX_ARITY as nat, |k: int| if k >= c.registry.fields().len() { pad[k] }
        else { let f = c.registry.fields()[k].0; present_code(c,q,h,k,r[f]) })
}

proof fn lemma_encode_row(c: Constants, q: RecordView, h: Seq<RecordView>, r: RecordView, pad: Subst)
    requires constants_wf(c), row_total(c,r),
    ensures row_covered(c,r,encode_row(c,q,h,r,pad)),
{
    let n = encode_row(c,q,h,r,pad);
    assert forall|k: int| 0 <= k < c.registry.fields().len() implies
        #[trigger] n[k] != 0 && r.contains_key(c.registry.fields()[k].0) by {
        let f = c.registry.fields()[k].0;
        assert(r.contains_key(f));
        lemma_present_code(c,q,h,k,r[f]);
    }
    assert forall|j: int| 0 <= j < c.values@.len() implies ({
        let (coord,v) = #[trigger] c.values@[j]; let f = c.registry.fields()[coord.0 as int].0;
        n[coord.0 as int] == j + 1 <==> r.contains_key(f) && r[f] == v@
    }) by {
        let k = c.values@[j].0.0 as int; let f = c.registry.fields()[k].0;
        if r.contains_key(f) { lemma_present_code(c,q,h,k,r[f]); }
    }
}

pub(crate) proof fn lemma_pair_embedding(c: Constants, q: RecordView, h: Seq<RecordView>, pad: Subst) -> (coding: NatCoding)
    requires constants_wf(c), kernel::event_wf(pad, MAX_ARITY as nat), pair_total(c,q,h),
    ensures pair_covered(c,coding,q,h), forall|k: int| c.registry.fields().len() <= k < MAX_ARITY ==> #[trigger] coding.theta[k] == pad[k],
{
    let theta = encode_row(c,q,h,q,pad);
    let zeros = Seq::new(MAX_ARITY as nat, |_: int| 0nat);
    let w = h.map_values(|r: RecordView| encode_row(c,q,h,r,zeros));
    lemma_encode_row(c,q,h,q,pad);
    assert forall|k: int| 0 <= k < theta.len() implies #[trigger] theta[k] <= u64::MAX by {
        if k < c.registry.fields().len() {
            let f = c.registry.fields()[k].0;
            if q.contains_key(f) { lemma_present_code(c,q,h,k,q[f]); }
        }
    }
    assert forall|j: int| 0 <= j < h.len() implies history_row(c,q,theta)(#[trigger] h[j],w[j]) by {
        let r = h[j]; let n = w[j];
        assert(row_total(c,r));
        lemma_encode_row(c,q,h,r,zeros);
        assert forall|k: int| 0 <= k < c.registry.fields().len() && q.contains_key(c.registry.fields()[k].0) implies
            (#[trigger] n[k] == theta[k] <==> r.contains_key(c.registry.fields()[k].0) && r[c.registry.fields()[k].0] == q[c.registry.fields()[k].0]) by {
            let f = c.registry.fields()[k].0;
            if r.contains_key(f) && q[f] != r[f] {
                lemma_present_code(c,q,h,k,q[f]);
                lemma_present_code(c,q,h,k,r[f]);
                if exists|i:int| matches_entry(c,k,r[f],i) {
                    let i = choose|i:int| matches_entry(c,k,r[f],i);
                    assert(c.values@[i].0.0 == k);
                }
            }
        }
    }
    NatCoding { theta, w }
}

/// A `Gt` node of `p` compares component `k`.
pub(crate) open spec fn gt_at(p: FlatPair<u64>, k: int) -> bool {
    exists|i: int| 0 <= i < p.tests@.len() && (#[trigger] p.tests@[i] matches FlatTest::Gt { field, .. } && field.0 == k)
}

/// The value of `r` at component `k`, when present, is a stored constant.
pub(crate) open spec fn value_named(c: Constants, k: int, r: RecordView) -> bool {
    let f = c.registry.fields()[k].0;
    r.contains_key(f) ==> exists|j: int| matches_entry(c,k,r[f],j)
}

/// Codes compare like the values at every component `p` orders.
pub(crate) open spec fn order_ready(c: Constants, p: FlatPair<u64>, r: RecordView) -> bool {
    forall|k: int| #[trigger] gt_at(p,k) ==> ascending_at(c,k) && value_named(c,k,r)
}

pub(crate) open spec fn pair_order_ready(c: Constants, p: FlatPair<u64>, q: RecordView, h: Seq<RecordView>) -> bool {
    order_ready(c,p,q) && forall|i: int| 0 <= i < h.len() ==> order_ready(c,p,#[trigger] h[i])
}

spec fn ordered_row(c: Constants, p: FlatPair<u64>, q: RecordView, theta: Subst) -> spec_fn(RecordView, EventView) -> bool {
    |r: RecordView, n: EventView| history_row(c,q,theta)(r,n) && order_ready(c,p,r)
}

proof fn lemma_ascending_gt(c: Constants, k: int, j: int, i: int)
    requires ascending_at(c,k), 0 <= i < c.values@.len(), 0 <= j < c.values@.len(),
        c.values@[i].0.0 == k, c.values@[j].0.0 == k,
    ensures dsl::value_gt(c.values@[j].1@, c.values@[i].1@) == (j > i),
{}

pub(crate) open spec fn template_head(p: FlatPair<u64>) -> encoding::NHead {
    p.head@.map(|i:int,x: FlatHead<u64>| encoding::head_code(x))
}

proof fn lemma_operand_code(c: Constants, r: RecordView, n: EventView, field: Component, v: Value, id: u64)
    requires constants_wf(c), row_covered(c,r,n), enc::encoded(constant_book(c),rec::value_equality(),field,v,id),
    ensures field.0 < c.registry.fields().len(), ({ let k = c.registry.fields()[field.0 as int].0;
        n[field.0 as int] == id <==> r.contains_key(k) && r[k] == v@ }),
{
    lemma_encoded_code(c,field,v,id);
}

proof fn lemma_head_at(c: Constants, src: FlatPair<Value>, p: FlatPair<u64>, k: int, row: (FieldView,PatternView), q: RecordView, theta: Subst)
    requires constants_wf(c), enc::lowering(src,p,constant_book(c),rec::value_equality()),
        fl::slot_for(src.head@,c.registry.fields(),k,row), row_covered(c,q,theta), k < src.head@.len(),
    ensures (q.contains_key(row.0) && dsl::head_pattern_matches(row.1,q[row.0])) == match template_head(p)[k] {
        kernel::HeadField::Any | kernel::HeadField::Bind => true, kernel::HeadField::Constant(n) => theta[k] == n },
{
    assert(enc::head_encoded(src.head@[k],p.head@[k],enc::field_at(k),constant_book(c),rec::value_equality()));
    assert(theta[k] != 0 && q.contains_key(c.registry.fields()[k].0));
    if let (FlatHead::Constant(v),FlatHead::Constant(id)) = (src.head@[k],p.head@[k]) {
        lemma_operand_code(c,q,theta,enc::field_at(k),v,id);
    }
}

proof fn lemma_head(c: Constants, head: HeadView, src: FlatPair<Value>, p: FlatPair<u64>, q: RecordView, theta: Subst)
    requires constants_wf(c), enc::lowering(src,p,constant_book(c),rec::value_equality()),
        fl::head_represents(src.head@,head,c.registry.fields()), row_covered(c,q,theta), p.head@.len() == MAX_ARITY,
    ensures dsl::head_matches(head,q) == encoding::n_head_matches(template_head(p),theta),
{
    if dsl::head_matches(head,q) {
        assert forall|k:int| 0 <= k < src.head@.len() implies match #[trigger] template_head(p)[k] {
            kernel::HeadField::Any | kernel::HeadField::Bind => true, kernel::HeadField::Constant(n) => theta[k] == n } by {
            if !(src.head@[k] is Any) {
                let j = choose|j:int| 0 <= j < head.len() && fl::slot_for(src.head@,c.registry.fields(),k,head[j]);
                lemma_head_at(c,src,p,k,head[j],q,theta);
            } else { assert(enc::head_encoded(src.head@[k],p.head@[k],enc::field_at(k),constant_book(c),rec::value_equality())); }
        }
    }
    if encoding::n_head_matches(template_head(p),theta) {
        assert forall|j:int| 0 <= j < head.len() implies q.contains_key((#[trigger] head[j]).0) && dsl::head_pattern_matches(head[j].1,q[head[j].0]) by {
            let k = choose|k:int| fl::slot_for(src.head@,c.registry.fields(),k,head[j]);
            lemma_head_at(c,src,p,k,head[j],q,theta);
        }
    }
}

proof fn lemma_atom(c: Constants, head: HeadView, atom: AtomView, src: FlatPair<Value>, p: FlatPair<u64>, id: nat,
    field: Component, t: FlatTerm<Value>, positive: bool, q: RecordView, theta: Subst, r: RecordView, n: EventView)
    requires constants_wf(c), row_covered(c,q,theta), history_row(c,q,theta)(r,n), dsl::head_matches(head,q),
        enc::lowering(src,p,constant_book(c),rec::value_equality()), fl::atom_term_represents(field,t,atom,head,c.registry.fields()),
        id < src.tests@.len(), src.tests@[id as int] == (FlatTest::Atom { field, term: t, positive }),
    ensures numeric::source_test(p,id,theta,n) == (positive == dsl::atom_sem(Comparison::Eq,atom,head,q,r)),
        dsl::resolve_pattern(atom.pattern,head,atom.field,q) is Some,
        (n[field.0 as int] != 0) == r.contains_key(atom.field),
{
    reveal_with_fuel(numeric::source_test,1);
    assert(enc::test_encoded(src.tests@[id as int],p.tests@[id as int],constant_book(c),rec::value_equality()));
    match (t,p.tests@[id as int]) {
        (FlatTerm::Constant(v),FlatTest::Atom {term: FlatTerm::Constant(code),..}) => lemma_operand_code(c,r,n,field,v,code),
        (FlatTerm::Variable(_),_) => {
            junco_core::verify::dsl::lemma_head_pattern_lookup(head,atom.field);
            assert(q.contains_key(atom.field));
        },
        _ => {},
    }
}

proof fn lemma_order_atom(c: Constants, head: HeadView, atom: AtomView, src: FlatPair<Value>, p: FlatPair<u64>, id: nat,
    field: Component, t: FlatTerm<Value>, positive: bool, q: RecordView, theta: Subst, r: RecordView, n: EventView)
    requires constants_wf(c), row_covered(c,q,theta), history_row(c,q,theta)(r,n), dsl::head_matches(head,q),
        enc::lowering(src,p,constant_book(c),rec::value_equality()), fl::atom_term_represents(field,t,atom,head,c.registry.fields()),
        id < src.tests@.len(), src.tests@[id as int] == (FlatTest::Gt { field, term: t, positive }),
        ascending_at(c,field.0 as int), value_named(c,field.0 as int,q), value_named(c,field.0 as int,r),
    ensures numeric::source_test(p,id,theta,n) == (positive == dsl::atom_sem(Comparison::Gt,atom,head,q,r)),
{
    reveal_with_fuel(numeric::source_test,1);
    assert(enc::test_encoded(src.tests@[id as int],p.tests@[id as int],constant_book(c),rec::value_equality()));
    let k = field.0 as int;
    let f = atom.field;
    if let FlatTerm::Variable(_) = t {
        junco_core::verify::dsl::lemma_head_pattern_lookup(head,f);
        assert(q.contains_key(f));
    }
    if r.contains_key(f) {
        let j = choose|j: int| matches_entry(c,k,r[f],j);
        assert(n[k] == j + 1);
        match (t,p.tests@[id as int]) {
            (FlatTerm::Constant(x),FlatTest::Gt {term: FlatTerm::Constant(code),..}) => {
                lemma_encoded_code(c,field,x,code);
                lemma_ascending_gt(c,k,j,code as int - 1);
            },
            (FlatTerm::Variable(_),_) => {
                let i = choose|i: int| matches_entry(c,k,q[f],i);
                assert(theta[k] == i + 1);
                lemma_ascending_gt(c,k,j,i);
            },
            _ => {},
        }
    } else {
        assert(n[k] == 0);
    }
}

/// One test of the total template `p` (`total_of(p0,p)`, `p0` the lowering of `src`) on a pair of
/// records that carry every declared field.
proof fn lemma_test(c: Constants, head: HeadView, t: TestView, src: FlatPair<Value>, p0: FlatPair<u64>, p: FlatPair<u64>, id: nat,
    negated: bool, q: RecordView, theta: Subst, r: RecordView, n: EventView)
    requires constants_wf(c), row_covered(c,q,theta), history_row(c,q,theta)(r,n), dsl::head_matches(head,q),
        order_ready(c,p,q), order_ready(c,p,r),
        enc::lowering(src,p0,constant_book(c),rec::value_equality()), total_of(p0,p),
        fl::test_represents(src.tests@,id,t,head,c.registry.fields(),negated),
    ensures numeric::source_test(p,id,theta,n) == (dsl::test_sem(t,head,q,r) != negated),
    decreases t,
{
    reveal_with_fuel(fl::test_represents,1);
    reveal_with_fuel(numeric::source_test,1);
    assert(enc::test_encoded(src.tests@[id as int],p0.tests@[id as int],constant_book(c),rec::value_equality()));
    assert(p.tests@[id as int] == total_test(p0.tests@[id as int]));
    fl::lemma_test_operands(src.tests@[id as int]);
    match t {
        TestView::Atom {comparison,pattern} => match comparison {
            Comparison::Eq => if let FlatTest::Atom {field,term,positive} = src.tests@[id as int] {
                lemma_atom(c,head,pattern,src,p0,id,field,term,positive,q,theta,r,n);
                assert(p.tests@[id as int] == p0.tests@[id as int]);
            },
            Comparison::Gt => if let FlatTest::Gt {field,term,positive} = src.tests@[id as int] {
                assert(p.tests@[id as int] matches FlatTest::Gt { field: g, .. } && g == field);
                assert(gt_at(p,field.0 as int));
                lemma_order_atom(c,head,pattern,src,p0,id,field,term,positive,q,theta,r,n);
            },
            Comparison::Neq => {
                let ids = fl::test_operands(src.tests@[id as int]);
                let cmp = ids[0] as nat; let guard = ids[1] as nat;
                if let FlatTest::Atom {field,term,positive} = src.tests@[cmp as int] {
                    lemma_atom(c,head,pattern,src,p0,cmp,field,term,positive,q,theta,r,n);
                    assert(enc::test_encoded(src.tests@[cmp as int],p0.tests@[cmp as int],constant_book(c),rec::value_equality()));
                    assert(p.tests@[cmp as int] == total_test(p0.tests@[cmp as int]));
                    assert(p.tests@[cmp as int] == p0.tests@[cmp as int]);
                    assert(numeric::source_test(p,cmp,theta,n) == numeric::source_test(p0,cmp,theta,n));
                    assert(enc::test_encoded(src.tests@[guard as int],p0.tests@[guard as int],constant_book(c),rec::value_equality()));
                    assert(numeric::source_test(p0,guard,theta,n) == (positive != r.contains_key(pattern.field)));
                    assert(p.tests@[guard as int] == total_test(p0.tests@[guard as int]));
                    assert(r.contains_key(pattern.field));
                    assert(numeric::source_test(p,guard,theta,n) == !positive);
                    let pids = match p.tests@[id as int] { FlatTest::And(x) | FlatTest::Or(x) => x@, _ => arbitrary() };
                    assert(pids == ids);
                    assert(numeric::source_test(p,id,theta,n) == if negated {
                        numeric::source_test(p,cmp,theta,n) || numeric::source_test(p,guard,theta,n)
                    } else { numeric::source_test(p,cmp,theta,n) && numeric::source_test(p,guard,theta,n) }) by {
                        if negated {
                            if numeric::source_test(p,cmp,theta,n) { assert(numeric::source_test(p,pids[0] as nat,theta,n)); }
                            else if numeric::source_test(p,guard,theta,n) { assert(numeric::source_test(p,pids[1] as nat,theta,n)); }
                        } else if numeric::source_test(p,cmp,theta,n) && numeric::source_test(p,guard,theta,n) {
                            assert forall|i:int| 0 <= i < pids.len() implies (#[trigger] pids[i]) < id && numeric::source_test(p,pids[i] as nat,theta,n) by { assert(i == 0 || i == 1); }
                        }
                    }
                }
            },
        },
        TestView::And(xs) | TestView::Or(xs) => {
            let ids = fl::test_operands(src.tests@[id as int]);
            assert forall|i:int| #![trigger ids[i]] #![trigger xs[i]] 0 <= i < xs.len() implies
                numeric::source_test(p,ids[i] as nat,theta,n) == (dsl::test_sem(xs[i],head,q,r) != negated) by {
                lemma_test(c,head,xs[i],src,p0,p,ids[i] as nat,negated,q,theta,r,n);
            }
        },
        TestView::Not(x) => lemma_test(c,head,*x,src,p0,p,id,!negated,q,theta,r,n),
        _ => {},
    }
}

proof fn lemma_regex(c: Constants, head: HeadView, re: RegexView, src: FlatPair<Value>, p0: FlatPair<u64>, p: FlatPair<u64>, id: nat,
    q: RecordView, theta: Subst, h: Seq<RecordView>, w: Seq<EventView>)
    requires constants_wf(c), row_covered(c,q,theta), enc::pointwise(h,w,ordered_row(c,p,q,theta)), dsl::head_matches(head,q),
        order_ready(c,p,q),
        enc::lowering(src,p0,constant_book(c),rec::value_equality()), total_of(p0,p),
        fl::regex_represents(src.tests@,src.regexes@,id,re,head,c.registry.fields()),
    ensures numeric::source_regex(p,id,theta,w) == dsl::lang(re,head,q,h),
    decreases re,
{
    reveal_with_fuel(fl::regex_represents,1);
    reveal_with_fuel(numeric::source_regex,1);
    reveal_with_fuel(dsl::lang,1);
    assert(enc::regex_same(src.regexes@[id as int],p0.regexes@[id as int]));
    fl::lemma_regex_operands(src.regexes@[id as int]);
    let rel = ordered_row(c,p,q,theta);
    match re {
        RegexView::Test(t) => if let FlatRegex::Test(k) = src.regexes@[id as int] {
            if h.len() == 1 { lemma_test(c,head,t,src,p0,p,k as nat,false,q,theta,h[0],w[0]); }
        },
        RegexView::Union(xs) | RegexView::Intersect(xs) | RegexView::Concat(xs) => {
            let ids = fl::regex_operands(src.regexes@[id as int]);
            let left = |i:int,s:Seq<RecordView>| dsl::lang(xs[i],head,q,s);
            let right = |i:int,s:Seq<EventView>| numeric::source_regex(p,ids[i] as nat,theta,s);
            assert forall|i:int,x:Seq<RecordView>,y:Seq<EventView>| 0 <= i < xs.len() && #[trigger] enc::pointwise(x,y,rel) implies
                (#[trigger] left(i,x) == #[trigger] right(i,y)) by { lemma_regex(c,head,xs[i],src,p0,p,ids[i] as nat,q,theta,x,y); }
            if re is Concat {
                enc::lemma_partition_language(h,w,rel,Some(xs.len()),left,right);
                assert(dsl::lang(re,head,q,h) == enc::partitioned(h,Some(xs.len()),left));
                assert(numeric::source_regex(p,id,theta,w) == enc::partitioned(w,Some(xs.len()),right));
            } else {
                assert forall|i:int| #![trigger xs[i]] #![trigger ids[i]] 0 <= i < xs.len() implies
                    dsl::lang(xs[i],head,q,h) == numeric::source_regex(p,ids[i] as nat,theta,w) by { assert(left(i,h) == right(i,w)); }
            }
        },
        RegexView::Star(b) => if let FlatRegex::Star(k) = src.regexes@[id as int] {
            let left = |_:int,s:Seq<RecordView>| dsl::lang(*b,head,q,s);
            let right = |_:int,s:Seq<EventView>| numeric::source_regex(p,k as nat,theta,s);
            assert forall|i:int,x:Seq<RecordView>,y:Seq<EventView>| 0 <= i && #[trigger] enc::pointwise(x,y,rel) implies
                (#[trigger] left(i,x) == #[trigger] right(i,y)) by { lemma_regex(c,head,*b,src,p0,p,k as nat,q,theta,x,y); }
            enc::lemma_partition_language(h,w,rel,None,left,right);
        },
        RegexView::Not(b) => if let FlatRegex::Complement(k) = src.regexes@[id as int] { lemma_regex(c,head,*b,src,p0,p,k as nat,q,theta,h,w); },
        _ => {},
    }
}

pub(crate) proof fn lemma_source_language(rule: Rule, p0: FlatPair<u64>, p: FlatPair<u64>, c: Constants, coding: NatCoding, q: RecordView, h: Seq<RecordView>)
    requires constants_wf(c), pair_covered(c,coding,q,h), p.head@.len() == MAX_ARITY,
        rec::compiled(rule,p0,c.registry.fields(),constant_book(c)), total_of(p0,p), pair_order_ready(c,p,q,h),
    ensures dsl::head_matches(rule.head@,q) == encoding::n_head_matches(template_head(p),coding.theta),
        dsl::head_matches(rule.head@,q) ==> dsl::lang(rule.tail@,rule.head@,q,h) == numeric::source_regex(p,p.root as nat,coding.theta,coding.w),
{
    let flat = choose|flat: FlatRule<Value>| #[trigger] fl::flattened(rule,flat,c.registry.fields())
        && enc::lowering(flat.source,p0,constant_book(c),rec::value_equality());
    lemma_head(c,rule.head@,flat.source,p0,q,coding.theta);
    assert(template_head(p) == template_head(p0));
    assert(enc::pointwise(h,coding.w,ordered_row(c,p,q,coding.theta))) by {
        assert forall|i: int| 0 <= i < h.len() implies ordered_row(c,p,q,coding.theta)(h[i],coding.w[i]) by {
            assert(history_row(c,q,coding.theta)(h[i],coding.w[i]));
            assert(order_ready(c,p,h[i]));
        }
    }
    if dsl::head_matches(rule.head@,q) { lemma_regex(c,rule.head@,rule.tail@,flat.source,p0,p,p.root as nat,q,coding.theta,h,coding.w); }
}

pub(crate) proof fn lemma_source_failure(left: Rule, right: Rule, lp0: FlatPair<u64>, rp0: FlatPair<u64>, lp: FlatPair<u64>, rp: FlatPair<u64>, c: Constants,
    coding: NatCoding, q: RecordView, h: Seq<RecordView>)
    requires constants_wf(c), pair_covered(c,coding,q,h), left.head@ == right.head@,
        lp.head@.len() == MAX_ARITY, rp.head@.len() == MAX_ARITY,
        rec::compiled(left,lp0,c.registry.fields(),constant_book(c)), rec::compiled(right,rp0,c.registry.fields(),constant_book(c)),
        total_of(lp0,lp), total_of(rp0,rp),
        pair_order_ready(c,lp,q,h), pair_order_ready(c,rp,q,h),
    ensures (dsl::head_matches(left.head@,q) && dsl::lang(left.tail@,left.head@,q,h) && !dsl::lang(right.tail@,left.head@,q,h)) ==
        (encoding::n_head_matches(template_head(lp),coding.theta) && numeric::source_regex(lp,lp.root as nat,coding.theta,coding.w)
            && !numeric::source_regex(rp,rp.root as nat,coding.theta,coding.w)),
{
    lemma_source_language(left,lp0,lp,c,coding,q,h);
    lemma_source_language(right,rp0,rp,c,coding,q,h);
}

pub(crate) open spec fn numeric_fresh(c: Constants) -> spec_fn(nat) -> nat {
    |n: nat| c.values@.len() + n + 1
}

pub(crate) proof fn lemma_numeric_fresh(c: Constants)
    ensures imp::fresh_codes_ok(numeric_fresh(c),slots::known_codes(c)),
{ slots::lemma_known_codes(c); }

proof fn lemma_slot_row(a: PolicyAnalyzer, cex: ask::CexView, row: Seq<imp::SlotView>, f: ask::FreshChoice)
    requires analyzer_state_wf(a), slots::slot_wf(a.constants,row), ask::admissible(a@.domains,a@.known,cex,f),
        slots::components_of_slots(a.constants,row) == cex.candidate || cex.history.contains(slots::components_of_slots(a.constants,row)),
    ensures row_covered(a.constants,ask::event_of(slots::components_of_slots(a.constants,row),f),imp::slots_event(row,numeric_fresh(a.constants))),
{
    let c = a.constants; let fields = c.registry.fields(); let syms = slots::components_of_slots(c,row);
    let r = ask::event_of(syms,f); let n = imp::slots_event(row,numeric_fresh(c));
    slots::lemma_components_of_slots(c,row);
    assert forall|k: int| 0 <= k < fields.len() implies #[trigger] n[k] != 0 && r.contains_key(fields[k].0) by {
        junco_core::verify::capacity::lemma_event_of_at(syms,f,fields[k].0);
        assert(ask::symbol_at(syms,fields[k].0) == Some(slots::slot_symbol(c,row[k])));
        match row[k] { imp::SlotView::Code(id) => { assert(slots::code_field(c,enc::field_at(k),id)); }, imp::SlotView::Fresh(_) => {} }
    }
    assert forall|j: int| 0 <= j < c.values@.len() implies ({
        let (coord,v) = #[trigger] c.values@[j]; let name = fields[coord.0 as int].0;
        n[coord.0 as int] == j + 1 <==> r.contains_key(name) && r[name] == v@
    }) by {
        let k = c.values@[j].0.0 as int; let name = fields[k].0; let v = c.values@[j].1;
        junco_core::verify::capacity::lemma_event_of_at(syms,f,name);
        assert(ask::symbol_at(syms,name) == Some(slots::slot_symbol(c,row[k])));
        match row[k] {
            imp::SlotView::Code(id) => {
                assert(slots::code_field(c,enc::field_at(k),id));
                let i = id as int - 1;
                if i < j { assert(c.values@[i].1@ != v@); }
                if j < i { assert(c.values@[i].1@ != v@); }
            },
            imp::SlotView::Fresh(m) => {
                if syms != cex.candidate { assert(ask::uses(cex.history[cex.history.index_of(syms)],name,m)); }
                assert(ask::fresh_used(cex,name).contains(m));
                lemma_known_member(c,name,v@);
                assert(a@.known[name].contains(v@));
                assert(ask::field_choice_ok(a@.domains,a@.known,cex,name,f(name)));
                let t = choose|t:Ty| #[trigger] ask::choice_ok(f(name),ask::fresh_used(cex,name),a@.known[name],ask::domain_at(a@.domains,name),t);
                assert(!a@.known[name].contains(f(name)(m)@));
            },
        }
    }
}

pub(crate) proof fn lemma_slot_embedding(a: PolicyAnalyzer, cand: Seq<imp::SlotView>, hist: Seq<Seq<imp::SlotView>>, f: ask::FreshChoice) -> (coding: NatCoding)
    requires analyzer_state_wf(a), slots::slot_wf(a.constants,cand),
        forall|j:int| 0 <= j < hist.len() ==> slots::slot_wf(a.constants,hist[j]),
        forall|k:int| 0 <= k < cand.len() ==> (#[trigger] cand[k] matches imp::SlotView::Fresh(n) ==> n < MAX_ARITY),
        ask::admissible(a@.domains,a@.known,slots::cex_of_slots(a.constants,cand,hist),f),
    ensures ({ let c = a.constants; let ce = slots::cex_of_slots(c,cand,hist);
        &&& pair_covered(c,coding,ask::event_of(ce.candidate,f),ask::history_of(ce,f))
        &&& coding.theta == imp::slots_event(cand,numeric_fresh(c))
        &&& coding.w == hist.map(|i:int,s:Seq<imp::SlotView>| imp::slots_event(s,numeric_fresh(c)))
        &&& imp::fresh_codes_ok(numeric_fresh(c),slots::known_codes(c))
    }),
{
    let c = a.constants; let fields = c.registry.fields(); let ce = slots::cex_of_slots(c,cand,hist);
    let q = ask::event_of(ce.candidate,f); let h = ask::history_of(ce,f);
    let theta = imp::slots_event(cand,numeric_fresh(c));
    let w = hist.map(|i:int,s:Seq<imp::SlotView>| imp::slots_event(s,numeric_fresh(c)));
    lemma_numeric_fresh(c);
    lemma_slot_row(a,ce,cand,f);
    slots::lemma_components_of_slots(c,cand);
    assert forall|k:int| 0 <= k < theta.len() implies #[trigger] theta[k] <= u64::MAX by {
        match cand[k] { imp::SlotView::Code(_) | imp::SlotView::Fresh(_) => {} }
    }
    assert forall|j:int| 0 <= j < h.len() implies history_row(c,q,theta)(#[trigger] h[j],w[j]) by {
        let s = hist[j]; let r = h[j]; let n = w[j];
        assert(ce.history[j] == slots::components_of_slots(c,s));
        assert(ce.history.contains(ce.history[j]));
        lemma_slot_row(a,ce,s,f);
        slots::lemma_components_of_slots(c,s);
        assert forall|k:int| 0 <= k < fields.len() && q.contains_key(fields[k].0) implies
            (#[trigger] n[k] == theta[k] <==> r.contains_key(fields[k].0) && r[fields[k].0] == q[fields[k].0]) by {
            let name = fields[k].0;
            junco_core::verify::capacity::lemma_event_of_at(ce.candidate,f,name);
            junco_core::verify::capacity::lemma_event_of_at(ce.history[j],f,name);
            assert(ask::symbol_at(ce.candidate,name) == Some(slots::slot_symbol(c,cand[k])));
            assert(ask::symbol_at(ce.history[j],name) == Some(slots::slot_symbol(c,s[k])));
            match (cand[k],s[k]) {
                (imp::SlotView::Code(id),_) => if id > 0 { assert(c.values@[id as int - 1].0.0 == k); },
                (_,imp::SlotView::Code(id)) => if id > 0 { assert(c.values@[id as int - 1].0.0 == k); },
                (imp::SlotView::Fresh(x),imp::SlotView::Fresh(y)) => {
                    junco_core::compile::lemma_registry_at(fields,MAX_ARITY as nat,k);
                    assert(a@.known.contains_key(name));
                    assert(ask::fresh_used(ce,name).contains(x));
                    assert(ask::uses(ce.history[j],name,y));
                    assert(ask::fresh_used(ce,name).contains(y));
                    assert(ask::field_choice_ok(a@.domains,a@.known,ce,name,f(name)));
                    let t = choose|t:Ty| #[trigger] ask::choice_ok(f(name),ask::fresh_used(ce,name),a@.known[name],ask::domain_at(a@.domains,name),t);
                },
            }
        }
    }
    NatCoding { theta, w }
}

/// A declared domain admits exactly its booked present codes. This needs both directions:
/// zero is never in the declaration, and a fresh code cannot stand for a declared value.
/// Every value a declared universe admits is a stored constant of its component.
proof fn lemma_value_named(a: PolicyAnalyzer, k: int, r: RecordView)
    requires analyzer_state_wf(a), 0 <= k < MAX_ARITY, a.universes[k] is Some, ask::event_in(a@.domains,r),
    ensures value_named(a.constants,k,r),
{
    let c = a.constants; let fields = c.registry.fields();
    assert(k < fields.len());
    let name = fields[k].0;
    let vs = (*a.universes[k].unwrap())@;
    let pick = |id:u32| c.values@[id as int - 1].1@;
    assert(selected_values(c,a.universes[k]) == Some(vs.to_set().map(pick)));
    assert(ask::domain_at(a@.domains,name) is Some);
    vs.to_set().lemma_map_contains(pick,r[name]);
    let id = choose|id:u32| vs.to_set().contains(id) && pick(id) == r[name];
    let j = vs.index_of(id);
    assert(vs[j] == id);
    assert(matches_entry(c,k,r[name],id as int - 1));
}

/// Records within the declared domains are order-ready for every template `a` orders.
pub(crate) proof fn lemma_pair_order_ready(a: PolicyAnalyzer, p: FlatPair<u64>, q: RecordView, h: Seq<RecordView>)
    requires analyzer_state_wf(a), ask::in_domains(a@.domains,q,h), pair_ordered(a,p),
    ensures pair_order_ready(a.constants,p,q,h),
{
    assert forall|r: RecordView| ask::event_in(a@.domains,r) implies order_ready(a.constants,p,r) by {
        assert forall|k: int| #[trigger] gt_at(p,k) implies ascending_at(a.constants,k) && value_named(a.constants,k,r) by {
            let i = choose|i: int| 0 <= i < p.tests@.len() && (#[trigger] p.tests@[i] matches FlatTest::Gt { field, .. } && field.0 == k);
            lemma_value_named(a,k,r);
        }
    }
    assert forall|i: int| 0 <= i < h.len() implies order_ready(a.constants,p,#[trigger] h[i]) by {
        assert(ask::event_in(a@.domains,h[i]));
    }
}

pub(crate) proof fn lemma_domain_event(a: PolicyAnalyzer, r: RecordView, n: EventView)
    requires analyzer_state_wf(a), row_covered(a.constants,r,n),
    ensures ask::event_in(a@.domains,r) == encoding::n_event_in(super::ndomains(a.universes),n),
{
    let c = a.constants; let fields = c.registry.fields(); let d = a@.domains; let nd = super::ndomains(a.universes);
    assert forall|k:int| #![trigger nd[k]] 0 <= k < nd.len() && nd[k] is Some implies k < fields.len() &&
        ask::domain_at(d,fields[k].0) is Some && (nd[k].unwrap().contains(n[k]) ==
            (r.contains_key(fields[k].0) && ask::domain_at(d,fields[k].0).unwrap().contains(r[fields[k].0]))) by {
        let raw = *a.universes[k].unwrap(); let vs = raw@; let name = fields[k].0;
        super::lemma_codes(vs);
        let pick = |id:u32| c.values@[id as int - 1].1@;
        let selected = vs.to_set().map(pick);
        assert(selected_values(c,a.universes[k]) == Some(selected));
        if nd[k].unwrap().contains(n[k]) {
            let j = choose|j:int| 0 <= j < vs.len() && vs[j] as nat == n[k];
            assert(c.values@[vs[j] as int - 1].0.0 == k);
            assert(vs.to_set().contains(vs[j]));
            assert(selected.contains(pick(vs[j])));
        } else if r.contains_key(name) && selected.contains(r[name]) {
            vs.to_set().lemma_map_contains(pick,r[name]);
            let id = choose|id:u32| vs.to_set().contains(id) && pick(id) == r[name];
            let j = vs.index_of(id);
            assert(vs[j] == id);
            assert(c.values@[id as int - 1].0.0 == k);
            assert(super::codes(vs).contains(id as nat));
        }
    }
    if ask::event_in(d,r) {
        assert forall|i:int| 0 <= i < nd.len() implies (#[trigger] nd[i] matches Some(ids) ==> ids.contains(n[i])) by {
            if nd[i] is Some { assert(ask::domain_at(d,fields[i].0) is Some); }
        }
    }
    if encoding::n_event_in(nd,n) {
        assert forall|f:FieldView| #[trigger] d.contains_key(f) implies r.contains_key(f) && ask::in_domain(ask::domain_at(d,f),r[f]) by {
            assert(declared_wf(a));
            assert(junco_core::compile::registry_names(fields).contains(f));
            junco_core::compile::lemma_registry_named(fields,f);
            let i = choose|i:int| 0 <= i < fields.len() && (#[trigger] fields[i]).0 == f;
            assert(0 <= i < c.registry.fields().len());
            assert(n[i] != 0);
            assert(r.contains_key(c.registry.fields()[i].0));
            if ask::domain_at(d,f) is Some { assert(nd[i] is Some); }
        }
    }
}
} // verus!
