//! A query on a policy with `>` runs the equality engine on a shadow analyzer: every
//! `>`-compared field gets a finite domain whose constant ids ascend with the integers
//! they name, so comparing ids compares values.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::constraint::Universe;
#[cfg(verus_keep_ghost)]
use crate::spec::analyzer::AnalyzerView;
#[cfg(verus_keep_ghost)]
use history_semantics::verify::refinement::semantics::lemma_int_points_member;
#[cfg(verus_keep_ghost)]
use history_semantics::verify::refinement::semantics::{
    constants_known, lemma_covers_typed, lemma_denials_typed, lemma_ordered_instance,
    lemma_refines_typed, lemma_tails_typed,
};
#[cfg(verus_keep_ghost)]
use history_syntax::Ty;
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::{FieldView, ValueView, value_ty};
#[cfg(verus_keep_ghost)]
use junco_core::compile::{lemma_registry_at, lemma_registry_named, registry_names, registry_wf};
use junco_core::flat::FlatTest;
#[cfg(verus_keep_ghost)]
use junco_core::spec::questions::InclusionView;
#[cfg(verus_keep_ghost)]
use junco_core::spec::questions::{
    all_of_type, domain_at, domains_wf, gets_points, int_points, ordered_domains, ordered_known,
};
#[cfg(verus_keep_ghost)]
use junco_core::spec::questions::{
    cex_has_instance, covers, covers_typed, denies_view, in_domains, inputs_int, refines,
    refines_typed, tails_included, tails_included_typed,
};
#[cfg(verus_keep_ghost)]
use junco_core::spec::semantics::rule_orders;
#[cfg(verus_keep_ghost)]
use junco_core::spec::semantics::{head_matches, lang};
#[cfg(verus_keep_ghost)]
use junco_core::spec::semantics::{rule_constants, rule_violated_view};

verus! {
broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas,
    vstd::map::group_map_lemmas, vstd::std_specs::vec::group_vec_axioms};

/// The coordinate a flat test compares with `>`.
pub(crate) open spec fn gt_field<C>(t: FlatTest<C>) -> Option<int> {
    match t { FlatTest::Gt { field, .. } => Some(field.0 as int), _ => None }
}
/// Some flat test of `p` compares coordinate `k` with `>`.
pub(crate) open spec fn gt_at<C>(p: FlatPair<C>, k: int) -> bool {
    exists|t: int| 0 <= t < p.tests@.len() && #[trigger] gt_field(p.tests@[t]) == Some(k)
}
/// Some entry of `c` at coordinate `k` has value `v`.
pub(crate) open spec fn has_at(c: Constants, k: int, v: ValueView) -> bool {
    exists|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k && c.values@[j].1@ == v
}
/// Some entry of `c` at coordinate `k` holds `x`.
pub(crate) open spec fn from_at(c: Constants, k: int, x: Value) -> bool {
    exists|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k && c.values@[j].1 == x
}
pub(crate) open spec fn listed_upto(xs: Seq<Value>, n: int, v: ValueView) -> bool {
    exists|u: int| 0 <= u < n && (#[trigger] xs[u])@ == v
}
pub(crate) open spec fn listed(xs: Seq<Value>, v: ValueView) -> bool {
    exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i])@ == v
}
pub(crate) open spec fn hit(v: ValueView, x: i64, expand: bool) -> bool {
    match v { ValueView::Int(y) => if expand { y - 3 <= x <= y + 3 } else { x == y }, _ => false }
}
pub(crate) open spec fn int_of(v: ValueView) -> int {
    match v { ValueView::Int(i) => i as int, _ => 0 }
}
pub(crate) open spec fn sorted_ints(xs: Seq<Value>) -> bool {
    (forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i])@ is Int)
        && forall|i: int, j: int| 0 <= i <= j < xs.len() ==> int_of((#[trigger] xs[i])@) <= int_of((#[trigger] xs[j])@)
}
/// The values the shadow holds at coordinate `k`.
pub(crate) open spec fn target(a: PolicyAnalyzer, flags: Seq<bool>, k: int, v: ValueView) -> bool {
    if flags[k] && a.universes[k] is None {
        int_points(known_values(a.constants)[a.constants.registry.fields()[k].0]).contains(v)
    } else { has_at(a.constants, k, v) }
}
/// `flags` marks exactly the registered coordinates of the `>`-compared fields `fs`, which are integers.
pub(crate) open spec fn flags_of(a: PolicyAnalyzer, flags: Seq<bool>, fs: Set<FieldView>) -> bool {
    let fields = a.constants.registry.fields();
    &&& flags.len() == MAX_ARITY && fs.subset_of(registry_names(fields))
    &&& forall|k: int| 0 <= k < MAX_ARITY ==> (#[trigger] flags[k] <==> k < fields.len() && fs.contains(fields[k].0))
    &&& forall|k: int| 0 <= k < MAX_ARITY && #[trigger] flags[k] ==> fields[k].1 == Some(Ty::Int)
}
/// A shadow analyzer without rules for `ordered_view(a@, fs)`.
pub(crate) open spec fn shadow_wf(a: PolicyAnalyzer, s: PolicyAnalyzer, flags: Seq<bool>, fs: Set<FieldView>) -> bool {
    &&& analyzer_state_wf(s) && s.rules@.len() == 0 && s.flats@.len() == 0 && s.owner == a.owner
    &&& s.constants.registry.fields() == a.constants.registry.fields()
    &&& s@.domains == ordered_domains(a@.domains, a@.known, fs)
    &&& s@.known == ordered_known(a@.domains, a@.known, fs)
    &&& forall|k: int| 0 <= k < MAX_ARITY && #[trigger] flags[k] ==> s.universes[k] is Some && ascending_at(s.constants, k)
    &&& forall|k: int, v: ValueView| #[trigger] has_at(a.constants, k, v) ==> has_at(s.constants, k, v)
}

/// The shadow universe at `m` names the old universe's values, or every value of a pointed field.
pub(crate) open spec fn universe_ok(a: PolicyAnalyzer, c: Constants, flags: Seq<bool>, m: int, u: Universe) -> bool {
    &&& match u {
        None => true,
        Some(ids) => (*ids)@.no_duplicates() && forall|j: int| 0 <= j < (*ids)@.len()
            ==> 0 < (#[trigger] (*ids)@[j]) <= c.values@.len() && c.values@[(*ids)@[j] as int - 1].0 == enc::field_at(m),
    }
    &&& (u is Some) == (a.universes[m] is Some || flags[m])
    &&& a.universes[m] is Some ==> selected_values(c, u) == selected_values(a.constants, a.universes[m])
    &&& a.universes[m] is None && flags[m] ==> forall|v: ValueView| #[trigger] selected_values(c, u).unwrap().contains(v) == has_at(c, m, v)
}

proof fn lemma_remap_selected(old: Constants, new: Constants, k: int, before: Universe, after: Universe)
    requires 0 <= k < MAX_ARITY, before matches Some(ids) && after matches Some(out)
        && (*out)@.len() == (*ids)@.len() && (*out)@.no_duplicates()
        && (forall|j: int| 0 <= j < (*ids)@.len() ==> 0 < (#[trigger] (*ids)@[j]) <= old.values@.len())
        && forall|j: int| 0 <= j < (*out)@.len() ==> stored_code(new, Component(k as u8), old.values@[(*ids)@[j] as int - 1].1, #[trigger] (*out)@[j]),
    ensures selected_values(new, after) == selected_values(old, before),
        forall|j: int| 0 <= j < (*after.unwrap())@.len() ==> 0 < (#[trigger] (*after.unwrap())@[j]) <= new.values@.len()
            && new.values@[(*after.unwrap())@[j] as int - 1].0 == enc::field_at(k),
{
    let ids = (*before.unwrap())@; let out = (*after.unwrap())@;
    let f = |id: u32| new.values@[id as int - 1].1@; let g = |id: u32| old.values@[id as int - 1].1@;
    assert forall|v: ValueView| out.to_set().map(f).contains(v) == ids.to_set().map(g).contains(v) by {
        if out.to_set().map(f).contains(v) {
            let x = choose|x: u32| out.to_set().contains(x) && f(x) == v;
            let j = out.index_of(x);
            assert(ids.to_set().contains(ids[j]));
        }
        if ids.to_set().map(g).contains(v) {
            let x = choose|x: u32| ids.to_set().contains(x) && g(x) == v;
            let j = ids.index_of(x);
            assert(stored_code(new, Component(k as u8), old.values@[ids[j] as int - 1].1, out[j]));
            assert(out.to_set().contains(out[j]));
        }
    }
    assert(out.to_set().map(f) =~= ids.to_set().map(g));
}

proof fn lemma_ids_selected(c: Constants, k: int, u: Universe)
    requires 0 <= k < MAX_ARITY, u matches Some(ids)
        && (forall|j: int| 0 <= j < (*ids)@.len() ==> 0 < (#[trigger] (*ids)@[j]) <= c.values@.len() && c.values@[(*ids)@[j] as int - 1].0.0 == k)
        && forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k ==> (*ids)@.contains((j + 1) as u32),
        c.values@.len() <= u32::MAX,
    ensures forall|v: ValueView| #[trigger] selected_values(c, u).unwrap().contains(v) == has_at(c, k, v),
        forall|j: int| 0 <= j < (*u.unwrap())@.len() ==> 0 < (#[trigger] (*u.unwrap())@[j]) <= c.values@.len()
            && c.values@[(*u.unwrap())@[j] as int - 1].0 == enc::field_at(k),
{
    let ids = (*u.unwrap())@;
    let f = |id: u32| c.values@[id as int - 1].1@;
    assert forall|v: ValueView| #[trigger] selected_values(c, u).unwrap().contains(v) == has_at(c, k, v) by {
        if ids.to_set().map(f).contains(v) {
            let x = choose|x: u32| ids.to_set().contains(x) && f(x) == v;
            let j = ids.index_of(x);
            assert(c.values@[ids[j] as int - 1].0.0 == k);
        }
        if has_at(c, k, v) {
            let j = choose|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k && c.values@[j].1@ == v;
            assert(ids.contains((j + 1) as u32));
            assert(ids.to_set().contains((j + 1) as u32));
            assert(f((j + 1) as u32) == v);
        }
    }
}

/// The assembled shadow meets `shadow_wf`.
proof fn lemma_shadow(a: PolicyAnalyzer, s: PolicyAnalyzer, flags: Seq<bool>, fs: Set<FieldView>)
    requires analyzer_state_wf(a), flags_of(a, flags, fs),
        constants_wf(s.constants), s.constants.registry.fields() == a.constants.registry.fields(),
        s.universes@.len() == MAX_ARITY,
        forall|m: int| 0 <= m < MAX_ARITY ==> #[trigger] universe_ok(a, s.constants, flags, m, s.universes[m]),
        forall|m: int, v: ValueView| 0 <= m < MAX_ARITY ==> (#[trigger] has_at(s.constants, m, v) <==> target(a, flags, m, v)),
        forall|m: int| 0 <= m < MAX_ARITY && #[trigger] flags[m] ==> ascending_at(s.constants, m),
        s.rules@.len() == 0, s.flats@.len() == 0, s.owner == a.owner,
        s.declared@ == ordered_domains(a@.domains, a@.known, fs),
    ensures shadow_wf(a, s, flags, fs),
{
    broadcast use vstd::set_lib::lemma_set_empty_equivalency_len;
    let fields = a.constants.registry.fields();
    let d = a@.domains; let known = a@.known;
    let o = ordered_domains(d, known, fs);
    let names = registry_names(fields);
    assert(universes_wf(s.constants, s.universes)) by {
        assert forall|i: int| 0 <= i < s.universes@.len() implies match #[trigger] s.universes[i] {
            None => true, Some(ids) => (*ids)@.no_duplicates() && forall|j: int| 0 <= j < (*ids)@.len()
                ==> 0 < (#[trigger] (*ids)@[j]) <= s.constants.values@.len() && s.constants.values@[(*ids)@[j] as int - 1].0 == enc::field_at(i),
        } by { assert(universe_ok(a, s.constants, flags, i, s.universes[i])); }
    }
    // Values of a pointed coordinate are its points; other coordinates keep their values.
    assert forall|i: int| 0 <= i < fields.len() implies
        (#[trigger] known_values(s.constants)[fields[i].0]) == ordered_known(d, known, fs)[fields[i].0]
        && domain_at(o, fields[i].0) == selected_values(s.constants, s.universes[i]) by {
        let name = fields[i].0;
        lemma_has_at_known(a.constants, i, ValueView::Int(0));
        assert(domain_at(d, name) == selected_values(a.constants, a.universes[i]));
        assert(universe_ok(a, s.constants, flags, i, s.universes[i]));
        assert forall|v: ValueView| known_values(s.constants)[name].contains(v) == ordered_known(d, known, fs)[name].contains(v) by {
            lemma_has_at_known(s.constants, i, v);
            lemma_has_at_known(a.constants, i, v);
            assert(has_at(s.constants, i, v) == target(a, flags, i, v));
        }
        assert(known_values(s.constants)[name] =~= ordered_known(d, known, fs)[name]);
        if a.universes[i] is None && flags[i] {
            let u = s.universes[i];
            assert forall|v: ValueView| selected_values(s.constants, u).unwrap().contains(v) == int_points(known[name]).contains(v) by {
                assert(has_at(s.constants, i, v) == target(a, flags, i, v));
            }
            assert(selected_values(s.constants, u).unwrap() =~= int_points(known[name]));
        }
    }
    assert(known_values(s.constants) =~= ordered_known(d, known, fs)) by {
        assert forall|k: FieldView| #[trigger] known_values(s.constants).contains_key(k) implies
            known_values(s.constants)[k] == ordered_known(d, known, fs)[k] by {
            lemma_registry_named(fields, k);
            let i = choose|i: int| 0 <= i < fields.len() && (#[trigger] fields[i]).0 == k;
        }
    }
    assert(d.dom() + fs =~= o.dom());
    assert(o.dom().subset_of(names));
    fields.map_values(|p: (FieldView, Option<Ty>)| p.0).lemma_cardinality_of_set();
    vstd::set_lib::lemma_len_subset(o.dom(), names);
    assert forall|i: int| 0 <= i < MAX_ARITY implies if i < fields.len() {
        domain_at(s@.domains, fields[i].0) == selected_values(s.constants, #[trigger] s.universes[i])
    } else { (#[trigger] s.universes[i]) is None } by {
        assert(universe_ok(a, s.constants, flags, i, s.universes[i]));
    }
    assert forall|k: FieldView| #[trigger] o.contains_key(k) implies match o[k] {
        None => true,
        Some(vs) => vs.len() > 0 && (exists|t: Ty| #[trigger] all_of_type(vs, t)),
    } by {
        if gets_points(d, fs, k) {
            assert(o[k] == Some(int_points(known[k])));
            lemma_registry_named(fields, k);
            let i = choose|i: int| 0 <= i < fields.len() && (#[trigger] fields[i]).0 == k;
            assert(flags[i]);
            let ks = known[k];
            lemma_has_at_known(a.constants, i, ValueView::Int(0));
            assert forall|v: ValueView| #[trigger] int_points(ks).contains(v) implies value_ty(v) == Ty::Int by {
                lemma_int_points_member(ks, v);
            }
            assert(all_of_type(int_points(ks), Ty::Int));
            if exists|v: ValueView| #[trigger] ks.contains(v) && v is Int {
                let v = choose|v: ValueView| #[trigger] ks.contains(v) && v is Int;
                lemma_int_points_member(ks, v);
                assert(ks.contains(ValueView::Int(v->Int_0)));
                assert(int_points(ks).contains(v));
            } else {
                lemma_int_points_member(ks, ValueView::Int(0));
                assert(int_points(ks).contains(ValueView::Int(0)));
            }
            assert(int_points(ks).len() > 0);
        } else {
            assert(o[k] == domain_at(d, k));
            if let Some(vs) = o[k] {
                assert(d.contains_key(k));
                assert(domains_wf(d));
                assert(d[k] == Some(vs));
                let t = choose|t: Ty| #[trigger] all_of_type(vs, t);
                assert(vs.len() > 0);
            }
        }
    }
    assert(domains_linked(s));
    lemma_domains_correspond(s);
    assert forall|k: int, v: ValueView| #[trigger] has_at(a.constants, k, v) implies has_at(s.constants, k, v) by {
        let j = choose|j: int| 0 <= j < a.constants.values@.len() && (#[trigger] a.constants.values@[j]).0.0 == k && a.constants.values@[j].1@ == v;
        assert(0 <= k < MAX_ARITY);
        if flags[k] && a.universes[k] is None {
            assert(tagged(a.constants, a.constants.values@[j].0, a.constants.values@[j].1));
            lemma_has_at_known(a.constants, k, v);
            lemma_int_points_member(known_values(a.constants)[fields[k].0], v);
            assert(value_ty(v) == Ty::Int);
            assert(known_values(a.constants)[fields[k].0].contains(ValueView::Int(v->Int_0)));
        }
        assert(target(a, flags, k, v));
    }
}

/// A registered coordinate's known values are the values interned there.
proof fn lemma_has_at_known(c: Constants, i: int, v: ValueView)
    requires constants_wf(c), 0 <= i < c.registry.fields().len(),
    ensures known_values(c).contains_key(c.registry.fields()[i].0),
        known_values(c)[c.registry.fields()[i].0].contains(v) == has_at(c, i, v),
{
    let fs = c.registry.fields(); let name = fs[i].0;
    lemma_registry_at(fs, MAX_ARITY as nat, i);
    lemma_known_member(c, name, v);
    if has_at(c, i, v) {
        let j = choose|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == i && c.values@[j].1@ == v;
        assert(fs[c.values@[j].0.0 as int].0 == name);
    }
    if known_values(c)[name].contains(v) {
        let j = choose|j: int| 0 <= j < c.values@.len() && fs[(#[trigger] c.values@[j]).0.0 as int].0 == name && c.values@[j].1@ == v;
        assert(tagged(c, c.values@[j].0, c.values@[j].1));
        assert(c.values@[j].0.0 == i);
    }
}

/// The values interned at coordinate `k`, in id order.
fn values_at(c: &Constants, k: usize) -> (out: Vec<Value>)
    ensures forall|v: ValueView| listed(out@, v) <==> has_at(*c, k as int, v),
        forall|i: int| 0 <= i < out@.len() ==> from_at(*c, k as int, #[trigger] out@[i]),
{
    let mut out: Vec<Value> = Vec::new();
    let mut j = 0;
    while j < c.values.len()
        invariant j <= c.values@.len(),
            forall|v: ValueView| listed(out@, v) <==> exists|m: int| 0 <= m < j
                && (#[trigger] c.values@[m]).0.0 == k && c.values@[m].1@ == v,
            forall|i: int| 0 <= i < out@.len() ==> from_at(*c, k as int, #[trigger] out@[i]),
        decreases c.values@.len() - j,
    {
        let ghost before = out@;
        if c.values[j].0.index() == k {
            out.push(c.values[j].1.clone());
            proof {
                assert forall|i: int| 0 <= i < out@.len() implies from_at(*c, k as int, #[trigger] out@[i]) by {
                    if i < before.len() { assert(out@[i] == before[i]); assert(from_at(*c, k as int, before[i])); }
                    else { assert(c.values@[j as int].1 == out@[i]); }
                }
                assert forall|v: ValueView| listed(out@, v) <==> exists|m: int| 0 <= m < j + 1
                    && (#[trigger] c.values@[m]).0.0 == k && c.values@[m].1@ == v by {
                    if listed(out@, v) {
                        let i = choose|i: int| 0 <= i < out@.len() && (#[trigger] out@[i])@ == v;
                        if i < before.len() { assert(out@[i] == before[i]); assert(listed(before, v)); }
                        else { assert(c.values@[j as int].1@ == v); }
                    }
                    if exists|m: int| 0 <= m < j + 1 && (#[trigger] c.values@[m]).0.0 == k && c.values@[m].1@ == v {
                        let m = choose|m: int| 0 <= m < j + 1 && (#[trigger] c.values@[m]).0.0 == k && c.values@[m].1@ == v;
                        if m < j {
                            assert(listed(before, v));
                            let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i])@ == v;
                            assert(out@[i] == before[i]);
                        } else { assert(out@[before.len() as int]@ == v); }
                    }
                }
            }
        } else {
            proof {
                assert forall|v: ValueView| listed(out@, v) <==> exists|m: int| 0 <= m < j + 1
                    && (#[trigger] c.values@[m]).0.0 == k && c.values@[m].1@ == v by {
                    if exists|m: int| 0 <= m < j + 1 && (#[trigger] c.values@[m]).0.0 == k && c.values@[m].1@ == v {
                        let m = choose|m: int| 0 <= m < j + 1 && (#[trigger] c.values@[m]).0.0 == k && c.values@[m].1@ == v;
                        assert(m < j);
                    }
                }
            }
        }
        j += 1;
    }
    out
}

/// The integers of `xs`, or with `expand` their points (`int_points`), in ascending order.
fn ordered_points(xs: &[Value], expand: bool, #[cfg(verus_keep_ghost)] Ghost(ks): Ghost<Set<ValueView>>) -> (out: Vec<Value>)
    requires forall|v: ValueView| listed(xs@, v) <==> ks.contains(v),
        forall|v: ValueView| #[trigger] ks.contains(v) ==> v is Int,
    ensures sorted_ints(out@),
        forall|v: ValueView| listed(out@, v) <==> if expand { int_points(ks).contains(v) } else { ks.contains(v) },
{
    let mut ints: Vec<i64> = Vec::new();
    let mut i = 0;
    while i < xs.len()
        invariant i <= xs@.len(),
            forall|x: i64| ints@.contains(x) <==> exists|u: int| 0 <= u < i && #[trigger] hit(xs@[u]@, x, expand),
        decreases xs@.len() - i,
    {
        let ghost before = ints@;
        if let Value::Int(y) = &xs[i] {
            let y = *y;
            if expand {
                let mut d: i64 = -3;
                while d <= 3
                    invariant -3 <= d <= 4, i < xs@.len(), xs@[i as int]@ == ValueView::Int(y),
                        forall|x: i64| ints@.contains(x) <==> before.contains(x) || (y - 3 <= x && x < y + d),
                    decreases 4 - d,
                {
                    let ghost prior = ints@;
                    if let Some(p) = y.checked_add(d) {
                        ints.push(p);
                        proof {
                            assert forall|x: i64| ints@.contains(x) <==> before.contains(x) || (y - 3 <= x && x < y + d + 1) by {
                                assert(ints@ == prior.push(p));
                                assert(ints@[prior.len() as int] == p);
                                assert(p == y + d);
                                assert(prior.contains(x) == (before.contains(x) || (y - 3 <= x && x < y + d)));
                                if x == p { assert(ints@.contains(x)); }
                                else {
                                    if ints@.contains(x) { let n = ints@.index_of(x); assert(prior[n] == x); assert(prior.contains(x)); }
                                    if prior.contains(x) { let n = prior.index_of(x); assert(ints@[n] == x); assert(ints@.contains(x)); }
                                    assert(ints@.contains(x) == prior.contains(x));
                                }
                            }
                        }
                    } else {
                        proof {
                            assert forall|x: i64| ints@.contains(x) <==> before.contains(x) || (y - 3 <= x && x < y + d + 1) by {
                                assert(x != y + d);
                            }
                        }
                    }
                    d += 1;
                }
                proof { assert forall|x: i64| #[trigger] ints@.contains(x) == (before.contains(x) || hit(xs@[i as int]@, x, expand)) by {} }
            } else {
                ints.push(y);
                proof {
                    assert(xs@[i as int]@ == ValueView::Int(y));
                    assert forall|x: i64| #[trigger] ints@.contains(x) == (before.contains(x) || hit(xs@[i as int]@, x, expand)) by {
                        assert(hit(xs@[i as int]@, x, expand) == (x == y));
                        assert(ints@ == before.push(y));
                        assert(ints@[before.len() as int] == y);
                        if x == y { assert(ints@.contains(x)); }
                        else {
                            if ints@.contains(x) { let n = ints@.index_of(x); assert(before[n] == x); assert(before.contains(x)); }
                            if before.contains(x) { let n = before.index_of(x); assert(ints@[n] == x); assert(ints@.contains(x)); }
                        }
                    }
                }
            }
        } else {
            proof {
                assert(xs@[i as int]@ is Str);
                assert forall|x: i64| #[trigger] ints@.contains(x) == (before.contains(x) || hit(xs@[i as int]@, x, expand)) by {}
            }
        }
        proof {
            assert(forall|x: i64| #[trigger] ints@.contains(x) == (before.contains(x) || hit(xs@[i as int]@, x, expand)));
            assert forall|x: i64| ints@.contains(x) <==> exists|u: int| 0 <= u < i + 1 && #[trigger] hit(xs@[u]@, x, expand) by {
                if ints@.contains(x) {
                    if before.contains(x) {
                        let u = choose|u: int| 0 <= u < i && #[trigger] hit(xs@[u]@, x, expand);
                        assert(0 <= u < i + 1 && hit(xs@[u]@, x, expand));
                    } else {
                        assert(hit(xs@[i as int]@, x, expand));
                    }
                }
                if exists|u: int| 0 <= u < i + 1 && #[trigger] hit(xs@[u]@, x, expand) {
                    let u = choose|u: int| 0 <= u < i + 1 && #[trigger] hit(xs@[u]@, x, expand);
                    if u < i { assert(before.contains(x)); } else { assert(u == i as int); assert(hit(xs@[i as int]@, x, expand)); assert(ints@.contains(x)); }
                }
            }
        }
        i += 1;
    }
    let ghost raw = ints@;
    if expand && ints.is_empty() {
        ints.push(0); ints.push(1); ints.push(2);
        proof { assert(ints@ =~= seq![0i64, 1i64, 2i64]); }
    }
    let ghost unsorted = ints@;
    ints.as_mut_slice().sort_unstable();
    let ghost sorted = ints@;
    proof {
        history_semantics::normalize_verify::lemma_multiset_members(unsorted, sorted);
        assert forall|i: int, j: int| 0 <= i <= j < sorted.len() implies sorted[i] <= sorted[j] by {
            if i < j { assert(!(vstd::std_specs::cmp::OrdSpec::cmp_spec(&sorted[i], &sorted[j]) is Greater)); }
        }
    }
    let mut out: Vec<Value> = Vec::new();
    let mut n = 0;
    while n < ints.len()
        invariant n <= ints@.len(), ints@ == sorted, out@.len() == n,
            forall|m: int| 0 <= m < n ==> (#[trigger] out@[m])@ == ValueView::Int(sorted[m]),
        decreases ints@.len() - n,
    {
        out.push(Value::Int(ints[n]));
        n += 1;
    }
    proof {
        assert forall|i: int, j: int| 0 <= i <= j < out@.len() implies int_of((#[trigger] out@[i])@) <= int_of((#[trigger] out@[j])@) by {
            assert(sorted[i] <= sorted[j]);
        }
        assert forall|v: ValueView| listed(out@, v) <==> if expand { int_points(ks).contains(v) } else { ks.contains(v) } by {
            lemma_int_points_member(ks, v);
            if listed(out@, v) {
                let m = choose|m: int| 0 <= m < out@.len() && (#[trigger] out@[m])@ == v;
                assert(sorted.contains(sorted[m]));
            }
            if let ValueView::Int(x) = v {
                if sorted.contains(x) {
                    let m = sorted.index_of(x);
                    assert(out@[m]@ == v);
                }
                if expand {
                    if exists|a: ValueView| #[trigger] ks.contains(a) && a is Int {
                        let a = choose|a: ValueView| #[trigger] ks.contains(a) && a is Int;
                        let u0 = choose|u: int| 0 <= u < xs@.len() && (#[trigger] xs@[u])@ == a;
                        assert(hit(xs@[u0]@, a->Int_0, expand));
                        assert(raw.contains(a->Int_0));
                        assert(unsorted == raw);
                        if int_points(ks).contains(v) {
                            let y = choose|y: i64| #[trigger] ks.contains(ValueView::Int(y)) && y - 3 <= x <= y + 3;
                            let u = choose|u: int| 0 <= u < xs@.len() && (#[trigger] xs@[u])@ == ValueView::Int(y);
                            assert(hit(xs@[u]@, x, expand));
                            assert(unsorted.contains(x));
                        }
                        if unsorted.contains(x) {
                            let u = choose|u: int| 0 <= u < xs@.len() && #[trigger] hit(xs@[u]@, x, expand);
                            assert(listed(xs@, xs@[u]@));
                        }
                    } else {
                        if xs@.len() > 0 { assert(listed(xs@, xs@[0]@)); assert(ks.contains(xs@[0]@)); }
                        assert(raw.len() == 0) by { if raw.len() > 0 { assert(raw.contains(raw[0])); } }
                        assert(unsorted == seq![0i64, 1i64, 2i64]);
                        if 0 <= x <= 2 { assert(unsorted[x as int] == x); }
                    }
                } else {
                    assert(unsorted == raw);
                    if ks.contains(v) {
                        let u = choose|u: int| 0 <= u < xs@.len() && (#[trigger] xs@[u])@ == v;
                        assert(hit(xs@[u]@, x, expand));
                        assert(unsorted.contains(x));
                    }
                    if unsorted.contains(x) {
                        let u = choose|u: int| 0 <= u < xs@.len() && #[trigger] hit(xs@[u]@, x, expand);
                        assert(listed(xs@, xs@[u]@));
                    }
                }
            } else if !expand && ks.contains(v) {
                assert(v is Int);
            }
        }
    }
    out
}

/// Interns `xs` at coordinate `k`. Sorted integers interned into an empty coordinate keep ascending ids.
fn intern_all(c: &mut Constants, k: usize, xs: &[Value]) -> (result: Result<(), HistoryError>)
    requires constants_wf(*old(c)), k < MAX_ARITY,
        forall|i: int| 0 <= i < xs@.len() ==> tagged(*old(c), Component(k as u8), #[trigger] xs@[i]),
    ensures final(c).registry == old(c).registry,
        result matches Err(e) ==> e matches HistoryError::IdExhausted { .. },
        result is Ok ==> constants_wf(*final(c)) && old(c).values@.is_prefix_of(final(c).values@)
            && (forall|j: int| old(c).values@.len() <= j < final(c).values@.len() ==> (#[trigger] final(c).values@[j]).0.0 == k)
            && (forall|v: ValueView| has_at(*final(c), k as int, v) <==> has_at(*old(c), k as int, v) || listed(xs@, v))
            && (sorted_ints(xs@) && (forall|v: ValueView| !has_at(*old(c), k as int, v)) ==> ascending_at(*final(c), k as int)),
{
    let ghost start = *c;
    let ghost empty = forall|v: ValueView| !has_at(start, k as int, v);
    proof {
        if empty {
            assert forall|j: int| 0 <= j < start.values@.len() implies (#[trigger] start.values@[j]).0.0 != k by {
                if start.values@[j].0.0 == k { assert(has_at(start, k as int, start.values@[j].1@)); }
            }
        }
    }
    let mut i = 0;
    while i < xs.len()
        invariant i <= xs@.len(), k < MAX_ARITY, constants_wf(*c), c.registry == start.registry,
            start == *old(c), empty == forall|v: ValueView| !has_at(start, k as int, v),
            start.values@.is_prefix_of(c.values@),
            forall|n: int| 0 <= n < xs@.len() ==> tagged(start, Component(k as u8), #[trigger] xs@[n]),
            forall|j: int| start.values@.len() <= j < c.values@.len() ==> (#[trigger] c.values@[j]).0.0 == k,
            forall|v: ValueView| #[trigger] has_at(*c, k as int, v) <==> has_at(start, k as int, v) || listed_upto(xs@, i as int, v),
            sorted_ints(xs@) && empty ==> ascending_at(*c, k as int)
                && forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k
                    ==> c.values@[j].1@ is Int && (i < xs@.len() ==> int_of(c.values@[j].1@) <= int_of(xs@[i as int]@)),
        decreases xs@.len() - i,
    {
        let ghost before = *c;
        let field = Component(k as u8);
        proof { assert(tagged(before, field, xs@[i as int])); }
        let interned = c.try_intern(field, &xs[i]);
        if interned.is_err() { return Err(HistoryError::IdExhausted { domain: "constant" }); }
        proof {
            let x = xs@[i as int];
            if c.values@ == before.values@ {
                let id = interned->Ok_0;
                assert(c.values@[id as int - 1].0 == field && c.values@[id as int - 1].1@ == x@);
            } else {
                assert(c.values@ == before.values@.push((field, x)));
            }
            assert forall|j: int| start.values@.len() <= j < c.values@.len() implies (#[trigger] c.values@[j]).0.0 == k by {
                if j < before.values@.len() { assert(c.values@[j] == before.values@[j]); }
            }
            assert forall|v: ValueView| #[trigger] has_at(*c, k as int, v) <==> has_at(start, k as int, v) || listed_upto(xs@, i + 1, v) by {
                if listed_upto(xs@, i as int, v) {
                    let u = choose|u: int| 0 <= u < i && (#[trigger] xs@[u])@ == v;
                    assert(0 <= u < i + 1 && xs@[u]@ == v);
                }
                if has_at(*c, k as int, v) {
                    let j = choose|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k && c.values@[j].1@ == v;
                    if j < before.values@.len() { assert(before.values@[j] == c.values@[j]); assert(has_at(before, k as int, v)); }
                    else { assert(xs@[i as int]@ == v); }
                }
                if has_at(before, k as int, v) {
                    let j = choose|j: int| 0 <= j < before.values@.len() && (#[trigger] before.values@[j]).0.0 == k && before.values@[j].1@ == v;
                    assert(c.values@[j] == before.values@[j]);
                }
                if has_at(start, k as int, v) {
                    let j = choose|j: int| 0 <= j < start.values@.len() && (#[trigger] start.values@[j]).0.0 == k && start.values@[j].1@ == v;
                    assert(before.values@[j] == start.values@[j]);
                    assert(has_at(before, k as int, v));
                }
                if listed_upto(xs@, i + 1, v) {
                    let u = choose|u: int| 0 <= u < i + 1 && (#[trigger] xs@[u])@ == v;
                    if u < i { assert(listed_upto(xs@, i as int, v)); }
                    if u == i {
                        if c.values@ == before.values@ {
                            let id = interned->Ok_0;
                            assert(c.values@[id as int - 1].0.0 == k && c.values@[id as int - 1].1@ == v);
                        } else { assert(c.values@[before.values@.len() as int].1@ == v); }
                    }
                }
            }
            if sorted_ints(xs@) && empty {
                assert forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k
                    implies c.values@[j].1@ is Int && (i + 1 < xs@.len() ==> int_of(c.values@[j].1@) <= int_of(xs@[i + 1]@)) by {
                    if j < before.values@.len() { assert(c.values@[j] == before.values@[j]); }
                    else { assert(c.values@[j].1 == x); }
                    if i + 1 < xs@.len() { assert(int_of(xs@[i as int]@) <= int_of(xs@[i + 1]@)); }
                }
                if c.values@ != before.values@ {
                    let n = before.values@.len() as int;
                    assert forall|j: int| 0 <= j < n && (#[trigger] c.values@[j]).0.0 == k
                        implies int_of(c.values@[j].1@) < int_of(x@) by {
                        assert(c.values@[j] == before.values@[j]);
                        assert(c.values@[j].1@ != c.values@[n].1@);
                    }
                }
                assert forall|a: int, b: int| 0 <= a < b < c.values@.len() && (#[trigger] c.values@[a]).0.0 == k && (#[trigger] c.values@[b]).0.0 == k
                    implies match (c.values@[a].1@, c.values@[b].1@) { (ValueView::Int(x1), ValueView::Int(y1)) => x1 < y1, _ => false } by {
                    if b < before.values@.len() { assert(c.values@[a] == before.values@[a] && c.values@[b] == before.values@[b]); }
                }
            }
        }
        i += 1;
    }
    proof {
        if sorted_ints(xs@) && empty {}
        assert forall|v: ValueView| listed_upto(xs@, xs@.len() as int, v) == listed(xs@, v) by {
            if listed(xs@, v) { let u = choose|u: int| 0 <= u < xs@.len() && (#[trigger] xs@[u])@ == v; }
        }
    }
    Ok(())
}

/// Ids of `new` for the values `ids` name in `old`; no value is interned.
fn remap(src: &Constants, new: &mut Constants, k: usize, ids: &[ConstId]) -> (result: Result<Vec<ConstId>, HistoryError>)
    requires book_wf(*src), constants_wf(*old(new)), k < MAX_ARITY, ids@.no_duplicates(),
        src.registry.fields() == old(new).registry.fields(),
        forall|j: int| 0 <= j < ids@.len() ==> 0 < (#[trigger] ids@[j]) <= src.values@.len() && src.values@[ids@[j] as int - 1].0.0 == k,
        forall|v: ValueView| has_at(*src, k as int, v) ==> has_at(*old(new), k as int, v),
        forall|j: int| 0 <= j < src.values@.len() ==> tagged(*src, (#[trigger] src.values@[j]).0, src.values@[j].1),
    ensures final(new).values@ == old(new).values@, final(new).registry == old(new).registry, constants_wf(*final(new)),
        result matches Err(e) ==> e matches HistoryError::IdExhausted { .. },
        result matches Ok(out) ==> out@.len() == ids@.len() && out@.no_duplicates()
            && forall|j: int| 0 <= j < out@.len() ==> stored_code(*final(new), Component(k as u8), src.values@[ids@[j] as int - 1].1, #[trigger] out@[j]),
{
    let ghost start = *new;
    let mut out: Vec<ConstId> = Vec::new();
    let mut i = 0;
    while i < ids.len()
        invariant i <= ids@.len(), out@.len() == i, new.values@ == start.values@, new.registry == start.registry,
            constants_wf(*new), book_wf(*src), k < MAX_ARITY, ids@.no_duplicates(),
            src.registry.fields() == start.registry.fields(),
            forall|j: int| 0 <= j < ids@.len() ==> 0 < (#[trigger] ids@[j]) <= src.values@.len() && src.values@[ids@[j] as int - 1].0.0 == k,
            forall|v: ValueView| has_at(*src, k as int, v) ==> has_at(start, k as int, v),
            forall|j: int| 0 <= j < src.values@.len() ==> tagged(*src, (#[trigger] src.values@[j]).0, src.values@[j].1),
            forall|j: int| 0 <= j < i ==> stored_code(*new, Component(k as u8), src.values@[ids@[j] as int - 1].1, #[trigger] out@[j]),
            forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] out@[a]) != (#[trigger] out@[b]),
        decreases ids@.len() - i,
    {
        let ghost before = *new;
        let index = ids[i] as usize - 1;
        let field = Component(k as u8);
        let value = &src.values[index].1;
        proof {
            assert(has_at(*src, k as int, value@));
            assert(tagged(*src, src.values@[index as int].0, *value));
        }
        let id = match new.try_intern(field, value) {
            Ok(id) => id,
            Err(_) => {
                proof {
                    let j = choose|j: int| 0 <= j < start.values@.len() && (#[trigger] start.values@[j]).0.0 == k && start.values@[j].1@ == value@;
                    assert(new.values@[j].0 == field);
                }
                return Err(HistoryError::IdExhausted { domain: "constant" });
            },
        };
        proof {
            if new.values@ != before.values@ {
                let j = choose|j: int| 0 <= j < start.values@.len() && (#[trigger] start.values@[j]).0.0 == k && start.values@[j].1@ == value@;
                let n = before.values@.len() as int;
                assert(new.values@[n] == (field, *value));
                assert(new.values@[j] == before.values@[j]);
                assert(new.values@[j].0 == new.values@[n].0);
            }
            assert(new.values@ == before.values@);
        }
        out.push(id);
        proof {
            assert forall|a: int, b: int| 0 <= a < b < i + 1 implies (#[trigger] out@[a]) != (#[trigger] out@[b]) by {
                if b == i && out@[a] == out@[b] {
                    let x = ids@[a] as int - 1; let y = ids@[b] as int - 1;
                    assert(src.values@[x].1@ == src.values@[y].1@);
                    assert(src.values@[x].0 == src.values@[y].0);
                    if x < y { assert(src.values@[x].1@ != src.values@[y].1@); }
                    else if y < x { assert(src.values@[y].1@ != src.values@[x].1@); }
                    assert(ids@[a] == ids@[b]);
                }
            }
        }
        i += 1;
    }
    Ok(out)
}

/// Every id interned at coordinate `k`, ascending.
fn ids_at(c: &Constants, k: usize) -> (out: Vec<ConstId>)
    requires book_wf(*c),
    ensures out@.no_duplicates(),
        forall|j: int| 0 <= j < out@.len() ==> 0 < (#[trigger] out@[j]) <= c.values@.len() && c.values@[out@[j] as int - 1].0.0 == k,
        forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0.0 == k ==> out@.contains((j + 1) as u32),
{
    let mut out: Vec<ConstId> = Vec::new();
    let mut j = 0;
    while j < c.values.len()
        invariant j <= c.values@.len(), c.values@.len() <= u32::MAX,
            forall|n: int| 0 <= n < out@.len() ==> 0 < (#[trigger] out@[n]) <= j && c.values@[out@[n] as int - 1].0.0 == k,
            forall|a: int, b: int| 0 <= a < b < out@.len() ==> (#[trigger] out@[a]) < (#[trigger] out@[b]),
            forall|n: int| 0 <= n < j && (#[trigger] c.values@[n]).0.0 == k ==> out@.contains((n + 1) as u32),
        decreases c.values@.len() - j,
    {
        let ghost before = out@;
        if c.values[j].0.index() == k {
            out.push((j + 1) as u32);
            proof {
                assert forall|n: int| 0 <= n < j + 1 && (#[trigger] c.values@[n]).0.0 == k implies out@.contains((n + 1) as u32) by {
                    if n < j { let m = before.index_of((n + 1) as u32); assert(out@[m] == before[m]); }
                    else { assert(out@[before.len() as int] == (n + 1) as u32); }
                }
            }
        }
        j += 1;
    }
    proof {
        assert forall|a: int, b: int| 0 <= a < out@.len() && 0 <= b < out@.len() && a != b implies out@[a] != out@[b] by {
            if a < b { assert(out@[a] < out@[b]); } else { assert(out@[b] < out@[a]); }
        }
    }
    out
}

impl PolicyAnalyzer {
    /// The shadow analyzer, without rules, for the `>`-compared fields `fs` marked by `flags`.
    // shortcut: rebuilt per query, O(constants); cache it per analyzer state if `>` policies are queried in bulk
    pub(crate) fn shadow(&self, flags: &[bool], #[cfg(verus_keep_ghost)] Ghost(fs): Ghost<Set<FieldView>>) -> (result: Result<PolicyAnalyzer, HistoryError>)
        requires analyzer_state_wf(*self), flags_of(*self, flags@, fs),
        ensures match result {
            Ok(s) => shadow_wf(*self, s, flags@, fs),
            Err(e) => e matches HistoryError::IdExhausted { .. },
        },
    {
        let ghost a = *self;
        let ghost fields = self.constants.registry.fields();
        let mut constants = Constants::empty();
        constants.registry = self.constants.registry.copy();
        let mut k: usize = 0;
        while k < MAX_ARITY
            invariant k <= MAX_ARITY, analyzer_state_wf(a), *self == a, flags_of(a, flags@, fs),
                fields == a.constants.registry.fields(),
                constants_wf(constants), constants.registry.fields() == fields,
                forall|j: int| 0 <= j < constants.values@.len() ==> (#[trigger] constants.values@[j]).0.0 < k,
                forall|m: int, v: ValueView| 0 <= m < k ==> (#[trigger] has_at(constants, m, v) <==> target(a, flags@, m, v)),
                forall|m: int| 0 <= m < k && #[trigger] flags@[m] ==> ascending_at(constants, m),
            decreases MAX_ARITY - k,
        {
            let ghost before = constants;
            let entries = values_at(&self.constants, k);
            let ghost ks = if k < fields.len() { known_values(a.constants)[fields[k as int].0] } else { Set::empty() };
            proof {
                assert forall|v: ValueView| listed(entries@, v) <==> ks.contains(v) by {
                    if k < fields.len() { lemma_has_at_known(a.constants, k as int, v); }
                    else if has_at(a.constants, k as int, v) {
                        let j = choose|j: int| 0 <= j < a.constants.values@.len() && (#[trigger] a.constants.values@[j]).0.0 == k && a.constants.values@[j].1@ == v;
                        assert(tagged(a.constants, a.constants.values@[j].0, a.constants.values@[j].1));
                    }
                }
            }
            let flagged = flags[k];
            let list = if flagged {
                proof {
                    assert forall|v: ValueView| #[trigger] ks.contains(v) implies v is Int by {
                        lemma_has_at_known(a.constants, k as int, v);
                        let j = choose|j: int| 0 <= j < a.constants.values@.len() && (#[trigger] a.constants.values@[j]).0.0 == k && a.constants.values@[j].1@ == v;
                        assert(tagged(a.constants, a.constants.values@[j].0, a.constants.values@[j].1));
                    }
                }
                #[cfg(verus_keep_ghost)]
                let points = ordered_points(&entries, self.universes[k].is_none(), Ghost(ks));
                #[cfg(not(verus_keep_ghost))]
                let points = ordered_points(&entries, self.universes[k].is_none());
                points
            } else { entries };
            proof {
                assert forall|i: int| 0 <= i < list@.len() implies tagged(constants, Component(k as u8), #[trigger] list@[i]) by {
                    if !flagged {
                        assert(from_at(a.constants, k as int, list@[i]));
                        let j = choose|j: int| 0 <= j < a.constants.values@.len()
                            && (#[trigger] a.constants.values@[j]).0.0 == k && a.constants.values@[j].1 == list@[i];
                        assert(tagged(a.constants, a.constants.values@[j].0, a.constants.values@[j].1));
                    } else { assert(sorted_ints(list@)); assert(list@[i]@ is Int); }
                }
            }
            intern_all(&mut constants, k, &list)?;
            proof {
                assert forall|v: ValueView| !has_at(before, k as int, v) by {
                    if has_at(before, k as int, v) {
                        let j = choose|j: int| 0 <= j < before.values@.len() && (#[trigger] before.values@[j]).0.0 == k && before.values@[j].1@ == v;
                    }
                }
                assert forall|m: int, v: ValueView| 0 <= m < k + 1 implies (#[trigger] has_at(constants, m, v) <==> target(a, flags@, m, v)) by {
                    if m < k {
                        if has_at(constants, m, v) {
                            let j = choose|j: int| 0 <= j < constants.values@.len() && (#[trigger] constants.values@[j]).0.0 == m && constants.values@[j].1@ == v;
                            if j >= before.values@.len() { assert(constants.values@[j].0.0 == k); }
                            assert(before.values@[j] == constants.values@[j]);
                        }
                        if has_at(before, m, v) {
                            let j = choose|j: int| 0 <= j < before.values@.len() && (#[trigger] before.values@[j]).0.0 == m && before.values@[j].1@ == v;
                            assert(before.values@[j] == constants.values@[j]);
                        }
                    } else {
                        assert(m == k);
                        assert(!has_at(before, k as int, v));
                        assert(has_at(constants, m, v) == listed(list@, v));
                        if !flagged {
                            assert(listed(entries@, v) == has_at(a.constants, k as int, v));
                        } else if a.universes[k as int] is None {
                            assert(listed(list@, v) == int_points(ks).contains(v));
                            assert(target(a, flags@, m, v) == int_points(ks).contains(v));
                        } else {
                            lemma_has_at_known(a.constants, k as int, v);
                            assert(listed(list@, v) == ks.contains(v));
                        }
                    }
                }
                assert forall|j: int| 0 <= j < constants.values@.len() implies (#[trigger] constants.values@[j]).0.0 < k + 1 by {
                    if j < before.values@.len() { assert(before.values@[j] == constants.values@[j]); }
                }
                assert forall|m: int| 0 <= m < k + 1 && #[trigger] flags@[m] implies ascending_at(constants, m) by {
                    if m < k {
                        assert forall|i: int, j: int| 0 <= i < j < constants.values@.len() && (#[trigger] constants.values@[i]).0.0 == m && (#[trigger] constants.values@[j]).0.0 == m
                            implies match (constants.values@[i].1@, constants.values@[j].1@) { (ValueView::Int(x), ValueView::Int(y)) => x < y, _ => false } by {
                            if j >= before.values@.len() { assert(constants.values@[j].0.0 == k); }
                            assert(before.values@[i] == constants.values@[i] && before.values@[j] == constants.values@[j]);
                        }
                    }
                }
            }
            k += 1;
        }
        let ghost built = constants;
        let mut us: Universes = Vec::with_capacity(MAX_ARITY);
        let mut k: usize = 0;
        while k < MAX_ARITY
            invariant k <= MAX_ARITY, k == us@.len(), analyzer_state_wf(a), *self == a, flags_of(a, flags@, fs),
                fields == a.constants.registry.fields(),
                constants_wf(constants), constants.values@ == built.values@, constants.registry == built.registry,
                constants.registry.fields() == fields,
                forall|m: int, v: ValueView| 0 <= m < MAX_ARITY ==> (#[trigger] has_at(constants, m, v) <==> target(a, flags@, m, v)),
                forall|m: int| 0 <= m < k ==> #[trigger] universe_ok(a, constants, flags@, m, us@[m]),
                forall|m: int| 0 <= m < MAX_ARITY && #[trigger] flags@[m] ==> ascending_at(constants, m),
            decreases MAX_ARITY - k,
        {
            let ghost pre = constants;
            let u = match &self.universes[k] {
                Some(ids) => {
                    proof {
                        assert(universes_wf(a.constants, a.universes));
                        assert forall|v: ValueView| has_at(a.constants, k as int, v) implies has_at(constants, k as int, v) by {
                            if flags@[k as int] && a.universes[k as int] is None {} else {}
                        }
                        assert forall|j: int| 0 <= j < a.constants.values@.len() implies tagged(a.constants, (#[trigger] a.constants.values@[j]).0, a.constants.values@[j].1) by {}
                    }
                    let mapped = remap(&self.constants, &mut constants, k, ids)?;
                    let u = Some(Rc::new(mapped));
                    proof { lemma_remap_selected(a.constants, constants, k as int, a.universes[k as int], u); }
                    u
                },
                None => if flags[k] {
                    let u = Some(Rc::new(ids_at(&constants, k)));
                    proof { lemma_ids_selected(constants, k as int, u); }
                    u
                } else { None },
            };
            proof {
                assert forall|m: int, v: ValueView| 0 <= m < MAX_ARITY implies (#[trigger] has_at(constants, m, v) <==> target(a, flags@, m, v)) by {
                    assert(has_at(constants, m, v) == has_at(pre, m, v));
                }
                assert forall|m: int| 0 <= m < MAX_ARITY && #[trigger] flags@[m] implies ascending_at(constants, m) by {
                    assert(ascending_at(pre, m));
                }
            }
            us.push(u);
            proof {
                assert forall|m: int| 0 <= m < k + 1 implies #[trigger] universe_ok(a, constants, flags@, m, us@[m]) by {
                    if m < k { assert(universe_ok(a, pre, flags@, m, us@[m])); }
                }
            }
            k += 1;
        }
        let shadow = PolicyAnalyzer { constants, universes: us, rules: Vec::new(), flats: Vec::new(), owner: self.owner,
            #[cfg(verus_keep_ghost)] declared: Ghost(ordered_domains(a@.domains, a@.known, fs)) };
        proof { lemma_shadow(a, shadow, flags@, fs); }
        Ok(shadow)
    }
}

/// Some test of `f`, before index `upto`, compares coordinate `k` with `>`.
pub(crate) open spec fn flat_gt(f: FlatRule<Value>, upto: int, k: int) -> bool {
    exists|t: int| 0 <= t < upto && t < f.source.tests@.len() && #[trigger] gt_field(f.source.tests@[t]) == Some(k)
}
/// Some flat among the first `n` compares coordinate `k` with `>`.
pub(crate) open spec fn flats_gt(flats: Seq<FlatRule<Value>>, n: int, k: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] flat_gt(flats[i], flats[i].source.tests@.len() as int, k)
}

pub(crate) proof fn lemma_policy_orders(rules: Seq<RuleView>, f: FieldView)
    ensures spec::policy_orders(rules).contains(f) <==> exists|i: int| 0 <= i < rules.len() && #[trigger] rule_orders(rules[i]).contains(f),
{
    let g = |r: RuleView| rule_orders(r).to_set();
    let ss = rules.map_values(g);
    ss.to_set().lemma_flatten_contains(f);
    if spec::policy_orders(rules).contains(f) {
        let x = choose|x: Set<FieldView>| #[trigger] ss.to_set().contains(x) && x.contains(f);
        let i = ss.index_of(x);
        assert(rule_orders(rules[i]).to_set().contains(f));
    }
    if exists|i: int| 0 <= i < rules.len() && #[trigger] rule_orders(rules[i]).contains(f) {
        let i = choose|i: int| 0 <= i < rules.len() && #[trigger] rule_orders(rules[i]).contains(f);
        assert(ss[i] == rule_orders(rules[i]).to_set());
        assert(ss.to_set().contains(ss[i]));
        assert(ss[i].contains(f));
    }
}

impl PolicyAnalyzer {
    /// The coordinates some stored rule compares with `>`.
    pub(crate) fn order_flags(&self) -> (flags: Vec<bool>)
        requires self.wf(),
        ensures flags_of(*self, flags@, spec::policy_orders(self@.rules)),
            forall|k: int| 0 <= k < MAX_ARITY ==> (#[trigger] flags@[k] <==> flats_gt(self.flats@, self.flats@.len() as int, k)),
    {
        let mut flags: Vec<bool> = Vec::new();
        while flags.len() < MAX_ARITY
            invariant flags@.len() <= MAX_ARITY, forall|k: int| 0 <= k < flags@.len() ==> !#[trigger] flags@[k],
            decreases MAX_ARITY - flags@.len(),
        { flags.push(false); }
        let ghost fields = self.constants.registry.fields();
        let mut i = 0;
        while i < self.flats.len()
            invariant i <= self.flats@.len(), flags@.len() == MAX_ARITY, self.wf(),
                forall|k: int| 0 <= k < MAX_ARITY ==> (#[trigger] flags@[k] <==> flats_gt(self.flats@, i as int, k)),
            decreases self.flats@.len() - i,
        {
            let ghost prior = flags@;
            let tests = &self.flats[i].source.tests;
            proof {
                let r = self.rules@[i as int];
                assert(stored_rule_wf(self.constants, self.universes, r));
                assert(self.flats@[i as int] == r.flat@);
            }
            let mut t = 0;
            while t < tests.len()
                invariant t <= tests@.len(), flags@.len() == MAX_ARITY, i < self.flats@.len(), self.wf(),
                    tests@ == self.flats@[i as int].source.tests@,
                    fl::flattened(self.rules@[i as int].original@, self.flats@[i as int], self.constants.registry.fields()),
                    forall|k: int| 0 <= k < MAX_ARITY ==> (#[trigger] flags@[k] <==> prior[k] || flat_gt(self.flats@[i as int], t as int, k)),
                decreases tests@.len() - t,
            {
                if let FlatTest::Gt { field, .. } = &tests[t] {
                    proof {
                        assert(fl::flat_test_within(tests@[t as int], self.rules@[i as int].original@.tail@, self.constants.registry.fields()));
                        assert(registry_wf(self.constants.registry.fields(), MAX_ARITY as nat));
                    }
                    let k = field.index();
                    flags[k] = true;
                }
                proof {
                    assert forall|k: int| 0 <= k < MAX_ARITY implies (#[trigger] flags@[k] <==> prior[k] || flat_gt(self.flats@[i as int], t + 1, k)) by {
                        if flat_gt(self.flats@[i as int], t + 1, k) && !flat_gt(self.flats@[i as int], t as int, k) {
                            let u = choose|u: int| 0 <= u < t + 1 && u < self.flats@[i as int].source.tests@.len() && #[trigger] gt_field(self.flats@[i as int].source.tests@[u]) == Some(k);
                            assert(u == t);
                        }
                        if gt_field(tests@[t as int]) == Some(k) { assert(flat_gt(self.flats@[i as int], t + 1, k)); }
                        if flat_gt(self.flats@[i as int], t as int, k) {
                            let u = choose|u: int| 0 <= u < t && u < self.flats@[i as int].source.tests@.len() && #[trigger] gt_field(self.flats@[i as int].source.tests@[u]) == Some(k);
                            assert(0 <= u < t + 1 && gt_field(self.flats@[i as int].source.tests@[u]) == Some(k));
                        }
                    }
                }
                t += 1;
            }
            proof {
                assert forall|k: int| 0 <= k < MAX_ARITY implies (#[trigger] flags@[k] <==> flats_gt(self.flats@, i + 1, k)) by {
                    let n = self.flats@[i as int].source.tests@.len() as int;
                    if flats_gt(self.flats@, i + 1, k) {
                        let j = choose|j: int| 0 <= j < i + 1 && #[trigger] flat_gt(self.flats@[j], self.flats@[j].source.tests@.len() as int, k);
                        if j < i { assert(flats_gt(self.flats@, i as int, k)); }
                    }
                    if flat_gt(self.flats@[i as int], n, k) { assert(flats_gt(self.flats@, i + 1, k)); }
                    if flats_gt(self.flats@, i as int, k) {
                        let j = choose|j: int| 0 <= j < i && #[trigger] flat_gt(self.flats@[j], self.flats@[j].source.tests@.len() as int, k);
                        assert(0 <= j < i + 1);
                    }
                }
            }
            i += 1;
        }
        proof { lemma_order_flags(*self, flags@); }
        flags
    }
}

/// `>` nodes of the stored flats are exactly the registered coordinates of the policy's `>` fields.
proof fn lemma_order_flags(a: PolicyAnalyzer, flags: Seq<bool>)
    requires a.wf(), flags.len() == MAX_ARITY,
        forall|k: int| 0 <= k < MAX_ARITY ==> (#[trigger] flags[k] <==> flats_gt(a.flats@, a.flats@.len() as int, k)),
    ensures flags_of(a, flags, spec::policy_orders(a@.rules)),
{
    let fields = a.constants.registry.fields();
    let rules = a@.rules;
    let fs = spec::policy_orders(rules);
    let n = a.flats@.len() as int;
    assert(registry_wf(fields, MAX_ARITY as nat));
    // A `>` node names an Int-typed field of the policy's orders.
    assert forall|i: int, t: int| 0 <= i < n && 0 <= t < a.flats@[i].source.tests@.len()
        implies (#[trigger] gt_field(a.flats@[i].source.tests@[t]) matches Some(k)
            ==> k < fields.len() && fs.contains(fields[k].0) && fields[k].1 == Some(Ty::Int)) by {
        if gt_field(a.flats@[i].source.tests@[t]) is Some {
        let k = gt_field(a.flats@[i].source.tests@[t])->Some_0;
        let r = a.rules@[i];
        assert(stored_rule_wf(a.constants, a.universes, r));
        assert(a.flats@[i] == r.flat@);
        let flat = r.flat@;
        assert(fl::flat_test_within(flat.source.tests@[t], r.original@.tail@, fields));
        let f = fields[k].0;
        assert(rules[i] == r.original@@);
        assert(rule_orders(rules[i]).contains(f));
        lemma_policy_orders(rules, f);
        junco_core::verify::flatten::lemma_order_node(flat.source.tests@, flat.source.regexes@, flat.source.root as nat,
            r.original@.tail@, r.original@.head@, fields, f);
        let u = choose|u: int| 0 <= u < flat.source.tests@.len() && match #[trigger] flat.source.tests@[u] {
            FlatTest::Gt { field, .. } => junco_core::compile::field_at_coord(fields, field, f) && fields[field.0 as int].1 == Some(Ty::Int),
            _ => false,
        };
        if let FlatTest::Gt { field, .. } = flat.source.tests@[u] {
            if field.0 as int != k { assert(fields[field.0 as int].0 == fields[k].0); }
        }
        }
    }
    assert forall|k: int| 0 <= k < MAX_ARITY implies (#[trigger] flags[k] <==> k < fields.len() && fs.contains(fields[k].0)) by {
        if flags[k] {
            let i = choose|i: int| 0 <= i < n && #[trigger] flat_gt(a.flats@[i], a.flats@[i].source.tests@.len() as int, k);
            let t = choose|t: int| 0 <= t < a.flats@[i].source.tests@.len() && t < a.flats@[i].source.tests@.len()
                && #[trigger] gt_field(a.flats@[i].source.tests@[t]) == Some(k);
        }
        if k < fields.len() && fs.contains(fields[k].0) {
            let f = fields[k].0;
            lemma_policy_orders(rules, f);
            let i = choose|i: int| 0 <= i < rules.len() && #[trigger] rule_orders(rules[i]).contains(f);
            let r = a.rules@[i];
            assert(stored_rule_wf(a.constants, a.universes, r));
            assert(a.flats@[i] == r.flat@);
            let flat = r.flat@;
            assert(rules[i] == r.original@@);
            junco_core::verify::flatten::lemma_order_node(flat.source.tests@, flat.source.regexes@, flat.source.root as nat,
                r.original@.tail@, r.original@.head@, fields, f);
            let u = choose|u: int| 0 <= u < flat.source.tests@.len() && match #[trigger] flat.source.tests@[u] {
                FlatTest::Gt { field, .. } => junco_core::compile::field_at_coord(fields, field, f) && fields[field.0 as int].1 == Some(Ty::Int),
                _ => false,
            };
            if let FlatTest::Gt { field, .. } = flat.source.tests@[u] {
                if field.0 as int != k { assert(fields[field.0 as int].0 == fields[k].0); }
                assert(gt_field(flat.source.tests@[u]) == Some(k));
                assert(flat_gt(a.flats@[i], a.flats@[i].source.tests@.len() as int, k));
            }
        }
    }
    assert forall|k: int| 0 <= k < MAX_ARITY && #[trigger] flags[k] implies fields[k].1 == Some(Ty::Int) by {
        let i = choose|i: int| 0 <= i < n && #[trigger] flat_gt(a.flats@[i], a.flats@[i].source.tests@.len() as int, k);
        let t = choose|t: int| 0 <= t < a.flats@[i].source.tests@.len() && t < a.flats@[i].source.tests@.len()
            && #[trigger] gt_field(a.flats@[i].source.tests@[t]) == Some(k);
    }
    assert forall|f: FieldView| #[trigger] fs.contains(f) implies registry_names(fields).contains(f) by {
        lemma_policy_orders(rules, f);
        let i = choose|i: int| 0 <= i < rules.len() && #[trigger] rule_orders(rules[i]).contains(f);
        let r = a.rules@[i];
        assert(stored_rule_wf(a.constants, a.universes, r));
        let flat = r.flat@;
        assert(rules[i] == r.original@@);
        junco_core::verify::flatten::lemma_order_node(flat.source.tests@, flat.source.regexes@, flat.source.root as nat,
            r.original@.tail@, r.original@.head@, fields, f);
        let u = choose|u: int| 0 <= u < flat.source.tests@.len() && match #[trigger] flat.source.tests@[u] {
            FlatTest::Gt { field, .. } => junco_core::compile::field_at_coord(fields, field, f) && fields[field.0 as int].1 == Some(Ty::Int),
            _ => false,
        };
        if let FlatTest::Gt { field, .. } = flat.source.tests@[u] { lemma_registry_at(fields, MAX_ARITY as nat, field.0 as int); }
    }
}

/// Every constant of a lowered source is interned at its component.
proof fn lemma_source_present(c: Constants, src: FlatPair<Value>, p: FlatPair<u64>)
    requires book_wf(c), enc::lowering(src, p, views::constant_book(c), rl::value_equality()),
    ensures forall|f: Component, v: Value| #[trigger] enc::source_constant(src, f, v) ==> has_at(c, f.0 as int, v@),
{
    assert forall|f: Component, v: Value| #[trigger] enc::source_constant(src, f, v) implies has_at(c, f.0 as int, v@) by {
        let book = views::constant_book(c);
        crate::verify::registration::lemma_lowered_literal(src, p, book, f, v);
        let code = choose|code: u64| #[trigger] enc::encoded(book, rl::value_equality(), f, v, code);
        let k = f.0 as int;
        let i = choose|i: int| 0 <= i < book[k].len() && book[k][i].1 == code && rl::value_equality()(f, v, book[k][i].0);
        lemma_field_entry_source(c.values@, Component(k as u8), i);
        let j = choose|j: int| 0 <= j < c.values@.len() && #[trigger] c.values@[j] == (Component(k as u8), field_entries(c.values@, Component(k as u8))[i].0)
            && field_entries(c.values@, Component(k as u8))[i].1 == (j + 1) as u64;
        assert(c.values@[j].0.0 == k && c.values@[j].1@ == v@);
    }
}

/// Lowering a source whose constants are all interned adds no entry.
proof fn lemma_no_growth(a: Constants, b: Constants, src: FlatPair<Value>)
    requires book_wf(a), book_wf(b), constants_frame(a, b),
        enc::grows_by(views::constant_book(a), views::constant_book(b), enc::source_constants(src)),
        forall|f: Component, v: Value| #[trigger] enc::source_constant(src, f, v) ==> has_at(a, f.0 as int, v@),
    ensures b.values@ == a.values@,
{
    if b.values@.len() > a.values@.len() {
        let j = a.values@.len() as int;
        let f = b.values@[j].0; let x = b.values@[j].1;
        let k = f.0 as int;
        lemma_field_book(b, f, (j + 1) as nat);
        let bk = views::constant_book(b)[k];
        let i = bk.index_of((x, (j + 1) as u64));
        assert(views::constant_book(b)[k][i] == (x, (j + 1) as u64));
        assert(enc::field_at(k) == f);
        let ak = views::constant_book(a)[k];
        let m = if exists|jj: int| 0 <= jj < ak.len() && (#[trigger] ak[jj]).0 == x {
            let jj = choose|jj: int| 0 <= jj < ak.len() && (#[trigger] ak[jj]).0 == x;
            lemma_field_entry_source(a.values@, Component(k as u8), jj);
            choose|m: int| 0 <= m < a.values@.len() && #[trigger] a.values@[m] == (Component(k as u8), field_entries(a.values@, Component(k as u8))[jj].0)
                && field_entries(a.values@, Component(k as u8))[jj].1 == (m + 1) as u64
        } else {
            assert(enc::source_constant(src, f, x));
            choose|m: int| 0 <= m < a.values@.len() && (#[trigger] a.values@[m]).0.0 == k && a.values@[m].1@ == x@
        };
        assert(b.values@[m] == a.values@[m]);
        assert(b.values@[m].0 == b.values@[j].0);
        assert(b.values@[m].1@ != b.values@[j].1@);
    }
    assert(b.values@ =~= a.values@);
}

/// A `>` node of a lowered pair is one of its source.
proof fn lemma_gt_source(src: FlatPair<Value>, p: FlatPair<u64>, t: int)
    requires enc::topology(src, p), 0 <= t < p.tests@.len(),
    ensures gt_field(p.tests@[t]) == gt_field(src.tests@[t]),
{
    assert(enc::test_shape(src.tests@[t], p.tests@[t]));
}

impl PolicyAnalyzer {
    /// The analyzer the equality engine searches for this policy's `>` fields; `None` when no rule compares with `>`.
    pub(crate) fn ordered(&self) -> (result: Result<Option<PolicyAnalyzer>, HistoryError>)
        requires self.wf(),
        ensures match result {
            Ok(None) => spec::policy_orders(self@.rules) =~= Set::<FieldView>::empty() && stored_ordered(*self),
            Ok(Some(s)) => analyzer_state_wf(s) && s@ == spec::ordered_view(self@, spec::policy_orders(self@.rules))
                && stored_ordered(s) && s.owner == self.owner,
            Err(e) => sem::resource_error(e),
        },
    {
        let ghost fs = spec::policy_orders(self@.rules);
        let ghost a = *self;
        let flags = self.order_flags();
        let mut any = false;
        let mut k = 0;
        while k < MAX_ARITY
            invariant k <= MAX_ARITY, flags@.len() == MAX_ARITY,
                any == exists|m: int| 0 <= m < k && #[trigger] flags@[m],
            decreases MAX_ARITY - k,
        {
            if flags[k] { any = true; }
            k += 1;
        }
        if !any {
            proof { lemma_unordered(a, flags@); }
            return Ok(None);
        }
        #[cfg(verus_keep_ghost)]
        let shadow = self.shadow(&flags, Ghost(fs));
        #[cfg(not(verus_keep_ghost))]
        let shadow = self.shadow(&flags);
        let mut s = shadow?;
        let ghost s0 = s;
        let mut i = 0;
        while i < self.rules.len()
            invariant i <= self.rules@.len(), self.wf(), *self == a, flags_of(a, flags@, fs),
                forall|k: int| 0 <= k < MAX_ARITY ==> (#[trigger] flags@[k] <==> flats_gt(a.flats@, a.flats@.len() as int, k)),
                shadow_wf(a, s0, flags@, fs),
                analyzer_state_wf(s), s.rules@.len() == i, s.flats@.len() == 0, s.owner == a.owner,
                s.constants.values@ == s0.constants.values@, s.constants.registry == s0.constants.registry,
                s.universes == s0.universes, s.declared == s0.declared,
                forall|j: int| 0 <= j < i ==> (#[trigger] s.rules@[j]).original == a.rules@[j].original && pair_ordered(s, s.rules@[j].numeric),
            decreases self.rules@.len() - i,
        {
            let ghost before = s;
            let ghost r = a.rules@[i as int];
            proof {
                assert(stored_rule_wf(a.constants, a.universes, r));
                assert(a.flats@[i as int] == r.flat@);
                lemma_source_present(a.constants, r.flat@.source, r.numeric);
                assert forall|f: Component, v: Value| #[trigger] enc::source_constant(r.flat@.source, f, v) implies has_at(s.constants, f.0 as int, v@) by {
                    assert(has_at(a.constants, f.0 as int, v@));
                    assert(has_at(s0.constants, f.0 as int, v@));
                }
            }
            let lowered = s.lower_stage(&self.flats[i], Ghost(r.original@));
            let numeric = lowered?;
            proof {
                lemma_no_growth(before.constants, s.constants, r.flat@.source);
                assert(enc::topology(r.flat@.source, numeric));
            }
            let constraint = Constraint::head(&numeric.head, &s.universes);
            proof { if let Some(g) = &constraint { lemma_head_payload(s.constants, numeric.head@, *g); } }
            let ghost staged = s;
            s.rules.push(StoredRule {
                #[cfg(verus_keep_ghost)] original: Ghost(r.original@),
                #[cfg(verus_keep_ghost)] flat: Ghost(r.flat@),
                numeric, constraint, mode: self.rules[i].mode,
            });
            proof {
                assert forall|j: int| 0 <= j < s.rules@.len() implies stored_rule_wf(s.constants, s.universes, #[trigger] s.rules@[j]) by {
                    if j < staged.rules@.len() { assert(stored_rule_wf(staged.constants, staged.universes, staged.rules@[j])); }
                }
                assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] s.rules@[j]).original == a.rules@[j].original && pair_ordered(s, s.rules@[j].numeric) by {
                    let p = s.rules@[j].numeric;
                    if j < i {
                        assert(s.rules@[j] == before.rules@[j]);
                        assert(pair_ordered(before, p));
                        assert forall|t: int| 0 <= t < p.tests@.len() implies (#[trigger] p.tests@[t] matches FlatTest::Gt { field, .. } ==>
                            field.0 < s.universes@.len() && s.universes[field.0 as int] is Some && ascending_at(s.constants, field.0 as int)) by {
                            if let FlatTest::Gt { field, .. } = p.tests@[t] { assert(ascending_at(before.constants, field.0 as int)); }
                        }
                    } else {
                        assert forall|t: int| 0 <= t < p.tests@.len() implies (#[trigger] p.tests@[t] matches FlatTest::Gt { field, .. } ==>
                            field.0 < s.universes@.len() && s.universes[field.0 as int] is Some && ascending_at(s.constants, field.0 as int)) by {
                            if let FlatTest::Gt { field, .. } = p.tests@[t] {
                                lemma_gt_source(r.flat@.source, p, t);
                                let k = field.0 as int;
                                assert(gt_field(a.flats@[j].source.tests@[t]) == Some(k));
                                assert(flat_gt(a.flats@[j], a.flats@[j].source.tests@.len() as int, k));
                                assert(fl::flat_test_within(r.flat@.source.tests@[t], r.original@.tail@, a.constants.registry.fields()));
                                assert(registry_wf(a.constants.registry.fields(), MAX_ARITY as nat));
                                assert(flags@[k]);
                                assert(ascending_at(s0.constants, k));
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        proof {
            assert(s@.rules =~= a@.rules) by {
                assert forall|j: int| 0 <= j < s.rules@.len() implies s@.rules[j] == a@.rules[j] by {
                    assert(s.rules@[j].original == a.rules@[j].original);
                }
            }
            assert(known_values(s.constants) =~= known_values(s0.constants));
            assert(stored_ordered(s));
        }
        Ok(Some(s))
    }
}

/// Without a `>` node, the policy orders no field and no stored pair has a `>` node.
proof fn lemma_unordered(a: PolicyAnalyzer, flags: Seq<bool>)
    requires a.wf(), flags_of(a, flags, spec::policy_orders(a@.rules)),
        forall|k: int| 0 <= k < MAX_ARITY ==> (#[trigger] flags[k] <==> flats_gt(a.flats@, a.flats@.len() as int, k)),
        !exists|m: int| 0 <= m < MAX_ARITY && #[trigger] flags[m],
    ensures spec::policy_orders(a@.rules) =~= Set::<FieldView>::empty(), stored_ordered(a),
{
    let fields = a.constants.registry.fields();
    let fs = spec::policy_orders(a@.rules);
    assert forall|f: FieldView| !fs.contains(f) by {
        if fs.contains(f) {
            lemma_registry_named(fields, f);
            let k = choose|k: int| 0 <= k < fields.len() && (#[trigger] fields[k]).0 == f;
            assert(registry_wf(fields, MAX_ARITY as nat));
            assert(flags[k]);
        }
    }
    assert forall|j: int| 0 <= j < a.rules@.len() implies pair_ordered(a, #[trigger] a.rules@[j].numeric) by {
        let r = a.rules@[j];
        assert(stored_rule_wf(a.constants, a.universes, r));
        assert(a.flats@[j] == r.flat@);
        let p = r.numeric;
        assert forall|t: int| 0 <= t < p.tests@.len() implies !(#[trigger] p.tests@[t] is Gt) by {
            if let FlatTest::Gt { field, .. } = p.tests@[t] {
                lemma_gt_source(r.flat@.source, p, t);
                let k = field.0 as int;
                assert(gt_field(a.flats@[j].source.tests@[t]) == Some(k));
                assert(fl::flat_test_within(r.flat@.source.tests@[t], r.original@.tail@, fields));
                assert(registry_wf(fields, MAX_ARITY as nat));
                assert(flat_gt(a.flats@[j], a.flats@[j].source.tests@.len() as int, k));
                assert(flags[k]);
            }
        }
    }
}

/// The constants of stored rules are known.
pub(crate) proof fn lemma_rules_known(a: PolicyAnalyzer, fs: Set<FieldView>, rules: Seq<RuleView>)
    requires analyzer_state_wf(a), forall|i: int| 0 <= i < rules.len() ==> a@.rules.contains(#[trigger] rules[i]),
    ensures constants_known(a@.known, fs, rules),
{
    assert forall|i: int, j: int| 0 <= i < rules.len() && 0 <= j < rule_constants(rules[i]).len()
        && fs.contains(#[trigger] rule_constants(rules[i])[j].0)
        implies a@.known[rule_constants(rules[i])[j].0].contains(rule_constants(rules[i])[j].1) by {
        assert(a@.rules.contains(rules[i]));
        let n = choose|n: int| 0 <= n < a@.rules.len() && a@.rules[n] == rules[i];
        let r = a.rules@[n];
        assert(stored_rule_wf(a.constants, a.universes, r));
        let row = rule_constants(rules[i])[j];
        assert(rule_constants(r.original@@).contains(row));
        crate::verify::registration::lemma_stored_known(a.constants, r.original@, r.flat@, r.numeric, row.0, row.1);
    }
}

/// The fields the policy compares with `>` are registered with type `Int`.
pub(crate) proof fn lemma_policy_ints(a: PolicyAnalyzer)
    requires analyzer_state_wf(a),
    ensures forall|f: FieldView| #[trigger] spec::policy_orders(a@.rules).contains(f) ==> exists|i: int|
        0 <= i < a.constants.registry.fields().len() && (#[trigger] a.constants.registry.fields()[i]).0 == f
        && a.constants.registry.fields()[i].1 == Some(Ty::Int),
{
    let fields = a.constants.registry.fields();
    let rules = a@.rules;
    assert forall|f: FieldView| #[trigger] spec::policy_orders(rules).contains(f) implies exists|i: int|
        0 <= i < fields.len() && (#[trigger] fields[i]).0 == f && fields[i].1 == Some(Ty::Int) by {
        lemma_policy_orders(rules, f);
        let i = choose|i: int| 0 <= i < rules.len() && #[trigger] rule_orders(rules[i]).contains(f);
        let r = a.rules@[i];
        assert(stored_rule_wf(a.constants, a.universes, r));
        let flat = r.flat@;
        assert(rules[i] == r.original@@);
        junco_core::verify::flatten::lemma_order_node(flat.source.tests@, flat.source.regexes@, flat.source.root as nat,
            r.original@.tail@, r.original@.head@, fields, f);
        let u = choose|u: int| 0 <= u < flat.source.tests@.len() && match #[trigger] flat.source.tests@[u] {
            FlatTest::Gt { field, .. } => junco_core::compile::field_at_coord(fields, field, f) && fields[field.0 as int].1 == Some(Ty::Int),
            _ => false,
        };
        if let FlatTest::Gt { field, .. } = flat.source.tests@[u] { assert(fields[field.0 as int].0 == f); }
    }
}

/// Registered `Int` fields are known and their declared domains hold integers.
pub(crate) proof fn lemma_domains_int(a: PolicyAnalyzer, fs: Set<FieldView>)
    requires analyzer_state_wf(a), forall|f: FieldView| #[trigger] fs.contains(f) ==> exists|i: int|
        0 <= i < a.constants.registry.fields().len() && (#[trigger] a.constants.registry.fields()[i]).0 == f
        && a.constants.registry.fields()[i].1 == Some(Ty::Int),
    ensures fs.subset_of(a@.known.dom()),
        forall|k: FieldView| #[trigger] fs.contains(k) ==> (domain_at(a@.domains, k) matches Some(vs)
            ==> forall|v: ValueView| #[trigger] vs.contains(v) ==> v is Int),
{
    let fields = a.constants.registry.fields();
    assert forall|k: FieldView| #[trigger] fs.contains(k) implies a@.known.contains_key(k) && (domain_at(a@.domains, k) matches Some(vs)
        ==> forall|v: ValueView| #[trigger] vs.contains(v) ==> v is Int) by {
        let i = choose|i: int| 0 <= i < fields.len() && (#[trigger] fields[i]).0 == k && fields[i].1 == Some(Ty::Int);
        lemma_registry_at(fields, MAX_ARITY as nat, i);
        assert(domain_at(a@.domains, k) == selected_values(a.constants, a.universes[i]));
        if let Some(ids) = a.universes[i] {
            assert forall|v: ValueView| #[trigger] selected_values(a.constants, a.universes[i]).unwrap().contains(v) implies v is Int by {
                let x = choose|x: u32| (*ids)@.to_set().contains(x) && a.constants.values@[x as int - 1].1@ == v;
                let n = (*ids)@.index_of(x);
                assert(a.constants.values@[x as int - 1].0 == enc::field_at(i));
                assert(tagged(a.constants, a.constants.values@[x as int - 1].0, a.constants.values@[x as int - 1].1));
            }
        }
    }
}

/// Facts every ordered verdict needs about the transfer back to integer inputs.
proof fn lemma_transfer(a: PolicyAnalyzer, o: AnalyzerView)
    requires a.wf(), o == spec::ordered_view(a@, spec::policy_orders(a@.rules)),
    ensures o.rules == a@.rules,
        o.domains == junco_core::spec::questions::ordered_domains(a@.domains, a@.known, spec::policy_orders(a@.rules)),
        spec::policy_orders(a@.rules).subset_of(a@.known.dom()),
        forall|k: FieldView| #[trigger] spec::policy_orders(a@.rules).contains(k) ==> (domain_at(a@.domains, k) matches Some(vs)
            ==> forall|v: ValueView| #[trigger] vs.contains(v) ==> v is Int),
{
    lemma_policy_ints(a);
    lemma_domains_int(a, spec::policy_orders(a@.rules));
}

/// Every id in range names a stored rule.
proof fn lemma_ids_rules(a: AnalyzerView, ids: Seq<nat>)
    requires forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] < a.rules.len(),
    ensures forall|i: int| 0 <= i < spec::rules_of(a, ids).len() ==> a.rules.contains(#[trigger] spec::rules_of(a, ids)[i]),
{
    assert forall|i: int| 0 <= i < spec::rules_of(a, ids).len() implies a.rules.contains(#[trigger] spec::rules_of(a, ids)[i]) by {
        assert(spec::rules_of(a, ids)[i] == a.rules[ids[i] as int]);
    }
}

pub(crate) proof fn lemma_covered_verdict(a: PolicyAnalyzer, o: AnalyzerView, rule: nat, by: Seq<nat>, v: InclusionView)
    requires a.wf(), o == spec::ordered_view(a@, spec::policy_orders(a@.rules)), spec::covered_spec(o, rule, by, v),
        rule < a@.rules.len(), forall|i: int| 0 <= i < by.len() ==> #[trigger] by[i] < a@.rules.len(),
    ensures spec::covered_verdict(a@, rule, by, v),
{
    let fs = spec::policy_orders(a@.rules); let d = a@.domains; let known = a@.known;
    lemma_transfer(a, o);
    let p = spec::rules_of(a@, by); let r = a@.rules[rule as int];
    assert(spec::rules_of(o, by) == p);
    match v {
        InclusionView::Holds => {
            lemma_ids_rules(a@, by);
            assert forall|i: int| 0 <= i < p.push(r).len() implies a@.rules.contains(#[trigger] p.push(r)[i]) by {
                if i < p.len() { assert(p.push(r)[i] == p[i]); }
            }
            lemma_rules_known(a, fs, p.push(r));
            lemma_covers_typed(d, known, fs, p, r);
        },
        InclusionView::Counterexample(cex) => {
            if cex_has_instance(o.domains, o.known, cex) {
                assert(!covers(o.domains, p, r));
                let (c, h) = choose|c: RecordView, h: Seq<RecordView>| in_domains(o.domains, c, h)
                    && #[trigger] rule_violated_view(r, c, h) && !denies_view(p, c, h);
                lemma_ordered_instance(d, known, fs, c, h);
                assert(!covers_typed(fs, d, p, r));
            }
        },
        InclusionView::Exhausted => {},
    }
}

pub(crate) proof fn lemma_redundant_verdict(a: PolicyAnalyzer, o: AnalyzerView, rule: nat, policy: Seq<nat>, v: InclusionView)
    requires a.wf(), o == spec::ordered_view(a@, spec::policy_orders(a@.rules)), spec::redundant_spec(o, rule, policy, v),
        rule < a@.rules.len(), forall|i: int| 0 <= i < policy.len() ==> #[trigger] policy[i] < a@.rules.len(),
    ensures spec::redundant_verdict(a@, rule, policy, v),
{
    let fs = spec::policy_orders(a@.rules); let d = a@.domains; let known = a@.known;
    lemma_transfer(a, o);
    let rest = spec::without_rule(policy, rule);
    assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] < a@.rules.len() by {
        assert(rest.contains(rest[i]));
        crate::verify::policy_removal::lemma_without_rule_contains(policy, rule, rest[i]);
    }
    lemma_covered_verdict(a, o, rule, rest, v);
    let pp = spec::rules_of(a@, policy); let qq = spec::rules_of(a@, rest);
    assert(spec::rules_of(o, policy) == pp && spec::rules_of(o, rest) == qq);
    match v {
        InclusionView::Holds => {
            lemma_ids_rules(a@, policy); lemma_ids_rules(a@, rest);
            assert forall|i: int| 0 <= i < (pp + qq).len() implies a@.rules.contains(#[trigger] (pp + qq)[i]) by {
                if i < pp.len() { assert((pp + qq)[i] == pp[i]); } else { assert((pp + qq)[i] == qq[i - pp.len()]); }
            }
            lemma_rules_known(a, fs, pp + qq);
            lemma_denials_typed(d, known, fs, pp, qq);
        },
        InclusionView::Counterexample(cex) => {
            if policy.contains(rule) && cex_has_instance(o.domains, o.known, cex) {
                assert(!spec::removal_preserves_decisions(o, rule, policy));
                let (c, h) = choose|c: RecordView, h: Seq<RecordView>| in_domains(o.domains, c, h)
                    && #[trigger] denies_view(pp, c, h) != denies_view(qq, c, h);
                lemma_ordered_instance(d, known, fs, c, h);
                assert(!spec::removal_preserves_decisions_typed(fs, a@, rule, policy));
            }
        },
        InclusionView::Exhausted => {},
    }
}

pub(crate) proof fn lemma_strict_verdict(a: PolicyAnalyzer, o: AnalyzerView, p: Seq<nat>, q: Seq<nat>, v: InclusionView)
    requires a.wf(), o == spec::ordered_view(a@, spec::policy_orders(a@.rules)), spec::at_least_as_strict_spec(o, p, q, v),
        forall|i: int| 0 <= i < p.len() ==> #[trigger] p[i] < a@.rules.len(),
        forall|i: int| 0 <= i < q.len() ==> #[trigger] q[i] < a@.rules.len(),
    ensures spec::at_least_as_strict_verdict(a@, p, q, v),
{
    let fs = spec::policy_orders(a@.rules); let d = a@.domains; let known = a@.known;
    lemma_transfer(a, o);
    let pp = spec::rules_of(a@, p); let qq = spec::rules_of(a@, q);
    assert(spec::rules_of(o, p) == pp && spec::rules_of(o, q) == qq);
    match v {
        InclusionView::Holds => {
            lemma_ids_rules(a@, p); lemma_ids_rules(a@, q);
            assert forall|i: int| 0 <= i < (pp + qq).len() implies a@.rules.contains(#[trigger] (pp + qq)[i]) by {
                if i < pp.len() { assert((pp + qq)[i] == pp[i]); } else { assert((pp + qq)[i] == qq[i - pp.len()]); }
            }
            lemma_rules_known(a, fs, pp + qq);
            lemma_refines_typed(d, known, fs, pp, qq);
        },
        InclusionView::Counterexample(cex) => {
            if cex_has_instance(o.domains, o.known, cex) {
                assert(!refines(o.domains, pp, qq));
                let (c, h) = choose|c: RecordView, h: Seq<RecordView>| in_domains(o.domains, c, h)
                    && !denies_view(pp, c, h) && #[trigger] denies_view(qq, c, h);
                lemma_ordered_instance(d, known, fs, c, h);
                assert(!refines_typed(fs, d, pp, qq));
            }
        },
        InclusionView::Exhausted => {},
    }
}

/// With no `>`-compared field the ordered view and the typed questions are the plain ones.
pub(crate) proof fn lemma_unordered_view(a: PolicyAnalyzer, fs: Set<FieldView>)
    requires analyzer_state_wf(a), fs =~= Set::<FieldView>::empty(),
    ensures spec::ordered_view(a@, fs) == a@,
        forall|p: Seq<RuleView>, rule: RuleView| #[trigger] covers_typed(fs, a@.domains, p, rule) == covers(a@.domains, p, rule),
        forall|p: Seq<RuleView>, q: Seq<RuleView>| #[trigger] refines_typed(fs, a@.domains, p, q) == refines(a@.domains, p, q),
        forall|head: HeadView, left: RegexView, right: RegexView| #[trigger] tails_included_typed(fs, a@.domains, head, left, right)
            == tails_included(a@.domains, head, left, right),
        forall|rule: nat, policy: Seq<nat>| #[trigger] spec::removal_preserves_decisions_typed(fs, a@, rule, policy)
            == spec::removal_preserves_decisions(a@, rule, policy),
{
    assert(fs == Set::<FieldView>::empty());
    assert(a@.domains.dom().subset_of(a@.known.dom()));
    junco_core::spec::questions::lemma_unordered(a@.domains, a@.known);
    assert(spec::ordered_view(a@, fs) =~= a@);
    assert forall|c: RecordView, h: Seq<RecordView>| #[trigger] inputs_int(fs, c, h) by {}
}

/// The fields a pair of tails compares with `>` are the orders of the two rules holding them.
pub(crate) proof fn lemma_tail_orders(head: HeadView, left: RegexView, right: RegexView)
    ensures spec::policy_orders(seq![RuleView { mode: RuleMode::Forbid, head, tail: left },
        RuleView { mode: RuleMode::Forbid, head, tail: right }]) == spec::tail_orders(left, right),
{
    let rules = seq![RuleView { mode: RuleMode::Forbid, head, tail: left }, RuleView { mode: RuleMode::Forbid, head, tail: right }];
    assert forall|f: FieldView| spec::policy_orders(rules).contains(f) == spec::tail_orders(left, right).contains(f) by {
        lemma_policy_orders(rules, f);
        if rule_orders(rules[0]).contains(f) {}
        if rule_orders(rules[1]).contains(f) {}
    }
    assert(spec::policy_orders(rules) =~= spec::tail_orders(left, right));
}

/// Tail inclusion decided on the ordered view of an analyzer storing the two tails as rules.
pub(crate) proof fn lemma_tail_verdict(t: PolicyAnalyzer, a: AnalyzerView, o: AnalyzerView,
    head: HeadView, left: RegexView, right: RegexView, v: InclusionView)
    requires t.wf(), t@.rules == seq![RuleView { mode: RuleMode::Forbid, head, tail: left },
            RuleView { mode: RuleMode::Forbid, head, tail: right }],
        a.domains == t@.domains, a.known == t@.known,
        o.domains == spec::ordered_view(t@, spec::policy_orders(t@.rules)).domains,
        o.known == spec::ordered_view(t@, spec::policy_orders(t@.rules)).known,
        spec::tail_included_spec(o, head, left, right, v),
    ensures spec::tail_included_verdict(a, head, left, right, v),
{
    let fs = spec::tail_orders(left, right); let d = a.domains; let known = a.known;
    lemma_tail_orders(head, left, right);
    lemma_transfer(t, spec::ordered_view(t@, fs));
    let oa = spec::ordered_view(a, fs);
    assert(oa.domains == o.domains && oa.known == o.known);
    assert(spec::tail_included_spec(oa, head, left, right, v) == spec::tail_included_spec(o, head, left, right, v));
    match v {
        InclusionView::Holds => {
            lemma_rules_known(t, fs, t@.rules);
            lemma_tails_typed(d, known, fs, head, left, right);
        },
        InclusionView::Counterexample(cex) => {
            if cex_has_instance(o.domains, o.known, cex) {
                assert(!tails_included(o.domains, head, left, right));
                let (c, h) = choose|c: RecordView, h: Seq<RecordView>| in_domains(o.domains, c, h)
                    && head_matches(head, c) && #[trigger] lang(left, head, c, h) && !lang(right, head, c, h);
                lemma_ordered_instance(d, known, fs, c, h);
                assert(!tails_included_typed(fs, d, head, left, right));
            }
        },
        InclusionView::Exhausted => {},
    }
}

/// Ids valid in one analyzer stay valid in another with the same rule views.
pub(crate) proof fn lemma_same_rules(a: PolicyAnalyzer, b: PolicyAnalyzer, ids: Seq<RuleId>)
    requires a@.rules == b@.rules, valid_ids(a, ids),
    ensures valid_ids(b, ids), a.rules@.len() == b.rules@.len(),
        forall|i: int| 0 <= i < crate::spec::analyzer::ids_of(ids).len()
            ==> #[trigger] crate::spec::analyzer::ids_of(ids)[i] < a@.rules.len(),
{
    assert(a@.rules.len() == a.rules@.len() && b@.rules.len() == b.rules@.len());
}
} // verus!
