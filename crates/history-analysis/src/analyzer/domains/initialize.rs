use super::*;
#[cfg(verus_keep_ghost)]
use crate::spec::analyzer::{constructor_capacity, declared_sets, lemma_members, members};
use junco_core::FieldResolver;
#[cfg(verus_keep_ghost)]
use junco_core::compile::{lemma_registry_named, registry_names};
#[cfg(verus_keep_ghost)]
use junco_core::spec::questions::domain_at;
#[cfg(verus_keep_ghost)]
use junco_core::verify::encoding::field_at;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas,
    vstd::map::group_map_lemmas, vstd::std_specs::vec::group_vec_axioms,
    Seq::to_set_ensures};

// The ith code represents the ith distinct declaration, even after other fields grow.
spec fn row_link(c: Constants, f: Component, u: Option<Rc<Vec<u32>>>, es: Seq<(Value, ())>) -> bool {
    match u {
        None => false,
        Some(ids) => (*ids)@.no_duplicates() && (*ids)@.len() == es.len()
            && forall|i: int| 0 <= i < es.len() ==> stored_code(c,f,es[i].0,#[trigger] (*ids)@[i]),
    }
}

proof fn link_selected(c: Constants, f: Component, u: Option<Rc<Vec<u32>>>, es: Seq<(Value, ())>)
    requires row_link(c,f,u,es),
    ensures selected_values(c,u) == Some(vals(es).to_set()),
        u is Some && (*u.unwrap())@.no_duplicates(),
        forall|i: int| 0 <= i < (*u.unwrap())@.len() ==> 0 < (#[trigger] (*u.unwrap())@[i]) <= c.values@.len()
            && c.values@[(*u.unwrap())@[i] as int - 1].0 == f,
{
    let ids = (*u.unwrap())@;
    let decode = |id: u32| c.values@[id as int - 1].1@;
    assert forall|v: ValueView| ids.to_set().map(decode).contains(v) <==> vals(es).to_set().contains(v) by {
        ids.to_set().lemma_map_contains(decode,v);
        if ids.to_set().map(decode).contains(v) {
            let id = choose|id: u32| ids.to_set().contains(id) && decode(id) == v;
            let j = ids.lemma_contains_to_index(id);
            assert(vals(es)[j] == v);
        } else if vals(es).to_set().contains(v) {
            let j = vals(es).lemma_contains_to_index(v);
            assert(decode(ids[j]) == v);
            assert(ids.to_set().contains(ids[j]));
        }
    }
    assert(ids.to_set().map(decode) =~= vals(es).to_set());
}

// Two equal named members would have the same registered coordinate and value, which
// the interner never stores twice. Count the new member before assigning its u32 id.
proof fn room_for(c: Constants, all: Set<(FieldView,ValueView)>, f: Component, v: Value)
    requires constants_wf(c), f.0 < c.registry.fields().len(), all.len() <= u32::MAX,
        known_rows(c).to_set().subset_of(all), all.contains((c.registry.fields()[f.0 as int].0,v@)),
        forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0 == f ==> c.values@[j].1@ != v@,
    ensures c.values@.len() < u32::MAX,
{
    let fs = c.registry.fields(); let seen = known_rows(c); let new = (fs[f.0 as int].0,v@);
    assert forall|i: int, j: int| 0 <= i < j < seen.len() implies #[trigger] seen[i] != #[trigger] seen[j] by {
        let a = c.values@[i]; let b = c.values@[j];
        assert(tagged(c,a.0,a.1) && tagged(c,b.0,b.1));
        if seen[i] == seen[j] { assert(a.0 == b.0); }
    }
    assert(!seen.contains(new)) by {
        if seen.contains(new) {
            let i = seen.lemma_contains_to_index(new); let a = c.values@[i];
            assert(tagged(c,a.0,a.1)); assert(a.0 == f);
        }
    }
    let next = seen.to_set().insert(new);
    seen.unique_seq_to_set();
    vstd::set_lib::lemma_len_subset(next,all);
}

fn intern_domain(c: &mut Constants, f: Component, entries: &[(Value, ())],
    #[cfg(verus_keep_ghost)] Ghost(all): Ghost<Set<(FieldView,ValueView)>>) -> (out: Rc<Vec<u32>>)
    requires constants_wf(*old(c)), row_ok(entries@),
        tagged(*old(c),f,entries@[0].0),
        forall|j: int| 0 <= j < old(c).values@.len() ==> (#[trigger] old(c).values@[j]).0 != f,
        known_rows(*old(c)).to_set().subset_of(all), all.len() <= u32::MAX,
        forall|j: int| 0 <= j < entries@.len() ==> all.contains((old(c).registry.fields()[f.0 as int].0,(#[trigger] entries@[j]).0@)),
    ensures constants_wf(*final(c)), final(c).registry == old(c).registry,
        old(c).values@.is_prefix_of(final(c).values@), known_rows(*final(c)).to_set().subset_of(all),
        row_link(*final(c),f,Some(out),entries@),
{
    let mut ids = Vec::with_capacity(entries.len());
    let ghost start = c.values@.len();
    let mut i = 0;
    while i < entries.len()
        invariant i <= entries.len(), row_ok(entries@), constants_wf(*c), c.registry == old(c).registry,
            tagged(*c,f,entries@[0].0), known_rows(*c).to_set().subset_of(all), all.len() <= u32::MAX,
            forall|j: int| 0 <= j < entries@.len() ==> all.contains((c.registry.fields()[f.0 as int].0,(#[trigger] entries@[j]).0@)),
            old(c).values@.is_prefix_of(c.values@), c.values@.len() == start + i, ids.len() == i,
            start == old(c).values@.len(),
            forall|j: int| 0 <= j < start ==> (#[trigger] c.values@[j]).0 != f,
            forall|j: int| 0 <= j < i ==> (#[trigger] ids@[j]) as int == start + j + 1
                && stored_code(*c,f,entries@[j].0,ids@[j]),
        decreases entries.len() - i,
    {
        let v = &entries[i].0;
        let ghost prior = *c;
        proof {
            assert(vals(entries@)[i as int] == v@);
            assert(vals(entries@).to_set().contains(v@));
            assert(tagged(*c,f,*v));
            assert forall|j: int| 0 <= j < c.values@.len() && (#[trigger] c.values@[j]).0 == f implies c.values@[j].1@ != v@ by {
                if j >= start { let k = j-start; assert(ids@[k] as int == j+1); assert(vals(entries@)[k] != vals(entries@)[i as int]); }
            }
            room_for(*c,all,f,*v);
        }
        let id = c.try_intern(f,v).expect("distinct declared constants fit in u32");
        proof {
            assert(id as int > prior.values@.len()) by {
                if id as int <= prior.values@.len() { assert(c.values@[id as int-1] == prior.values@[id as int-1]); }
            }
            assert(known_rows(*c) =~= known_rows(prior).push((c.registry.fields()[f.0 as int].0,v@)));
            known_rows(prior).lemma_push_to_set_commute((c.registry.fields()[f.0 as int].0,v@));
            assert(old(c).values@.is_prefix_of(c.values@));
        }
        ids.push(id);
        i += 1;
    }
    proof { assert forall|j: int, k: int| 0 <= j < k < ids.len() implies #[trigger] ids@[j] != #[trigger] ids@[k] by {}; }
    Rc::new(ids)
}

spec fn registered(c: Constants, rows: Seq<Row>, n: int) -> bool {
    c.registry.fields().len() == n && forall|i: int| 0 <= i < n ==>
        (#[trigger] c.registry.fields()[i]).0 == rows[i].0@
}

proof fn finish(a: PolicyAnalyzer, d: Domains)
    requires constants_wf(a.constants), a.declared@ == d@, rows_ok(d.0.rows@,d@),
        a.universes.len() == MAX_ARITY, a.rules.len() == 0,
        registered(a.constants,d.0.rows@,d.0.rows.len() as int),
        known_rows(a.constants).to_set().subset_of(members(declared_sets(d@))),
        forall|i: int| 0 <= i < MAX_ARITY ==> if i < d.0.rows.len() {
            row_link(a.constants,field_at(i),#[trigger] a.universes[i],d.0.rows@[i].1@)
        } else { (#[trigger] a.universes[i]) is None },
    ensures analyzer_state_wf(a), constructed_from(a,d),
{
    let c = a.constants; let fs = c.registry.fields(); let rows = d.0.rows@; let known = declared_sets(d@);
    rows_wf(rows,d@);
    assert(fs.map_values(|p: (FieldView,Option<Ty>)| p.0) =~= names(rows));
    assert forall|i: int| 0 <= i < MAX_ARITY implies if i < fs.len() {
        domain_at(d@,fs[i].0) == selected_values(c,#[trigger] a.universes[i])
    } else { (#[trigger] a.universes[i]) is None } by {
        if i < fs.len() {
            assert(names(rows)[i] == fs[i].0);
            link_selected(c,field_at(i),a.universes[i],rows[i].1@);
        }
    }
    assert forall|i: int| 0 <= i < MAX_ARITY implies match #[trigger] a.universes[i] {
        None => true, Some(ids) => (*ids)@.no_duplicates() && forall|j: int| 0 <= j < (*ids)@.len() ==>
            0 < (#[trigger] (*ids)@[j]) <= c.values@.len() && c.values@[(*ids)@[j] as int-1].0 == field_at(i),
    } by { if i < fs.len() { link_selected(c,field_at(i),a.universes[i],rows[i].1@); } }
    lemma_domains_correspond(a);
    lemma_members(known);
    assert forall|k: FieldView| known.contains_key(k) implies known_values(c)[k] =~= known[k] by {
        let i = names(rows).lemma_contains_to_index(k);
        let es = rows[i].1@; let ids = (*a.universes[i].unwrap())@;
        assert(row_link(c,field_at(i),a.universes[i],es));
        assert forall|v: ValueView| known_values(c)[k].contains(v) <==> known[k].contains(v) by {
            lemma_known_member(c,k,v);
            if known_values(c)[k].contains(v) {
                let j = choose|j: int| 0 <= j < c.values@.len() && fs[(#[trigger] c.values@[j]).0.0 as int].0 == k && c.values@[j].1@ == v;
                assert(known_rows(c)[j] == (k,v)); assert(members(known).contains((k,v)));
            } else if known[k].contains(v) {
                let j = vals(es).lemma_contains_to_index(v);
                assert(stored_code(c,field_at(i),es[j].0,ids[j]));
                assert(fs[c.values@[ids[j] as int-1].0.0 as int].0 == k);
            }
        }
    }
    assert(known_values(c) =~= known);
}

impl PolicyAnalyzer {
    /// Register the declared fields and their present values. An undeclared field
    /// acquires a coordinate only when a rule or query first mentions it.
    #[allow(clippy::manual_unwrap_or_default)]
    pub fn new(domains: Domains) -> (out: Self)
        requires constructor_capacity(domains@),
        ensures out.wf(), constructed_from(out,domains),
    {
        let ghost rows = domains.0.rows@;
        let ghost d = domains@;
        let ghost all = members(declared_sets(d));
        proof { use_type_invariant(&domains.0); lemma_members(declared_sets(d)); }
        let mut constants = Constants::empty();
        let mut us = Vec::with_capacity(MAX_ARITY);
        let mut i = 0;
        while i < MAX_ARITY
            invariant i == us.len(), i <= MAX_ARITY, rows == domains.0.rows@, d == domains@,
                rows_ok(rows,d), constructor_capacity(d), all == members(declared_sets(d)),
                constants_wf(constants), known_rows(constants).to_set().subset_of(all),
                registered(constants,rows,if i < rows.len() {i as int} else {rows.len() as int}),
                forall|j: int| 0 <= j < i ==> if j < rows.len() {
                    row_link(constants,field_at(j),#[trigger] us[j], rows[j].1@)
                } else { (#[trigger] us[j]) is None },
            decreases MAX_ARITY - i,
        {
            let ghost before = constants;
            let u = if i < domains.0.rows.len() {
                let row = &domains.0.rows[i]; let t = row.1[0].0.ty();
                proof {
                    let fs = constants.registry.fields();
                    lemma_registry_named(fs,row.0@);
                    assert(!registry_names(fs).contains(row.0@)) by {
                        if registry_names(fs).contains(row.0@) {
                            let j = choose|j: int| 0 <= j < fs.len() && (#[trigger] fs[j]).0 == row.0@;
                            assert(names(rows)[j] == names(rows)[i as int]);
                        }
                    }
                }
                let f = constants.registry.resolve(row.0.as_str(),Some(t)).expect("fresh declaration fits the field registry");
                proof {
                    lemma_field_registration(before,constants);
                    assert(f.0 == i);
                    assert(known_rows(constants) =~= known_rows(before)) by {
                        assert forall|j: int| 0 <= j < constants.values@.len() implies #[trigger] known_rows(constants)[j] == known_rows(before)[j] by {
                            let p = before.values@[j]; assert(tagged(before,p.0,p.1));
                        }
                    }
                    lemma_members(declared_sets(d));
                    assert(names(rows)[i as int] == row.0@);
                    assert forall|j: int| 0 <= j < row.1@.len() implies all.contains((constants.registry.fields()[f.0 as int].0,(#[trigger] row.1@[j]).0@)) by {
                        assert(vals(row.1@)[j] == row.1@[j].0@);
                    }
                    assert forall|j: int| 0 <= j < before.values@.len() implies (#[trigger] before.values@[j]).0 != f by {
                        assert(tagged(before,before.values@[j].0,before.values@[j].1));
                    }
                }
                #[cfg(verus_keep_ghost)]
                let ids = intern_domain(&mut constants, f, &row.1, Ghost(all));
                #[cfg(not(verus_keep_ghost))]
                let ids = intern_domain(&mut constants, f, &row.1);
                Some(ids)
            } else { None };
            proof {
                assert forall|j: int| 0 <= j < i && j < rows.len() implies row_link(constants,field_at(j),#[trigger] us[j],rows[j].1@) by {
                    let ids = (*us[j].unwrap())@;
                    assert forall|k: int| 0 <= k < ids.len() implies stored_code(constants,field_at(j),rows[j].1@[k].0,#[trigger] ids[k]) by {
                        assert(stored_code(before,field_at(j),rows[j].1@[k].0,ids[k]));
                    }
                }
            }
            us.push(u); i += 1;
        }
        #[allow(clippy::manual_unwrap_or, reason = "the verifier models this Result match directly")]
        let owner = match history_store::record::issue_owner_id() { Ok(id) => id, Err(_) => 0 };
        let out = Self { constants, universes: us, rules: Vec::new(), flats: Vec::new(), owner,
            #[cfg(verus_keep_ghost)] declared: Ghost(d) };
        proof { finish(out,domains); }
        out
    }
}

} // verus!
