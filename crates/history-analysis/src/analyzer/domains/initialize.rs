use super::*;
#[cfg(verus_keep_ghost)]
use crate::spec::analyzer::{constructor_capacity, declared_sets, lemma_members, members, typed_domains};
#[cfg(verus_keep_ghost)]
use history_store::record::fields::declared_view;
use history_store::record::FieldRegistry;
use junco_core::{FieldResolver, HistoryError};
#[cfg(verus_keep_ghost)]
use junco_core::compile::{RegistryView, lemma_registry_at, lemma_registry_named, registry_names, registry_ty, registry_wf};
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
        forall|j: int| old(c).values@.len() <= j < final(c).values@.len() ==> (#[trigger] final(c).values@[j]).0 == f,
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
    proof {
        assert forall|j: int, k: int| 0 <= j < k < ids.len() implies #[trigger] ids@[j] != #[trigger] ids@[k] by {};
        assert forall|j: int| start <= j < c.values@.len() implies (#[trigger] c.values@[j]).0 == f by {
            assert(ids@[j - start] as int == j + 1);
        }
    }
    Rc::new(ids)
}

/// The row names a declared field and holds values of its declared type.
spec fn declared_row(fs: RegistryView, row: Row) -> bool {
    registry_names(fs).contains(row.0@) && registry_ty(fs).contains_key(row.0@)
        && registry_ty(fs)[row.0@] == value_ty(row.1@[0].0@)
}

// Coordinate j holds the interned domain of the row naming its field, if there is one.
spec fn coordinate_link(c: Constants, fs: RegistryView, rows: Seq<Row>, j: int, u: Option<Rc<Vec<u32>>>) -> bool {
    &&& (u is Some) == (j < fs.len() && names(rows).contains(fs[j].0))
    &&& forall|r: int| 0 <= r < rows.len() && j < fs.len() && (#[trigger] rows[r]).0@ == fs[j].0
        ==> row_link(c, field_at(j), u, rows[r].1@)
}

proof fn link_frame(a: Constants, b: Constants, f: Component, u: Option<Rc<Vec<u32>>>, es: Seq<(Value, ())>)
    requires row_link(a,f,u,es), a.values@.is_prefix_of(b.values@),
    ensures row_link(b,f,u,es),
{
    let ids = (*u.unwrap())@;
    assert forall|i: int| 0 <= i < es.len() implies stored_code(b,f,es[i].0,#[trigger] ids[i]) by {
        assert(stored_code(a,f,es[i].0,ids[i]));
        assert(b.values@[ids[i] as int - 1] == a.values@[ids[i] as int - 1]);
    }
}

fn row_named(rows: &Vec<Row>, name: &str) -> (out: Option<usize>)
    ensures match out {
        Some(r) => r < rows@.len() && rows@[r as int].0@ == name@,
        None => forall|k: int| 0 <= k < rows@.len() ==> (#[trigger] rows@[k]).0@ != name@,
    },
{
    let mut r = 0;
    while r < rows.len()
        invariant r <= rows@.len(), forall|k: int| 0 <= k < r ==> (#[trigger] rows@[k]).0@ != name@,
        decreases rows.len() - r,
    {
        if rows[r].0.as_str() == name { return Some(r); }
        r += 1;
    }
    None
}

proof fn finish(a: PolicyAnalyzer, fields: Seq<(&str, Ty)>, d: Domains)
    requires constants_wf(a.constants), rows_ok(d.0.rows@,d@), 1 <= fields.len() <= MAX_ARITY,
        a.constants.registry.fields() == declared_view(fields),
        a.declared@ == typed_domains(declared_view(fields),d@),
        a.universes.len() == MAX_ARITY, a.rules.len() == 0,
        known_rows(a.constants).to_set().subset_of(members(declared_sets(d@))),
        forall|i: int| 0 <= i < MAX_ARITY ==> coordinate_link(a.constants,declared_view(fields),d.0.rows@,i,#[trigger] a.universes[i]),
    ensures analyzer_state_wf(a), constructed_from(a,fields,d),
{
    let c = a.constants; let fs = declared_view(fields); let rows = d.0.rows@; let dd = d@;
    let typed = a.declared@;
    rows_wf(rows,dd);
    lemma_members(declared_sets(dd));
    let ns = fs.map_values(|p: (FieldView,Option<Ty>)| p.0);
    assert(ns.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < ns.len() && 0 <= j < ns.len() && i != j implies ns[i] != ns[j] by {
            if i < j { assert(fs[i].0 != fs[j].0); } else { assert(fs[j].0 != fs[i].0); }
        }
    }
    ns.unique_seq_to_set();
    assert(typed.dom() == registry_names(fs));
    assert forall|k: FieldView| #[trigger] typed.contains_key(k) implies match typed[k] {
        None => true, Some(vs) => vs.len() > 0 && (exists|t: Ty| #[trigger] all_of_type(vs, t)),
    } by { if dd.contains_key(k) { assert(typed[k] == dd[k]); } }
    assert(domains_wf(typed));
    assert forall|i: int| 0 <= i < MAX_ARITY implies if i < fs.len() {
        domain_at(typed,fs[i].0) == selected_values(c,#[trigger] a.universes[i])
    } else { (#[trigger] a.universes[i]) is None } by {
        assert(coordinate_link(c,fs,rows,i,a.universes[i]));
        if i < fs.len() {
            lemma_registry_at(fs,MAX_ARITY as nat,i);
            if names(rows).contains(fs[i].0) {
                let r = names(rows).lemma_contains_to_index(fs[i].0);
                assert(rows[r].0@ == fs[i].0);
                link_selected(c,field_at(i),a.universes[i],rows[r].1@);
            } else {
                assert(!dd.contains_key(fs[i].0));
            }
        }
    }
    assert forall|i: int| 0 <= i < MAX_ARITY implies match #[trigger] a.universes[i] {
        None => true, Some(ids) => (*ids)@.no_duplicates() && forall|j: int| 0 <= j < (*ids)@.len() ==>
            0 < (#[trigger] (*ids)@[j]) <= c.values@.len() && c.values@[(*ids)@[j] as int-1].0 == field_at(i),
    } by {
        assert(coordinate_link(c,fs,rows,i,a.universes[i]));
        if a.universes[i] is Some {
            let r = names(rows).lemma_contains_to_index(fs[i].0);
            assert(rows[r].0@ == fs[i].0);
            link_selected(c,field_at(i),a.universes[i],rows[r].1@);
        }
    }
    lemma_domains_correspond(a);
    let known = declared_sets(typed);
    assert forall|k: FieldView| known.contains_key(k) implies known_values(c)[k] =~= known[k] by {
        assert forall|v: ValueView| known_values(c)[k].contains(v) <==> known[k].contains(v) by {
            lemma_known_member(c,k,v);
            if known_values(c)[k].contains(v) {
                let j = choose|j: int| 0 <= j < c.values@.len() && fs[(#[trigger] c.values@[j]).0.0 as int].0 == k && c.values@[j].1@ == v;
                assert(known_rows(c)[j] == (k,v));
                assert(known_rows(c).to_set().contains((k,v)));
                assert(members(declared_sets(dd)).contains((k,v)));
                assert(typed[k] == dd[k]);
            } else if known[k].contains(v) {
                assert(dd.contains_key(k));
                let r = names(rows).lemma_contains_to_index(k);
                let es = rows[r].1@;
                assert(rows[r].0@ == k);
                lemma_registry_named(fs,k);
                let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).0 == k;
                assert(coordinate_link(c,fs,rows,i,a.universes[i]));
                assert(row_link(c,field_at(i),a.universes[i],es));
                let ids = (*a.universes[i].unwrap())@;
                assert(dd[k] == Some(vals(es).to_set()));
                let j = vals(es).lemma_contains_to_index(v);
                assert(stored_code(c,field_at(i),es[j].0,ids[j]));
                assert(fs[c.values@[ids[j] as int-1].0.0 as int].0 == k);
            }
        }
    }
    assert(known_values(c) =~= known);
}

impl PolicyAnalyzer {
    /// Analyse records of the type `fields` (the store's record type). Rules typecheck against it,
    /// and every analysed record carries every declared field. `domains` gives declared fields
    /// finite value sets.
    #[allow(clippy::manual_unwrap_or_default)]
    pub fn new(fields: &[(&str, Ty)], domains: Domains) -> (out: Result<Self, HistoryError>)
        requires constructor_capacity(domains@),
        ensures match out {
            Ok(a) => a.wf() && constructed_from(a, fields@, domains),
            Err(HistoryError::InvalidPolicy { .. }) => !(1 <= fields@.len() <= MAX_ARITY),
            Err(HistoryError::DuplicateField { field }) => exists|i: int, j: int| 0 <= i < j < fields@.len()
                && (#[trigger] fields@[i]).0@ == field@ && (#[trigger] fields@[j]).0@ == field@,
            Err(HistoryError::FieldCapacity { field, capacity }) => capacity == fields@.len()
                && domains@.contains_key(field@) && !registry_names(declared_view(fields@)).contains(field@),
            Err(HistoryError::FieldType { field, expected, found }) => expected != found
                && domains@.contains_key(field@) && registry_ty(declared_view(fields@))[field@] == expected,
            Err(_) => false,
        },
    {
        let ghost rows = domains.0.rows@;
        let ghost d = domains@;
        let ghost all = members(declared_sets(d));
        let ghost fs = declared_view(fields@);
        proof { use_type_invariant(&domains.0); lemma_members(declared_sets(d)); }
        let _closed = FieldRegistry::declared(fields)?;
        proof { assert(_closed.fields() == fs); }
        let mut registry = FieldRegistry::new(MAX_ARITY);
        let mut i = 0;
        while i < fields.len()
            invariant i <= fields.len(), 1 <= fields@.len() <= MAX_ARITY, fs == declared_view(fields@),
                registry_wf(fs, fields@.len() as nat),
                registry.capacity_spec() == MAX_ARITY, registry_wf(registry.fields(), MAX_ARITY as nat),
                registry.fields() == declared_view(fields@.take(i as int)),
            decreases fields.len() - i,
        {
            let ghost before = registry.fields();
            let name = fields[i].0;
            proof {
                lemma_registry_named(before, name@);
                assert(fs[i as int].0 == name@);
                assert(!registry_names(before).contains(name@)) by {
                    if registry_names(before).contains(name@) {
                        let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k]).0 == name@;
                        assert(before[k] == fs[k]);
                    }
                }
                assert(!registry_ty(before).contains_key(name@));
            }
            let resolved = registry.resolve(name, Some(fields[i].1));
            proof { if let Ok(c) = resolved { if (c.0 as int) < before.len() { assert(before[c.0 as int].0 == name@); } } }
            resolved.expect("declared fields are distinct");
            proof { assert(declared_view(fields@.take(i + 1)) =~= before.push((name@, Some(fields@[i as int].1)))); }
            i += 1;
        }
        proof { assert(fields@.take(fields@.len() as int) =~= fields@); }
        let mut constants = Constants::with_registry(registry);
        let mut j = 0;
        while j < domains.0.rows.len()
            invariant j <= rows.len(), rows == domains.0.rows@, d == domains@, rows_ok(rows, d),
                constants.registry.fields() == fs, fs == declared_view(fields@), fields@.len() <= MAX_ARITY,
                registry_wf(fs, MAX_ARITY as nat),
                forall|k: int| 0 <= k < j ==> declared_row(fs, #[trigger] rows[k]),
            decreases rows.len() - j,
        {
            let row = &domains.0.rows[j];
            proof { assert(row_ok(rows[j as int].1@)); assert(names(rows)[j as int] == row.0@); }
            let found = row.1[0].0.ty();
            match constants.registry.find(row.0.as_str()) {
                None => return Err(HistoryError::FieldCapacity { field: row.0.clone(), capacity: fields.len() }),
                Some(i) => {
                    proof { lemma_registry_at(fs, MAX_ARITY as nat, i as int); }
                    if fields[i].1 != found {
                        return Err(HistoryError::FieldType { field: row.0.clone(), expected: fields[i].1, found });
                    }
                },
            }
            j += 1;
        }
        let mut us: Universes = Vec::with_capacity(MAX_ARITY);
        let mut i = 0;
        while i < MAX_ARITY
            invariant i == us.len(), i <= MAX_ARITY, rows == domains.0.rows@, d == domains@, rows_ok(rows,d),
                constructor_capacity(d), all == members(declared_sets(d)),
                fs == declared_view(fields@), 1 <= fields@.len() <= MAX_ARITY, constants.registry.fields() == fs,
                registry_wf(fs, MAX_ARITY as nat),
                constants_wf(constants), known_rows(constants).to_set().subset_of(all),
                forall|k: int| 0 <= k < rows.len() ==> declared_row(fs, #[trigger] rows[k]),
                forall|k: int| 0 <= k < constants.values@.len() ==> (#[trigger] constants.values@[k]).0.0 < i,
                forall|k: int| 0 <= k < i ==> coordinate_link(constants, fs, rows, k, #[trigger] us[k]),
            decreases MAX_ARITY - i,
        {
            let ghost before = constants;
            let mut u = None;
            if i < fields.len() {
                let name = fields[i].0;
                proof { assert(fs[i as int].0 == name@); }
                match row_named(&domains.0.rows, name) {
                    Some(r) => {
                        let row = &domains.0.rows[r];
                        let f = Component(i as u8);
                        proof {
                            assert(declared_row(fs, rows[r as int]));
                            lemma_registry_at(fs, MAX_ARITY as nat, i as int);
                            assert(row_ok(row.1@));
                            assert(names(rows)[r as int] == row.0@);
                            assert(d[row.0@] == Some(vals(row.1@).to_set()));
                            lemma_members(declared_sets(d));
                            assert(names(rows).contains(row.0@));
                            assert(declared_sets(d)[row.0@] == vals(row.1@).to_set());
                            assert(constants.registry.fields()[f.0 as int].0 == row.0@);
                            assert forall|k: int| 0 <= k < row.1@.len() implies all.contains((constants.registry.fields()[f.0 as int].0,(#[trigger] row.1@[k]).0@)) by {
                                assert(vals(row.1@)[k] == row.1@[k].0@);
                                assert(vals(row.1@).contains(row.1@[k].0@));
                            }
                            assert forall|k: int| 0 <= k < constants.values@.len() implies (#[trigger] constants.values@[k]).0 != f by {}
                        }
                        #[cfg(verus_keep_ghost)]
                        let ids = intern_domain(&mut constants, f, &row.1, Ghost(all));
                        #[cfg(not(verus_keep_ghost))]
                        let ids = intern_domain(&mut constants, f, &row.1);
                        proof {
                            assert forall|q: int| 0 <= q < rows.len() && #[trigger] rows[q].0@ == fs[i as int].0 implies q == r by {
                                assert(names(rows)[q] == names(rows)[r as int]);
                            }
                            assert(names(rows).contains(fs[i as int].0));
                        }
                        u = Some(ids);
                    },
                    None => {
                        proof {
                            assert(!names(rows).contains(fs[i as int].0)) by {
                                if names(rows).contains(fs[i as int].0) {
                                    let q = names(rows).lemma_contains_to_index(fs[i as int].0);
                                    assert(rows[q].0@ == name@);
                                }
                            }
                        }
                    },
                }
            }
            proof {
                assert forall|k: int| 0 <= k < i implies coordinate_link(constants, fs, rows, k, #[trigger] us[k]) by {
                    assert(coordinate_link(before, fs, rows, k, us[k]));
                    assert forall|r: int| 0 <= r < rows.len() && k < fs.len() && (#[trigger] rows[r]).0@ == fs[k].0
                        implies row_link(constants, field_at(k), us[k], rows[r].1@) by {
                        link_frame(before, constants, field_at(k), us[k], rows[r].1@);
                    }
                }
                assert forall|k: int| 0 <= k < constants.values@.len() implies (#[trigger] constants.values@[k]).0.0 < i + 1 by {
                    if k < before.values@.len() { assert(before.values@[k] == constants.values@[k]); }
                }
            }
            us.push(u);
            i += 1;
        }
        #[allow(clippy::manual_unwrap_or, reason = "the verifier models this Result match directly")]
        let owner = match history_store::record::issue_owner_id() { Ok(id) => id, Err(_) => 0 };
        let out = Self { constants, universes: us, rules: Vec::new(), flats: Vec::new(), owner,
            #[cfg(verus_keep_ghost)] declared: Ghost(typed_domains(fs, d)) };
        proof { finish(out, fields@, domains); }
        Ok(out)
    }
}

} // verus!
