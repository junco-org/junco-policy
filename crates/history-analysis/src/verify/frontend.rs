//! The global constant id is its one-based append position; only the named field sees that id.
pub(crate) use super::registration::{
    lemma_growth_bound, lemma_registry_growth, lemma_rule_evidence,
};
use super::*;
use crate::analyzer::{Domains, PolicyAnalyzer, RuleId, StoredRule};
use crate::spec::analyzer::{AnalyzerView, declared_sets};
use history_syntax::spec::records::*;
use history_syntax::{Rule, Ty};
use junco_core::flat::{FlatHead, FlatPair, FlatRule, FlatTerm, FlatTest};
use junco_core::spec::questions::*;
use junco_core::verify::{encoding as enc, flatten as fl, record_language as rl};
use junco_core::{
    FieldResolver,
    compile::{
        RegistryView, lemma_registry_at, lemma_registry_named, registry_extends, registry_names,
        registry_wf,
    },
};

verus! {
broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas};

pub(crate) open spec fn field_entries(vs: Seq<(Component,Value)>, f: Component) -> Seq<(Value,u64)>
    decreases vs.len(),
{
    if vs.len() == 0 { Seq::empty() } else {
        let prefix = field_entries(vs.drop_last(), f);
        if vs.last().0 == f { prefix.push((vs.last().1, vs.len() as u64)) } else { prefix }
    }
}

pub(crate) proof fn lemma_field_entry_source(vs: Seq<(Component,Value)>, f: Component, i: int)
    requires 0 <= i < field_entries(vs,f).len(),
    ensures exists|j:int| 0 <= j < vs.len() && #[trigger] vs[j] == (f,field_entries(vs,f)[i].0)
        && field_entries(vs,f)[i].1 == (j+1) as u64,
    decreases vs.len(),
{
    if i < field_entries(vs.drop_last(),f).len() {
        lemma_field_entry_source(vs.drop_last(),f,i);
        let p = field_entries(vs.drop_last(),f)[i];
        let j = choose|j:int| 0 <= j < vs.drop_last().len() && #[trigger] vs.drop_last()[j] == (f,p.0) && p.1 == (j+1) as u64;
        assert(vs[j] == (f,p.0));
    } else { assert(vs[vs.len()-1] == (f,field_entries(vs,f)[i].0)); }
}

proof fn entry_at(vs: Seq<(Component,Value)>, j: int)
    requires 0 <= j < vs.len() <= u32::MAX,
    ensures field_entries(vs,vs[j].0).contains((vs[j].1,(j+1) as u64)),
    decreases vs.len(),
{
    if j < vs.len()-1 {
        entry_at(vs.drop_last(),j);
        let prefix=field_entries(vs.drop_last(),vs[j].0);
        let i=prefix.index_of((vs[j].1,(j+1) as u64));
        assert(field_entries(vs,vs[j].0)[i] == (vs[j].1,(j+1) as u64));
    } else {
        let f=vs[j].0;
        let n=field_entries(vs.drop_last(),f).len() as int;
        assert(field_entries(vs,f)[n]==(vs[j].1,(j+1) as u64));
    }
}

pub(crate) open spec fn native_entries(vs: Seq<(Component,Value)>, f: Component) -> Seq<(Value,u32)> {
    field_entries(vs,f).map_values(|p:(Value,u64)| (p.0,p.1 as u32))
}

pub(crate) open spec fn book_wf(c: Constants) -> bool {
    &&& c.registry.capacity_spec() == MAX_ARITY
    &&& registry_wf(c.registry.fields(), MAX_ARITY as nat)
    &&& c.values@.len() <= u32::MAX && c.ids@.len() == MAX_ARITY
    &&& forall|j:int| 0 <= j < c.values@.len() ==> (#[trigger] c.values@[j]).0.0 < MAX_ARITY
    &&& forall|i:int| 0 <= i < MAX_ARITY ==> #[trigger] c.ids@[i]@ == native_entries(c.values@,enc::field_at(i))
    &&& forall|i:int,j:int| 0 <= i < j < c.values@.len() && (#[trigger] c.values@[i]).0 == (#[trigger] c.values@[j]).0
        ==> c.values@[i].1@ != c.values@[j].1@
}

pub(crate) open spec fn tagged(c: Constants,f:Component,v:Value) -> bool {
    f.0 < c.registry.fields().len() && c.registry.fields()[f.0 as int].1 == Some(value_ty(v@))
}
pub(crate) open spec fn constants_wf(c: Constants) -> bool {
    book_wf(c) && forall|j:int| 0 <= j < c.values@.len() ==> tagged(c,(#[trigger] c.values@[j]).0,c.values@[j].1)
}
pub(crate) open spec fn constants_frame(a: Constants, b: Constants) -> bool {
    a.values@.is_prefix_of(b.values@) && registry_extends(a.registry.fields(),b.registry.fields())
}
/// Constant ids at component `k` follow integer order: comparing ids compares the values.
pub(crate) open spec fn ascending_at(c: Constants, k: int) -> bool {
    forall|i: int, j: int| 0 <= i < j < c.values@.len() && (#[trigger] c.values@[i]).0.0 == k && (#[trigger] c.values@[j]).0.0 == k ==>
        match (c.values@[i].1@, c.values@[j].1@) { (ValueView::Int(x), ValueView::Int(y)) => x < y, _ => false }
}

/// Every field a `Gt` node of `p` compares has a declared universe and ascending ids.
pub(crate) open spec fn pair_ordered(a: PolicyAnalyzer, p: FlatPair<u64>) -> bool {
    forall|i: int| 0 <= i < p.tests@.len() ==> (#[trigger] p.tests@[i] matches FlatTest::Gt { field, .. } ==>
        field.0 < a.universes@.len() && a.universes[field.0 as int] is Some && ascending_at(a.constants, field.0 as int))
}

/// Every stored template is order-ready (`pair_ordered`).
pub(crate) open spec fn stored_ordered(a: PolicyAnalyzer) -> bool {
    forall|i: int| 0 <= i < a.rules@.len() ==> pair_ordered(a, #[trigger] a.rules@[i].numeric)
}

/// Every field of `fs` has a declared integer domain, so `a` is its own ordered view and its inputs hold
/// integers at `fs`.
pub(crate) open spec fn orders_declared(a: AnalyzerView, fs: Set<FieldView>) -> bool {
    forall|k: FieldView| #[trigger] fs.contains(k) ==>
        domain_at(a.domains, k) is Some && all_of_type(domain_at(a.domains, k)->Some_0, Ty::Int)
}

pub(crate) proof fn lemma_orders_declared(a: AnalyzerView, fs: Set<FieldView>)
    requires orders_declared(a, fs),
    ensures crate::spec::analyzer::ordered_view(a, fs) == a,
        forall|c: RecordView, h: Seq<RecordView>| #[trigger] in_domains(a.domains, c, h) ==> inputs_int(fs, c, h),
{
    assert(ordered_domains(a.domains, a.known, fs) =~= a.domains);
    assert(ordered_known(a.domains, a.known, fs) =~= a.known);
    assert(crate::spec::analyzer::ordered_view(a, fs) =~= a);
    assert forall|e: RecordView| #[trigger] event_in(a.domains, e) implies event_ints(fs, e) by {
        assert forall|k: FieldView| #[trigger] fs.contains(k) implies e.contains_key(k) && e[k] is Int by {
            assert(domain_at(a.domains, k) is Some);
            assert(domain_at(a.domains, k)->Some_0.contains(e[k]));
        }
    }
    assert forall|c: RecordView, h: Seq<RecordView>| #[trigger] in_domains(a.domains, c, h) implies inputs_int(fs, c, h) by {
        assert forall|i: int| 0 <= i < h.len() implies #[trigger] event_ints(fs, h[i]) by {
            assert(event_in(a.domains, h[i]));
        }
    }
}

pub(crate) open spec fn stored_code(c: Constants, f: Component, v:Value, id:u32) -> bool {
    0 < id <= c.values@.len() && c.values@[id as int-1].0 == f && c.values@[id as int-1].1@ == v@
}

pub(crate) proof fn lemma_field_book(c:Constants,f:Component,code:nat)
    requires book_wf(c), 0 < code <= c.values@.len(), c.values@[code as int-1].0 == f,
    ensures constant_book(c)[f.0 as int].contains((c.values@[code as int-1].1,code as u64)), code<=u32::MAX,
{ entry_at(c.values@,code as int-1); }

pub(crate) proof fn lemma_stored_encoded(c:Constants,f:Component,v:Value,id:u32)
    requires book_wf(c),stored_code(c,f,v,id),
    ensures enc::encoded(constant_book(c),rl::value_equality(),f,v,id as u64),
{
    lemma_field_book(c,f,id as nat);
    let x = c.values@[id as int-1].1;
    let i = constant_book(c)[f.0 as int].index_of((x,id as u64));
    assert(constant_book(c)[f.0 as int][i] == (x,id as u64));
}

pub(crate) proof fn lemma_encoded_code(c:Constants,f:Component,v:Value,id:u64)
    requires book_wf(c), enc::encoded(constant_book(c),rl::value_equality(),f,v,id),
    ensures id <= u32::MAX, stored_code(c,f,v,id as u32),
{
    let book=constant_book(c)[f.0 as int];
    let i=choose|i:int| 0 <= i < book.len() && book[i].1 == id && rl::value_equality()(f,v,book[i].0);
    lemma_field_entry_source(c.values@,f,i);
}

pub(crate) proof fn lemma_constants_maps(c:Constants)
    requires book_wf(c), ensures enc::maps_wf(constant_book(c),rl::value_equality(),rl::value_domain()),
{
    let book=constant_book(c);
    assert forall|k:int,i:int| 0 <= k < book.len() && 0 <= i < book[k].len() implies (#[trigger] book[k][i]).1 > 0 by {
        lemma_field_entry_source(c.values@,enc::field_at(k),i);
    }
    assert forall|k:int,i:int,j:int| 0 <= k < book.len() && 0 <= i < book[k].len() && 0 <= j < book[k].len()
        implies ((#[trigger] book[k][i]).0@ == (#[trigger] book[k][j]).0@) == (book[k][i].1 == book[k][j].1) by {
        let f=enc::field_at(k);
        lemma_field_entry_source(c.values@,f,i); lemma_field_entry_source(c.values@,f,j);
        let a=book[k][i].1 as int-1; let b=book[k][j].1 as int-1;
        assert(c.values@[a] == (f,book[k][i].0)); assert(c.values@[b] == (f,book[k][j].0));
    }
}

pub(crate) proof fn lemma_constants_extend(a:Constants,b:Constants)
    requires book_wf(a), book_wf(b), constants_frame(a,b),
    ensures enc::extends(constant_book(a),constant_book(b),rl::value_equality()),
{
    assert forall|f:Component,v:Value,id:u64| enc::encoded(constant_book(a),rl::value_equality(),f,v,id)
        implies enc::encoded(constant_book(b),rl::value_equality(),f,v,id) by {
        lemma_encoded_code(a,f,v,id); lemma_stored_encoded(b,f,v,id as u32);
    }
}

pub(crate) proof fn lemma_registry_from_self(x:RegistryView,r:RuleView)
    ensures fl::registry_from(x,x,r),
{ assert(registry_names(x).subset_of(registry_names(x)+junco_core::spec::semantics::rule_fields(r))); }

/// A typed registry extended to the same length is unchanged.
pub(crate) proof fn lemma_frozen(a:RegistryView,b:RegistryView)
    requires registry_extends(a,b), b.len()==a.len(), forall|i:int| 0<=i<a.len() ==> (#[trigger] a[i]).1 is Some,
    ensures b==a,
{
    assert forall|i:int| 0<=i<a.len() implies b[i]==a[i] by { assert(a[i].1 is Some); }
    assert(b=~=a);
}

/// A registration past the declared fields names a field of the rule that is not declared.
pub(crate) proof fn lemma_undeclared(a:RegistryView,b:RegistryView,r:RuleView)
    requires registry_wf(b,MAX_ARITY as nat), fl::registry_from(a,b,r), a.len()<b.len(),
    ensures ({ let f=b[a.len() as int].0;
        junco_core::spec::semantics::rule_fields(r).contains(f) && !registry_names(a).contains(f)
            && (registry_names(a)+junco_core::spec::semantics::rule_fields(r)).len()>a.len() }),
{
    let n=a.len() as int; let f=b[n].0; let rf=junco_core::spec::semantics::rule_fields(r);
    lemma_registry_named(a,f); lemma_registry_named(b,f);
    assert(!registry_names(a).contains(f)) by {
        if registry_names(a).contains(f) { let k=choose|k:int| 0<=k<a.len() && (#[trigger] a[k]).0==f; assert(b[k].0==a[k].0); }
    }
    assert(registry_names(b).contains(f));
    let ns=a.map_values(|p:(FieldView,Option<Ty>)| p.0);
    assert(ns.no_duplicates()) by {
        assert forall|i:int,j:int| 0<=i<ns.len() && 0<=j<ns.len() && i!=j implies ns[i]!=ns[j] by {
            assert(b[i].0==a[i].0); assert(b[j].0==a[j].0);
            if i<j { assert(b[i].0!=b[j].0); } else { assert(b[j].0!=b[i].0); }
        }
    }
    ns.unique_seq_to_set();
    let all=registry_names(a)+rf;
    assert(registry_names(a).insert(f).subset_of(all));
    vstd::set_lib::lemma_len_subset(registry_names(a).insert(f),all);
}

pub(crate) proof fn lemma_lookup_miss(c:Constants,f:Component,v:Value)
    requires book_wf(c),f.0 < MAX_ARITY,
        forall|i:int| 0<=i<c.ids@[f.0 as int]@.len() ==> (#[trigger] c.ids@[f.0 as int]@[i]).0@ != v@,
    ensures forall|j:int| 0<=j<c.values@.len() && (#[trigger] c.values@[j]).0==f ==> c.values@[j].1@!=v@,
{
    assert forall|j:int| 0<=j<c.values@.len() && (#[trigger] c.values@[j]).0==f implies c.values@[j].1@!=v@ by {
        lemma_field_book(c,f,(j+1) as nat);
        let i=field_entries(c.values@,f).index_of((c.values@[j].1,(j+1) as u64));
        assert(c.ids@[f.0 as int]@[i].0 == c.values@[j].1);
    }
}

pub(crate) proof fn lemma_insert(a:Constants,b:Constants,f:Component,v:Value,id:u32)
    requires book_wf(a), b.registry == a.registry, f.0 < MAX_ARITY, id as nat == a.values@.len()+1,
        b.values@ == a.values@.push((f,v)), b.ids@.len()==a.ids@.len(),
        b.ids@[f.0 as int]@ == a.ids@[f.0 as int]@.push((v,id)),
        forall|i:int| 0<=i<MAX_ARITY && i!=f.0 ==> b.ids@[i]==a.ids@[i],
        forall|j:int| 0<=j<a.values@.len() && (#[trigger] a.values@[j]).0==f ==> a.values@[j].1@!=v@,
    ensures book_wf(b),constants_frame(a,b), stored_code(b,f,v,id),
{
    assert(b.values@.drop_last() =~= a.values@);
    assert forall|i:int| 0<=i<MAX_ARITY implies #[trigger] b.ids@[i]@ == native_entries(b.values@,enc::field_at(i)) by {
        let z=enc::field_at(i);
        if f == z {
            assert(field_entries(b.values@,z)==field_entries(a.values@,z).push((v,id as u64)));
            assert(native_entries(b.values@,z) =~= native_entries(a.values@,z).push((v,id)));
        }
    }
    assert forall|i:int,j:int| 0<=i<j<b.values@.len() && (#[trigger] b.values@[i]).0 == (#[trigger] b.values@[j]).0
        implies b.values@[i].1@ != b.values@[j].1@ by {
        if j==a.values@.len() { assert(a.values@[i].0 == f); } else { assert(a.values@[j]==b.values@[j]); }
    }
}

pub(crate) proof fn lemma_grows(a:Constants,b:Constants,f:Component,v:Value)
    requires book_wf(a),book_wf(b), a.values@==b.values@ || b.values@==a.values@.push((f,v)),
    ensures enc::grows_by(constant_book(a),constant_book(b),enc::only_value(f,v)),
{
    if a.values@==b.values@ { enc::lemma_grows_by_refl(constant_book(a),enc::only_value(f,v)); }
    else {
        assert(b.values@.drop_last() =~= a.values@);
        assert forall|k:int,i:int| #![trigger constant_book(b)[k][i]] 0<=k<MAX_ARITY && 0<=i<constant_book(b)[k].len()
            implies (exists|j:int| 0<=j<constant_book(a)[k].len() && (#[trigger] constant_book(a)[k][j]).0==constant_book(b)[k][i].0)
                || enc::only_value(f,v)(enc::field_at(k),constant_book(b)[k][i].0) by {
             if i<constant_book(a)[k].len() { assert(constant_book(a)[k][i]==constant_book(b)[k][i]); }
        }
    }
}

pub(crate) open spec fn known_rows(c:Constants) -> Seq<(FieldView,ValueView)> {
    c.values@.map_values(|p:(Component,Value)| (c.registry.fields()[p.0.0 as int].0,p.1@))
}
pub(crate) proof fn lemma_typed_growth(a:Constants,b:Constants,r:Rule,flat:FlatRule<Value>)
    requires constants_wf(a), book_wf(b), a.registry==b.registry,
        fl::flattened(r,flat,b.registry.fields()),
        enc::grows_by(constant_book(a),constant_book(b),enc::source_constants(flat.source)),
    ensures constants_wf(b),
{
    use junco_core::spec::semantics as sem;
    let fs=b.registry.fields(); let old=constant_book(a); let new=constant_book(b);
    fl::lemma_flattened_rule_types(r,flat,fs); fl::lemma_flattened_constants(r,flat,fs);
    assert forall|j:int| 0<=j<b.values@.len() implies tagged(b,(#[trigger] b.values@[j]).0,b.values@[j].1) by {
        let (f,v)=b.values@[j]; let k=f.0 as int;
        lemma_field_book(b,f,(j+1) as nat);
        let i=new[k].index_of((v,(j+1) as u64)); assert(new[k][i]==(v,(j+1) as u64));
        if exists|h:int| 0<=h<old[k].len() && (#[trigger] old[k][h]).0==v {
            let h=choose|h:int| 0<=h<old[k].len() && (#[trigger] old[k][h]).0==v;
            lemma_field_entry_source(a.values@,f,h);
            let n=old[k][h].1 as int-1; assert(a.values@[n]==(f,v)); assert(tagged(a,f,v));
        } else {
            assert(enc::source_constant(flat.source,f,v)); let name=fs[k].0;
            assert(sem::rule_constants(r@).contains((name,v@)));
            let rows=sem::rule_occurrences(r@);
            junco_core::verify::dsl::lemma_occurrence_constant(rows,name,v@);
            let h=rows.index_of((name,PatternView::Constant(v@)));
            junco_core::verify::dsl::lemma_occurrence_type(r@,h);
            lemma_registry_at(fs,MAX_ARITY as nat,k);
        }
    }
}
/// A scoped encoder's returned book retains its greatest issued id.
pub(crate) proof fn lemma_book_length_le(a:Constants,b:Constants)
    requires book_wf(a),book_wf(b),constant_book(a)==constant_book(b),
    ensures a.values@.len()<=b.values@.len(),
{
    if a.values@.len()>0 {
        let n=a.values@.len(); let (f,v)=a.values@[n-1]; lemma_field_book(a,f,n);
        let book=constant_book(b)[f.0 as int]; let i=book.index_of((v,n as u64));
        assert(book[i]==(v,n as u64)); lemma_field_entry_source(b.values@,f,i);
    }
}


spec fn value_rows(rows:Seq<(FieldView,ValueView)>, k:FieldView) -> Set<(FieldView,ValueView)> {
    rows.to_set().filter(|p:(FieldView,ValueView)|p.0==k)
}
pub(crate) closed spec fn projected_values(rows:Seq<(FieldView,ValueView)>,k:FieldView) -> Set<ValueView> {
    value_rows(rows,k).map(|p:(FieldView,ValueView)|p.1)
}
pub(crate) open spec fn known_values(c:Constants) -> KnownView {
    Map::new(registry_names(c.registry.fields()),|k:FieldView| projected_values(known_rows(c),k))
}
pub(crate) proof fn lemma_known_member(c:Constants,k:FieldView,v:ValueView)
    requires constants_wf(c),
    ensures (known_values(c).contains_key(k) && known_values(c)[k].contains(v)) ==
        (exists|j:int| 0<=j<c.values@.len() && c.registry.fields()[(#[trigger] c.values@[j]).0.0 as int].0==k && c.values@[j].1@==v),
{
    broadcast use vstd::map::group_map_lemmas;
    let rows=known_rows(c);
    let slice=value_rows(rows,k);
    slice.lemma_map_contains(|x:(FieldView,ValueView)|x.1,v);
    if known_values(c).contains_key(k) { assert(known_values(c)[k] == projected_values(rows,k)); }
    rows.to_set_ensures();
    if known_values(c).contains_key(k) && known_values(c)[k].contains(v) {
        let p=choose|p:(FieldView,ValueView)| rows.to_set().filter(|x:(FieldView,ValueView)| x.0==k).contains(p) && p.1==v;
        let j=rows.index_of(p);
        assert(rows[j]==(k,v)); assert(c.values@[j].1@==v);
        assert(0<=j<c.values@.len() && c.registry.fields()[c.values@[j].0.0 as int].0==k && c.values@[j].1@==v);
        assert(exists|j:int| 0<=j<c.values@.len() && c.registry.fields()[(#[trigger] c.values@[j]).0.0 as int].0==k && c.values@[j].1@==v);
    }
    if exists|j:int| 0<=j<c.values@.len() && c.registry.fields()[(#[trigger] c.values@[j]).0.0 as int].0==k && c.values@[j].1@==v {
        let j=choose|j:int| 0<=j<c.values@.len() && c.registry.fields()[(#[trigger] c.values@[j]).0.0 as int].0==k && c.values@[j].1@==v;
        lemma_registry_at(c.registry.fields(),MAX_ARITY as nat,c.values@[j].0.0 as int);
        assert(rows[j]==(k,v)); assert(rows.to_set().contains((k,v)));
        assert(rows.to_set().filter(|x:(FieldView,ValueView)|x.0==k).contains((k,v)));
        assert(known_values(c).contains_key(k));
        assert(exists|p:(FieldView,ValueView)| slice.contains(p) && p.1==v) by { assert(slice.contains((k,v))); }
        assert(slice.map(|p:(FieldView,ValueView)|p.1).contains(v));
        assert(known_values(c)[k].contains(v));
    }
}

pub(crate) proof fn lemma_known_count(c:Constants)
    requires constants_wf(c),
    ensures crate::spec::analyzer::known_count(known_values(c))==c.values@.len(),
{
    use crate::spec::analyzer::{lemma_members,members};
    let rows=known_rows(c); let known=known_values(c); let fs=c.registry.fields();
    lemma_members(known); rows.to_set_ensures();
    assert forall|i:int,j:int| 0<=i<j<rows.len() implies #[trigger] rows[i]!=#[trigger] rows[j] by {
        let a=c.values@[i]; let b=c.values@[j]; assert(tagged(c,a.0,a.1) && tagged(c,b.0,b.1));
        if rows[i]==rows[j] { assert(a.0==b.0); }
    }
    rows.unique_seq_to_set();
    assert forall|p:(FieldView,ValueView)| #[trigger] members(known).contains(p)==rows.to_set().contains(p) by {
        lemma_known_member(c,p.0,p.1);
        if rows.contains(p) { let j=rows.index_of(p); assert(rows[j]==p); assert(c.values@[j].1@==p.1); }
        if members(known).contains(p) {
            let j=choose|j:int| 0<=j<c.values@.len() && fs[(#[trigger] c.values@[j]).0.0 as int].0==p.0 && c.values@[j].1@==p.1;
            assert(rows[j]==p);
        }
    }
    assert(members(known) =~= rows.to_set());
}

pub(crate) proof fn lemma_known_types(c:Constants)
    requires constants_wf(c), ensures known_values(c).dom().len()<=MAX_ARITY,
        forall|k:FieldView| #[trigger] known_values(c).contains_key(k) ==> exists|t:Ty| #[trigger] all_of_type(known_values(c)[k],t),
{
    let fs=c.registry.fields(); let names=fs.map_values(|p:(FieldView,Option<Ty>)|p.0);
    names.lemma_cardinality_of_set();
    assert forall|k:FieldView| #[trigger] known_values(c).contains_key(k) implies exists|t:Ty| #[trigger] all_of_type(known_values(c)[k],t) by {
        lemma_registry_named(fs,k); let i=choose|i:int| 0<=i<fs.len() && (#[trigger] fs[i]).0==k;
        let t=fs[i].1.unwrap_or(Ty::Str);
        assert forall|v:ValueView| #[trigger] known_values(c)[k].contains(v) implies value_ty(v)==t by {
            lemma_known_member(c,k,v);
            let j=choose|j:int| 0<=j<c.values@.len() && fs[(#[trigger] c.values@[j]).0.0 as int].0==k && c.values@[j].1@==v;
            assert(i==c.values@[j].0.0); assert(tagged(c,c.values@[j].0,c.values@[j].1));
        }
        assert(all_of_type(known_values(c)[k],t));
    }
}

pub(crate) open spec fn rule_ids(ids:Seq<RuleId>) -> Seq<nat> { crate::spec::analyzer::ids_of(ids) }
pub(crate) open spec fn valid_ids(a:PolicyAnalyzer,ids:Seq<RuleId>) -> bool {
    forall|i:int| 0<=i<ids.len() ==> ids[i].0<a.rules@.len()
}
impl View for RuleId { type V=nat; open(crate) spec fn view(&self)->nat { self.0 as nat } }

pub(crate) open spec fn pins(head:Seq<FlatHead<u64>>) -> encoding::NHead { head.map_values(|h:FlatHead<u64>|encoding::head_code(h)) }
pub(crate) open spec fn numeric_head_wf(h:Seq<FlatHead<u64>>) -> bool {
    1<=h.len()<=MAX_ARITY && forall|i:int| #![trigger h[i]] 0<=i<h.len() ==> (h[i] matches FlatHead::Constant(id) ==> id<=u32::MAX)
}
pub(crate) open spec fn selected_values(c:Constants,u:Universe) -> Option<Set<ValueView>> {
    match u { None=>None,Some(ids)=>Some((*ids)@.to_set().map(|id:u32|c.values@[id as int-1].1@)) }
}
pub(crate) open spec fn universes_wf(c:Constants,us:Universes) -> bool {
    us@.len()==MAX_ARITY && forall|i:int| 0<=i<us@.len() ==> match #[trigger] us[i] {
        None=>true, Some(ids)=>(*ids)@.no_duplicates() && forall|j:int| 0<=j<(*ids)@.len()
            ==> 0<(#[trigger] (*ids)@[j])<=c.values@.len() && c.values@[(*ids)@[j] as int-1].0==enc::field_at(i),
    }
}
/// On a record that carries the field, an absence test is a constant.
pub(crate) open spec fn total_test(t:FlatTest<u64>) -> FlatTest<u64> {
    match t { FlatTest::Atom { term: FlatTerm::Absent, positive, .. } => FlatTest::Bool(!positive), _ => t }
}
/// `p` is the lowered rule `p0` with every absence test replaced by its value on declared fields.
pub(crate) open spec fn total_of(p0:FlatPair<u64>,p:FlatPair<u64>) -> bool {
    &&& p.head@ == p0.head@ && p.regexes@ == p0.regexes@ && p.root == p0.root
    &&& p.tests@.len() == p0.tests@.len() && forall|i:int| 0<=i<p0.tests@.len() ==>
        #[trigger] p.tests@[i] == total_test(p0.tests@[i])
}
pub(crate) proof fn lemma_total_structural(p0:FlatPair<u64>,p:FlatPair<u64>)
    requires junco_core::flat::verify::structural_wf(p0), total_of(p0,p),
    ensures junco_core::flat::verify::structural_wf(p),
{
    assert forall|i:int| 0<=i<p.tests@.len() implies junco_core::flat::verify::test_wf(p.head@,#[trigger] p.tests@[i],i as nat) by {
        assert(junco_core::flat::verify::test_wf(p0.head@,p0.tests@[i],i as nat));
    }
}
pub(crate) open spec fn stored_rule_wf(c:Constants,us:Universes,r:StoredRule) -> bool {
    &&& fl::flattened(r.original@,r.flat@,c.registry.fields())
    &&& enc::lowering(r.flat@.source,r.lowered@,constant_book(c),rl::value_equality())
    &&& rl::compiled(r.original@,r.lowered@,c.registry.fields(),constant_book(c))
    &&& total_of(r.lowered@,r.numeric)
    &&& r.mode==r.original@.mode && junco_core::flat::verify::structural_wf(r.numeric)
    &&& r.numeric.head@.len()==MAX_ARITY && numeric_head_wf(r.numeric.head@)
    &&& super::verdict::source_codes_wf(c,r.numeric) && super::verdict::head_codes_wf(c,r.numeric.head@)
    &&& match r.constraint {
        Some(g)=>constraint_wf(g) && super::verdict::constraint_codes_wf(c,g@)
            && (forall|k:int| 0<=k<MAX_ARITY ==> #[trigger] g@[k]==head_register(r.numeric.head@[k]))
            && implementation::constraint_of(g@)==inclusion::head_constraint(pins(r.numeric.head@))
            && inclusion::satisfiable(ndomains(us),implementation::constraint_of(g@)),
        None=>!inclusion::satisfiable(ndomains(us),inclusion::head_constraint(pins(r.numeric.head@))),
    }
}
/// Declared domains, stored rule views, and the constants interned at each registered field.
pub open(crate) spec fn analyzer_view(a:PolicyAnalyzer) -> AnalyzerView {
    AnalyzerView{domains:a.declared@,known:known_values(a.constants),rules:a.rules@.map_values(|r:StoredRule| r.original@@)}
}
impl View for PolicyAnalyzer { type V=AnalyzerView; open(crate) spec fn view(&self)->AnalyzerView { analyzer_view(*self) } }
pub(crate) open spec fn domains_linked(a:PolicyAnalyzer) -> bool {
    let fs=a.constants.registry.fields();
    &&& domains_wf(a@.domains) && a@.domains.dom().subset_of(registry_names(fs))
    &&& forall|i:int| 0<=i<MAX_ARITY ==> if i<fs.len() {
        domain_at(a@.domains,fs[i].0)==selected_values(a.constants,#[trigger] a.universes[i])
    } else { (#[trigger] a.universes[i]) is None }
}
pub(crate) open spec fn view_links(a:PolicyAnalyzer)->bool {
    domains_linked(a) && encoding::domains_encoded(a@.domains,ndomains(a.universes),a.constants.registry.fields(),constant_book(a.constants))
}
/// The registry is the declared record type: typed, frozen, and exactly the searched fields.
pub(crate) open spec fn declared_wf(a:PolicyAnalyzer)->bool {
    let fs=a.constants.registry.fields();
    1<=fs.len() && (forall|i:int| 0<=i<fs.len() ==> (#[trigger] fs[i]).1 is Some)
        && a@.domains.dom()==registry_names(fs)
}
pub(crate) open spec fn analyzer_books_wf(a:PolicyAnalyzer)->bool {
    constants_wf(a.constants) && universes_wf(a.constants,a.universes) && view_links(a) && declared_wf(a)
        && forall|i:int| 0<=i<a.rules@.len() ==> stored_rule_wf(a.constants,a.universes,#[trigger] a.rules@[i])
}
/// Every stored rule and finite domain agrees with its numeric representation.
pub open(crate) spec fn analyzer_state_wf(a:PolicyAnalyzer)->bool { analyzer_books_wf(a) }
/// Construction starts with no rules, the declared record type, and its declared values.
pub open spec fn constructed_from(a:PolicyAnalyzer,fields:Seq<(&str,Ty)>,d:Domains)->bool {
    a@.rules.len()==0 && a.registry_view()==history_store::record::fields::declared_view(fields)
        && a@.domains==crate::spec::analyzer::typed_domains(history_store::record::fields::declared_view(fields),d@)
        && a@.known==declared_sets(a@.domains)
}

pub(crate) proof fn lemma_domains_correspond(a:PolicyAnalyzer)
    requires constants_wf(a.constants),universes_wf(a.constants,a.universes),domains_linked(a),
    ensures view_links(a),
{
    let c=a.constants; let fs=c.registry.fields(); let book=constant_book(c); let d=ndomains(a.universes);
    assert forall|k:FieldView| #[trigger] domain_at(a@.domains,k) is Some implies exists|i:int| 0<=i<fs.len() && (#[trigger] fs[i]).0==k by {
        lemma_registry_named(fs,k);
    }
    assert forall|i:int| 0<=i<d.len() implies {
        let decl=if i<fs.len(){domain_at(a@.domains,fs[i].0)}else{None};
        match (decl,#[trigger] d[i]) {
            (None,None)=>true, (Some(vs),Some(ns))=>!ns.contains(0) && forall|v:ValueView,id:u64| #[trigger] rl::value_receipt(book,enc::field_at(i),v,id) ==> (ns.contains(id as nat)==vs.contains(v)), _=>false,
        }
    } by {
        if let Some(ids)=a.universes[i] {
            let ns=codes((*ids)@); let vs=selected_values(c,a.universes[i]).unwrap(); let f=enc::field_at(i);
            lemma_codes((*ids)@);
            assert(!ns.contains(0)) by { if ns.contains(0) { let j=choose|j:int| 0<=j<(*ids)@.len() && (*ids)@[j] as nat==0; } }
            assert forall|v:ValueView,id:u64| #[trigger] rl::value_receipt(book,f,v,id) implies ns.contains(id as nat)==vs.contains(v) by {
                let j=choose|j:int| 0<=j<book[i].len() && book[i][j].0@==v && book[i][j].1==id;
                lemma_field_entry_source(c.values@,f,j);
                assert(c.values@[id as int-1]==(f,book[i][j].0));
                if ns.contains(id as nat) {
                    let n=choose|n:int| 0<=n<(*ids)@.len() && (*ids)@[n] as nat==id;
                    assert((*ids)@.to_set().contains(id as u32));
                } else if vs.contains(v) {
                    let x=choose|x:u32| (*ids)@.to_set().contains(x) && c.values@[x as int-1].1@==v;
                    let n=(*ids)@.index_of(x); assert((*ids)@[n]==x);
                    assert(c.values@[x as int-1].0==f); assert(x==id);
                }
            }
        }
    }
}

pub(crate) proof fn lemma_lowered_frame(a:Constants,b:Constants,r:Rule,flat:FlatRule<Value>,p:FlatPair<u64>)
    requires constants_wf(a),constants_wf(b),constants_frame(a,b),fl::flattened(r,flat,a.registry.fields()),
        flat.source.head@.len()==MAX_ARITY,enc::lowering(flat.source,p,constant_book(a),rl::value_equality()),
    ensures fl::flattened(r,flat,b.registry.fields()),enc::lowering(flat.source,p,constant_book(b),rl::value_equality()),
        rl::compiled(r,p,b.registry.fields(),constant_book(b)),
{
    fl::lemma_flattened_extension(r,flat,a.registry.fields(),b.registry.fields());
    lemma_constants_extend(a,b); enc::lemma_lowering_extends(flat.source,p,constant_book(a),constant_book(b),rl::value_equality());
}

pub(crate) proof fn lemma_state_frame(a:PolicyAnalyzer,b:PolicyAnalyzer)
    requires analyzer_state_wf(a),constants_wf(b.constants),constants_frame(a.constants,b.constants),
        b.universes==a.universes,b.rules==a.rules,b.declared==a.declared,
        b.constants.registry.fields()==a.constants.registry.fields(),
    ensures analyzer_state_wf(b),
{
    let c=a.constants; let e=b.constants; let fs=c.registry.fields(); let gs=e.registry.fields();
    assert forall|i:int| 0<=i<MAX_ARITY implies selected_values(c,a.universes[i])==selected_values(e,a.universes[i]) by {
        if let Some(ids)=a.universes[i] {
            lemma_set_map_equal((*ids)@.to_set(),|id:u32| c.values@[id as int-1].1@,|id:u32| e.values@[id as int-1].1@);
        }
    }
    assert forall|i:int| 0<=i<MAX_ARITY implies if i<gs.len(){domain_at(b@.domains,gs[i].0)==selected_values(e,#[trigger] b.universes[i])}else{(#[trigger] b.universes[i]) is None} by {
        if fs.len()<=i<gs.len() { lemma_registry_named(fs,gs[i].0); if registry_names(fs).contains(gs[i].0) {
            let k=choose|k:int| 0<=k<fs.len() && (#[trigger] fs[k]).0==gs[i].0; assert(gs[k].0==gs[i].0);
        } }
    }
    junco_core::compile::lemma_registry_monotone(fs,gs,MAX_ARITY as nat);
    assert(universes_wf(e,b.universes)); lemma_domains_correspond(b);
    assert forall|i:int| 0<=i<b.rules@.len() implies stored_rule_wf(e,b.universes,#[trigger] b.rules@[i]) by {
        let r=b.rules@[i]; assert(stored_rule_wf(c,a.universes,r));
        lemma_lowered_frame(c,e,r.original@,r.flat@,r.lowered@);
        super::verdict::lemma_lowered_payload(e,r.flat@.source,r.lowered@,r.numeric);
        if let Some(g)=r.constraint {
            assert forall|j:int| 0<=j<r.numeric.head@.len() implies g.0[j]@==head_register(r.numeric.head@[j]) by {
                assert(g@[j]==head_register(r.numeric.head@[j]));
            }
            super::verdict::lemma_head_payload(e,r.numeric.head@,g);
        }
    }
}
}
