//! Policy inclusion over records of a declared type: every record carries every declared
//! field. Queries use constrained search on the compiled numeric rules.

use alloc::{rc::Rc, string::String, vec::Vec};
use history_store::record::FieldRegistry;
use history_syntax::{Component, Head, MAX_ARITY, RegexExpr, Rule, RuleMode, Value};
use junco_core::flat::{FlatPair, FlatRule};
use junco_core::flatten::flatten_rule_parts;
use junco_core::limits::{Limits, Unmetered};
use junco_core::observation::ObservationWorld;
use junco_core::{CompileError, FlatEncoder, HistoryError, lower_flat};
use vstd::prelude::*;

use crate::constraint::{ConstId, Constraint, Universes};
use crate::native::NativeMap;
#[cfg(verus_keep_ghost)]
use crate::spec::analyzer as spec;
#[cfg(verus_keep_ghost)]
use crate::verify::{self as views, frontend::*, verdict::*};
#[cfg(verus_keep_ghost)]
use history_semantics::verify::refinement::search as paper;
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::*;
#[cfg(verus_keep_ghost)]
use junco_core::{
    compile::*,
    flat::FlatHead,
    spec::{questions::DomainsView, semantics as sem},
    verify::{encoding as enc, flatten as fl, record_language as rl},
};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpec;

mod domains;
mod ordered;
mod queries;
mod witness;
pub use domains::{DomainError, Domains};

#[verus_verify]
const GRAPH_BYTES: usize = 16 * 1024 * 1024;

verus! {
broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::lemma_seq_contains_after_push};

/// Stable rule index, tagged with the owner that issued it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(pub(crate) usize, pub(crate) u64);
impl RuleId {
    /// Zero-based index among the owner's rules.
    pub closed spec fn index(&self) -> nat { self.0 as nat }
    /// Identity of the analyzer that issued this id.
    pub closed spec fn owner(&self) -> u64 { self.1 }
    /// The public view of an id is its rule index.
    pub proof fn lemma_view_is_index(&self) ensures self@ == self.index(), {}
}
/// Every id belongs to this analyzer and selects one of its rules.
pub open spec fn ids_owned(a:&PolicyAnalyzer,ids:Seq<RuleId>) -> bool {
    forall|i:int| 0<=i<ids.len() ==> (#[trigger] ids[i]).owner()==a.owner() && ids[i].index()<a@.rules.len()
}
proof fn lemma_ids_owned_concat(a:&PolicyAnalyzer,xs:Seq<RuleId>,ys:Seq<RuleId>)
    ensures ids_owned(a,xs+ys)==(ids_owned(a,xs)&&ids_owned(a,ys)),
{
    if ids_owned(a,xs) && ids_owned(a,ys) {
        assert forall|i:int| 0<=i<(xs+ys).len() implies (#[trigger] (xs+ys)[i]).owner()==a.owner() && (xs+ys)[i].index()<a@.rules.len() by {
            if i<xs.len() { assert((xs+ys)[i]==xs[i]); } else { assert((xs+ys)[i]==ys[i-xs.len()]); }
        }
    }
    if ids_owned(a,xs+ys) {
        assert forall|i:int| 0<=i<xs.len() implies (#[trigger] xs[i]).owner()==a.owner() && xs[i].index()<a@.rules.len() by { assert((xs+ys)[i]==xs[i]); }
        assert forall|i:int| 0<=i<ys.len() implies (#[trigger] ys[i]).owner()==a.owner() && ys[i].index()<a@.rules.len() by { assert((xs+ys)[xs.len()+i]==ys[i]); }
    }
}
proof fn lemma_owned_valid(a:&PolicyAnalyzer,ids:Seq<RuleId>) requires ids_owned(a,ids),
    ensures valid_ids(*a,ids), forall|i:int| 0<=i<ids.len() ==> #[trigger] ids[i].0<a.rules@.len(),
{
    assert forall|i:int| 0<=i<ids.len() implies #[trigger] ids[i].0<a.rules@.len() by { assert(ids[i].index()==ids[i].0 as nat); }
}
fn excluded(id:RuleId,exclude:Option<RuleId>) -> (result:bool) ensures result==excluded_id(id,exclude),
{ match exclude { Some(other)=>id.0==other.0,None=>false } }

pub(crate) struct StoredRule {
    #[cfg(verus_keep_ghost)]
    pub(crate) original: Ghost<Rule>,
    #[cfg(verus_keep_ghost)]
    pub(crate) flat: Ghost<FlatRule<Value>>,
    /// The lowered rule before `make_total`.
    #[cfg(verus_keep_ghost)]
    pub(crate) lowered: Ghost<FlatPair<u64>>,
    pub(crate) numeric: FlatPair<u64>,
    pub(crate) constraint: Option<Constraint>,
    pub(crate) mode: RuleMode,
}
pub(crate) struct NumericDecision {
    pub(crate) inclusion: Inclusion,
    #[cfg(verus_keep_ghost)]
    pub(crate) outcome: Ghost<paper::Outcome>,
}
}

/// A present value. Fresh identifiers denote distinct unknown values within one field.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Symbolic {
    /// A known rule or finite-domain constant.
    Constant(Value),
    /// A present value unequal to all known constants at this field.
    Fresh(u64),
}
/// A symbolic record: one entry per declared field.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymbolicRecord(pub Vec<(String, Symbolic)>);
/// Tail witnesses have minimum history length. Policy witnesses are shortest in the
/// returned candidate's constant profile, for the rule whose coverage fails.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    /// The request whose heads are matched.
    pub candidate: SymbolicRecord,
    /// Preceding records, oldest first.
    pub history: Vec<SymbolicRecord>,
}
/// Result of a policy or tail inclusion query.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inclusion {
    /// Inclusion holds for all inputs in the declared domains.
    Holds,
    /// The symbolic history and candidate refute inclusion.
    Counterexample(Counterexample),
    /// A search hit its graph budget. No inclusion or refutation is claimed.
    Exhausted,
}

verus! {
#[derive(Clone, Copy)]
pub(crate) enum Slot { Constant(ConstId), Fresh(usize) }

/// Global positive ids index `values`; lookup is per coordinate so equal values in
/// different fields never share a code. Zero is the record codebook's missing-field code and names
/// nothing here.
pub(crate) struct Constants {
    pub(crate) registry: FieldRegistry,
    pub(crate) ids: Vec<NativeMap<Value,ConstId>>,
    pub(crate) values: Vec<(Component,Value)>,
}
impl Constants {
    pub(crate) fn with_registry(registry:FieldRegistry) -> (out:Self)
        requires registry.capacity_spec()==MAX_ARITY, registry_wf(registry.fields(),MAX_ARITY as nat),
        ensures constants_wf(out), out.values@.len()==0, out.registry==registry,
    {
        let mut ids: Vec<NativeMap<Value,ConstId>>=Vec::with_capacity(MAX_ARITY);
        while ids.len()<MAX_ARITY
            invariant ids.len()<=MAX_ARITY, forall|i:int| 0<=i<ids.len() ==> (#[trigger] ids@[i])@.len()==0,
            decreases MAX_ARITY-ids.len(),
        { ids.push(NativeMap::<Value,ConstId>::new()); }
        let out=Self{registry,ids,values:Vec::new()};
        assert forall|i:int| 0<=i<MAX_ARITY implies #[trigger] out.ids@[i]@==native_entries(out.values@,enc::field_at(i)) by {
            assert(native_entries(out.values@,enc::field_at(i)) =~= Seq::<(Value,u32)>::empty());
        }
        out
    }

    fn try_intern(&mut self, field:Component, value:&Value) -> (result:Result<ConstId,core::num::TryFromIntError>)
        requires book_wf(*old(self)), field.0<MAX_ARITY,
        ensures book_wf(*final(self)), constants_frame(*old(self),*final(self)), final(self).registry==old(self).registry,
            final(self).values@==old(self).values@ || final(self).values@==old(self).values@.push((field,*value)),
            constants_wf(*old(self)) && tagged(*old(self),field,*value) ==> constants_wf(*final(self)),
            result matches Ok(id) ==> stored_code(*final(self),field,*value,id),
            result is Err ==> *final(self)==*old(self) && old(self).values@.len()==u32::MAX &&
                forall|j:int| 0<=j<old(self).values@.len() && (#[trigger] old(self).values@[j]).0==field ==> old(self).values@[j].1@!=value@,
    {
        let ghost before=*self;
        let n=field.index();
        proof { junco_core::verify::keys::lemma_key_laws_value(); }
        if let Some(id)=self.ids[n].lookup(value) {
            proof {
                let m=self.ids@[n as int]@;
                let i=choose|i:int| 0<=i<m.len() && m[i].1==id && value.eq_spec(&m[i].0);
                lemma_field_entry_source(self.values@,field,i);
                assert(m[i].0==field_entries(self.values@,field)[i].0);
                assert(id==field_entries(self.values@,field)[i].1);
            }
            return Ok(id);
        }
        proof { lemma_lookup_miss(*self,field,*value); }
        let id=ConstId::try_from(self.values.len() as u64+1)?;
        self.values.push((field,value.clone()));
        self.ids[n].insert_fresh(value.clone(),id);
        proof { lemma_insert(before,*self,field,*value,id); }
        Ok(id)
    }
}

/// Rewrites a lowered rule for records that carry every declared field: an absence test is constant.
fn make_total(p: &mut FlatPair<u64>)
    ensures total_of(*old(p), *final(p)),
{
    let mut i = 0;
    while i < p.tests.len()
        invariant i <= p.tests@.len(), p.head@ == old(p).head@, p.regexes@ == old(p).regexes@, p.root == old(p).root,
            p.tests@.len() == old(p).tests@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] p.tests@[j] == total_test(old(p).tests@[j]),
            forall|j: int| i <= j < p.tests@.len() ==> #[trigger] p.tests@[j] == old(p).tests@[j],
        decreases p.tests@.len() - i,
    {
        let constant = match &p.tests[i] {
            junco_core::flat::FlatTest::Atom { term: junco_core::flat::FlatTerm::Absent, positive, .. } => Some(!*positive),
            _ => None,
        };
        if let Some(b) = constant { p.tests.set(i, junco_core::flat::FlatTest::Bool(b)); }
        i += 1;
    }
}

/// `lower_flat` may only intern constants appearing in its source. Its generic
/// encoder accepts every in-range slot; the caller recovers typing from flattening.
struct BorrowedEncoder<'a> {
    constants: &'a mut Constants,
    #[cfg(verus_keep_ghost)]
    initial: Ghost<Constants>,
    calls: Ghost<nat>,
}
impl<'a> FlatEncoder<Value> for BorrowedEncoder<'a> {
    open spec fn equality()->enc::Equality<Value>{rl::value_equality()}
    open spec fn domain()->enc::Domain<Value>{rl::value_domain()}
    closed spec fn maps(&self)->enc::Codebook<Value>{views::constant_book(*self.constants)}
    closed spec fn encoding_calls(&self)->nat{self.calls@}
    open spec fn obeys_encoding_spec(&self)->bool{true}
    open spec fn errors_are_non_invariant(&self)->bool{true}
    open spec fn errors_are_resource(&self)->bool{true}
    closed spec fn state_wf(&self)->bool{
        book_wf(*self.constants) && self.initial@.values@.is_prefix_of(self.constants.values@) && self.initial@.registry==self.constants.registry
            && self.constants.values@.len()<=self.calls@
    }
    #[verifier::prophetic]
    closed spec fn restoration(&self)->(enc::Codebook<Value>,bool){
        let c=mut_ref_future(self.constants);
        (views::constant_book(c),book_wf(c) && self.initial@.values@.is_prefix_of(c.values@) && self.initial@.registry==c.registry)
    }
    fn encode<L:Limits>(&mut self,field:Component,value:&Value,_limits:&mut L,_world:&mut ObservationWorld) -> (result:Result<u64,HistoryError>) {
        let ghost before=*self.constants;
        self.calls=Ghost(self.calls@+1);
        if field.index()>=MAX_ARITY {
            proof { enc::lemma_grows_by_refl(self.maps(),enc::only_value(field,*value)); }
            return Err(HistoryError::invalid_policy("component","constant coordinate outside book"));
        }
        let result=match self.constants.try_intern(field,value) {
            Ok(id)=>{ proof { lemma_stored_encoded(*self.constants,field,*value,id); } Ok(id as u64) },
            Err(_)=>Err(HistoryError::IdExhausted{domain:"constant"}),
        };
        proof {
            lemma_constants_maps(*self.constants); lemma_constants_extend(before,*self.constants);
            lemma_grows(before,*self.constants,field,*value);
        }
        result
    }
}
impl<'a> BorrowedEncoder<'a> {
    fn finish(self) requires self.state_wf(), ensures self.restoration()==(self.maps(),true), {}
}

/// Static policy analysis using one constrained inclusion search per candidate case.
pub struct PolicyAnalyzer {
    pub(crate) constants: Constants,
    pub(crate) universes: Universes,
    pub(crate) rules: Vec<StoredRule>,
    /// The flattened source of each stored rule, relowered when `>` queries reorder constants.
    pub(crate) flats: Vec<FlatRule<Value>>,
    pub(crate) owner: u64,
    #[cfg(verus_keep_ghost)]
    pub(crate) declared: Ghost<DomainsView>,
}
impl PolicyAnalyzer {
    /// The analyzer's rules, domains, and constant receipts agree.
    pub closed spec fn wf(&self)->bool{
        analyzer_state_wf(*self) && self.flats@.len()==self.rules@.len()
            && forall|i:int| 0<=i<self.rules@.len() ==> #[trigger] self.flats@[i]==self.rules@[i].flat@
    }
    /// Process-wide identity stamped on issued ids.
    pub closed spec fn owner(&self)->u64{self.owner}
    /// Stable coordinates and first-use types, including partially resolved inputs.
    pub closed spec fn registry_view(&self)->RegistryView{self.constants.registry.fields()}

    /// The registry is the declared record type, and every declared field is searched.
    pub proof fn lemma_declared(&self)
        requires self.wf(),
        ensures self@.domains.dom()==registry_names(self.registry_view()),
            forall|i:int| 0<=i<self.registry_view().len() ==> (#[trigger] self.registry_view()[i]).1 is Some,
    {}

    /// Even a failed registration cannot add an untyped or conflicting known value.
    pub proof fn lemma_known_registry(&self)
        requires self.wf(),
        ensures self@.known.dom()==registry_names(self.registry_view()),
            forall|k:FieldView,v:ValueView| self@.known.contains_key(k) && #[trigger] self@.known[k].contains(v)
                ==> registry_ty(self.registry_view()).contains_key(k) && registry_ty(self.registry_view())[k]==value_ty(v),
    {
        let c=self.constants; let fs=self.registry_view();
        assert forall|k:FieldView,v:ValueView| self@.known.contains_key(k) && #[trigger] self@.known[k].contains(v)
            implies registry_ty(fs).contains_key(k) && registry_ty(fs)[k]==value_ty(v) by {
            lemma_known_member(c,k,v);
            let j=choose|j:int| 0<=j<c.values@.len() && fs[(#[trigger] c.values@[j]).0.0 as int].0==k && c.values@[j].1@==v;
            let f=c.values@[j].0; assert(tagged(c,f,c.values@[j].1));
            lemma_registry_at(fs,MAX_ARITY as nat,f.0 as int);
        }
    }

    fn lower_parts(&mut self,mode:RuleMode,head:&Head,tail:&RegexExpr) -> (result:Result<(FlatPair<u64>,FlatRule<Value>,Ghost<FlatPair<u64>>),CompileError>)
        requires old(self).wf(),
        ensures ({ let r=Rule{mode,head:*head,tail:*tail,last:None}; let a=*old(self); let b=*final(self);
            &&& b.wf() && b.rules==a.rules && b.flats==a.flats && b.universes==a.universes && b.declared==a.declared && b.owner==a.owner
            &&& b@.rules==a@.rules && b@.domains==a@.domains && b.owner()==a.owner()
            &&& constants_frame(a.constants,b.constants) && b.constants.registry==a.constants.registry
            &&& fl::registry_from(a.registry_view(),b.registry_view(),r@)
            &&& spec::known_le(a@.known,b@.known) && spec::known_le(b@.known,spec::known_with(a@.known,spec::rule_known(r@)))
            &&& b.constants.values@.len()<=a.constants.values@.len()+MAX_ARITY+fl::regex_cost(tail@)
            &&& junco_core::verify::history_specs::no_invariant_compile_failure(result)
            &&& match result {
                Ok((p,flat,p0))=>b@.known==spec::known_with(a@.known,spec::rule_known(r@)) && sem::rule_wf(r@)
                    && fl::flattened(r,flat,b.registry_view()) && flat.source.head@.len()==MAX_ARITY
                    && enc::lowering(flat.source,p0@,views::constant_book(b.constants),rl::value_equality())
                    && rl::compiled(r,p0@,b.registry_view(),views::constant_book(b.constants)) && total_of(p0@,p)
                    && junco_core::flat::verify::structural_wf(p) && numeric_head_wf(p.head@) && p.head@.len()==MAX_ARITY
                    && source_codes_wf(b.constants,p) && head_codes_wf(b.constants,p.head@),
                Err(e)=>fl::compile_error(e,r@,a.registry_view(),a.registry_view().len()),
            }
        }),
    {
        let ghost r=Rule{mode,head:*head,tail:*tail,last:None}; let ghost before=*self;
        // Rules typecheck against the frozen record type: flatten against a copy, reject growth.
        let mut probe=self.constants.registry.copy();
        let declared=self.constants.registry.entries().len();
        proof { lemma_registry_from_self(self.registry_view(),r@); lemma_registry_growth(before.constants,self.constants,r); }
        let flat=match flatten_rule_parts(mode,head,tail,&mut probe,&mut Unmetered,&mut ObservationWorld) {
            Ok(flat)=>flat,
            Err(CompileError::FieldCapacity{field,..})=>return Err(CompileError::FieldCapacity{field,capacity:declared}),
            Err(e)=>return Err(e),
        };
        if probe.entries().len()>declared {
            proof { lemma_undeclared(self.registry_view(),probe.fields(),r@); }
            return Err(CompileError::FieldCapacity{field:probe.entries()[declared].0.clone(),capacity:declared});
        }
        proof { lemma_frozen(self.registry_view(),probe.fields()); }
        let lowered=self.lower_stage(&flat,Ghost(r));
        proof { lemma_growth_bound(before.constants,self.constants,r,flat); }
        let (numeric,lowered0)=lowered?;
        proof { lemma_rule_evidence(before.constants,self.constants,r,flat,lowered0@); }
        Ok((numeric,flat,lowered0))
    }

    /// Lowers a rule flattened against the current registry, interning its constants.
    pub(crate) fn lower_stage(&mut self,flat:&FlatRule<Value>,Ghost(r):Ghost<Rule>) -> (result:Result<(FlatPair<u64>,Ghost<FlatPair<u64>>),HistoryError>)
        requires analyzer_state_wf(*old(self)), fl::flattened(r,*flat,old(self).registry_view()), flat.source.head@.len()==MAX_ARITY,
        ensures ({ let a=*old(self); let b=*final(self);
            &&& analyzer_state_wf(b) && b.rules==a.rules && b.flats==a.flats && b.universes==a.universes
            &&& b.declared==a.declared && b.owner==a.owner
            &&& b.constants.registry==a.constants.registry && constants_frame(a.constants,b.constants)
            &&& enc::grows_by(views::constant_book(a.constants),views::constant_book(b.constants),enc::source_constants(flat.source))
            &&& b.constants.values@.len()<=a.constants.values@.len()+flat.source.head@.len()+flat.source.tests@.len()
            &&& junco_core::verify::history_specs::no_invariant_failure(result)
            &&& match result {
                Ok((p,p0))=>enc::lowering(flat.source,p0@,views::constant_book(b.constants),rl::value_equality())
                    && rl::compiled(r,p0@,b.registry_view(),views::constant_book(b.constants)) && total_of(p0@,p)
                    && junco_core::flat::verify::structural_wf(p) && numeric_head_wf(p.head@) && p.head@.len()==MAX_ARITY
                    && source_codes_wf(b.constants,p) && head_codes_wf(b.constants,p.head@),
                Err(e)=>sem::resource_error(e),
            }
        }),
    {
        let ghost before=*self;
        let ghost stage=self.constants;
        proof { lemma_constants_maps(stage); }
        let (lowered,Ghost(encoded))={
            let mut encoder=BorrowedEncoder{constants:&mut self.constants,
                #[cfg(verus_keep_ghost)] initial:Ghost(stage), calls:Ghost(stage.values@.len())};
            let lowered=lower_flat(&flat.source,&mut encoder,&mut Unmetered,&mut ObservationWorld);
            let ghost encoded=*encoder.constants;
            encoder.finish(); (lowered,Ghost(encoded))
        };
        proof {
            lemma_book_length_le(self.constants,encoded);
            lemma_typed_growth(stage,self.constants,r,*flat);
            lemma_state_frame(before,*self);
        }
        let mut numeric=lowered?;
        let ghost lowered0=numeric;
        make_total(&mut numeric);
        proof {
            lemma_total_structural(lowered0,numeric);
            lemma_lowered_payload(self.constants,flat.source,lowered0,numeric);
            assert forall|i:int| 0<=i<numeric.head@.len() implies ((#[trigger] numeric.head@[i]) matches FlatHead::Constant(id) ==> id<=u32::MAX) by {
                if let FlatHead::Constant(id)=numeric.head@[i] { assert(crate::verify::reconstruction::code_field(self.constants,enc::field_at(i),id as nat)); }
            }
        }
        Ok((numeric,Ghost(lowered0)))
    }

    /// Adds a well-scoped rule without renumbering existing ids. Type or capacity
    /// collisions leave prior rules unchanged. Only resolved fields and interned constants persist.
    pub fn add_rule(&mut self,rule:&Rule)->(result:Result<RuleId,CompileError>)
        requires old(self).wf(),
        ensures final(self).wf(), final(self).owner()==old(self).owner(), final(self)@.domains==old(self)@.domains,
            final(self).registry_view()==old(self).registry_view(),
            spec::known_le(old(self)@.known,final(self)@.known),
            spec::known_le(final(self)@.known,spec::known_with(old(self)@.known,spec::rule_known(rule@))),
            spec::known_count(final(self)@.known)<=spec::known_count(old(self)@.known)+MAX_ARITY+fl::regex_cost(rule@.tail),
            junco_core::verify::history_specs::no_invariant_compile_failure(result),
            result matches Ok(id) ==> final(self)@.known==spec::known_with(old(self)@.known,spec::rule_known(rule@))
                && final(self)@.rules==old(self)@.rules.push(rule@) && sem::rule_wf(rule@)
                && rule@.last is None
                && id.index()==old(self)@.rules.len() && id.owner()==final(self).owner() && id.owner()!=0,
            result matches Err(e) ==> final(self)@.rules==old(self)@.rules
                && ((e is Windowed && rule@.last is Some) || fl::compile_error(e,rule@,old(self).registry_view(),old(self).registry_view().len())),
            rule@.last is None && sem::rule_wf(rule@) && compatible(registry_ty(old(self).registry_view()),sem::rule_ty(rule@))
                && (registry_names(old(self).registry_view())+sem::rule_fields(rule@)).len()<=old(self).registry_view().len()
                ==> (result is Ok || (result matches Err(CompileError::Runtime(e)) && sem::resource_error(e))),
    {
        if rule.last.is_some() { return Err(CompileError::Windowed); }
        let ghost before=*self;
        let lowered=self.lower_parts(rule.mode,&rule.head,&rule.tail);
        proof { lemma_known_count(before.constants); lemma_known_count(self.constants); }
        #[allow(unused_variables, reason = "read only by proofs")]
        let (numeric,flat,lowered0)=lowered?;
        if self.owner==0 { return Err(CompileError::Runtime(HistoryError::IdExhausted{domain:"analyzer"})); }
        let constraint=Constraint::head(&numeric.head,&self.universes);
        proof { if let Some(g)=&constraint { lemma_head_payload(self.constants,numeric.head@,*g); } }
        let id=RuleId(self.rules.len(),self.owner);
        let ghost staged=*self;
        self.rules.push(StoredRule{
            #[cfg(verus_keep_ghost)] original:Ghost(*rule),
            #[cfg(verus_keep_ghost)] flat:Ghost(flat),
            #[cfg(verus_keep_ghost)] lowered:lowered0,
            numeric,constraint,mode:rule.mode,
        });
        self.flats.push(flat);
        proof {
            assert(self@.rules =~= before@.rules.push(rule@));
            assert forall|i:int| 0<=i<self.rules@.len() implies stored_rule_wf(self.constants,self.universes,#[trigger] self.rules@[i]) by {
                if i<staged.rules@.len(){assert(stored_rule_wf(staged.constants,staged.universes,staged.rules@[i]));}
            }
            assert forall|i:int| 0<=i<self.rules@.len() implies #[trigger] self.flats@[i]==self.rules@[i].flat@ by {
                if i<staged.rules@.len(){assert(staged.flats@[i]==staged.rules@[i].flat@);}
            }
        }
        Ok(id)
    }
}
}
