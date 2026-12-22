use super::*;
use alloc::{borrow::ToOwned, string::String};
#[cfg(verus_keep_ghost)]
use history_syntax::spec::records::{FieldView, ValueView, value_ty};
use history_syntax::{Ty, Value};
#[cfg(verus_keep_ghost)]
use junco_core::spec::questions::{DomainsView, all_of_type, domains_wf};

mod initialize;

type Entries = Vec<(Value, ())>;
type Row = (String, Entries);

/// The fields that must be present, and the values each may take.
/// Fields not declared here may be absent or have any value of their registered type.
#[verus_verify]
#[derive(Clone, Debug)]
pub struct Domains(Declarations);

#[verus_verify]
struct Declarations {
    rows: Vec<Row>,
    #[cfg(verus_keep_ghost)]
    declared: Ghost<DomainsView>,
}

impl core::fmt::Debug for Declarations {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.rows.fmt(f)
    }
}

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::set::group_set_lemmas,
    vstd::map::group_map_lemmas, vstd::std_specs::vec::group_vec_axioms,
    Seq::to_set_ensures};

/// Why a finite domain could not be installed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DomainError {
    /// A ninth distinct field was declared.
    Capacity,
    /// The declaration contained no values.
    Empty,
    /// A value has a different type from the others or from the previous declaration.
    Mixed,
}

#[cfg(verus_keep_ghost)]
impl View for Domains {
    type V = DomainsView;
    closed spec fn view(&self) -> DomainsView { self.0.declared@ }
}

spec fn names(rows: Seq<Row>) -> Seq<FieldView> { rows.map_values(|r: Row| r.0@) }
spec fn vals(es: Seq<(Value, ())>) -> Seq<ValueView> { es.map_values(|p: (Value, ())| p.0@) }

spec fn row_ok(es: Seq<(Value, ())>) -> bool {
    &&& es.len() > 0
    &&& vals(es).no_duplicates()
    &&& all_of_type(vals(es).to_set(), value_ty(es[0].0@))
}

spec fn rows_ok(rows: Seq<Row>, d: DomainsView) -> bool {
    &&& rows.len() <= MAX_ARITY
    &&& names(rows).no_duplicates()
    &&& names(rows).to_set() == d.dom()
    &&& forall|i: int| 0 <= i < rows.len() ==> {
        let row = #[trigger] rows[i];
        row_ok(row.1@) && d[row.0@] == Some(vals(row.1@).to_set())
    }
}

proof fn rows_wf(rows: Seq<Row>, d: DomainsView)
    requires rows_ok(rows, d),
    ensures domains_wf(d), d.dom().len() == rows.len(),
{
    names(rows).unique_seq_to_set();
    assert forall|k: FieldView| #[trigger] d.contains_key(k) implies match d[k] {
        Some(vs) => vs.len() > 0 && (exists|t: Ty| #[trigger] all_of_type(vs,t)), None => true,
    } by {
        let i = names(rows).lemma_contains_to_index(k);
        let es = rows[i].1@;
        assert(rows[i].0@ == k);
        assert(d[k] == Some(vals(es).to_set()));
        vals(es).unique_seq_to_set();
        assert(all_of_type(vals(es).to_set(),value_ty(es[0].0@)));
        assert(all_of_type(d[k].unwrap(), value_ty(es[0].0@)));
        assert(exists|t: Ty| #[trigger] all_of_type(d[k].unwrap(), t));
    }
}

impl Declarations {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool { rows_ok(self.rows@, self.declared@) }
}

impl Clone for Declarations {
    fn clone(&self) -> Self
    {
        proof { use_type_invariant(self); }
        let mut rows: Vec<Row> = Vec::with_capacity(self.rows.len());
        let mut i = 0;
        while i < self.rows.len()
            invariant i == rows.len(), i <= self.rows.len(), self.inv(),
                forall|k: int| 0 <= k < i ==> (#[trigger] rows@[k]).0@ == self.rows@[k].0@
                    && rows@[k].1@ == self.rows@[k].1@,
            decreases self.rows.len() - i,
        {
            let row = &self.rows[i];
            let mut es = Vec::with_capacity(row.1.len());
            let mut j = 0;
            while j < row.1.len()
                invariant j == es.len(), j <= row.1.len(), es@ == row.1@.take(j as int),
                decreases row.1.len() - j,
            {
                let entry = &row.1[j];
                es.push((entry.0.clone(), entry.1));
                assert(es@[j as int] == row.1@[j as int]);
                assert(es@ =~= row.1@.take(j + 1));
                j += 1;
            }
            assert(es@ =~= row.1@);
            rows.push((row.0.clone(), es));
            i += 1;
        }
        assert(names(rows@) =~= names(self.rows@));
        Self { rows, #[cfg(verus_keep_ghost)] declared: self.declared }
    }
}

impl Domains {

    /// Declare no finite fields.
    pub fn infinite() -> (out: Self)
        ensures out@ == Map::<FieldView, Option<Set<ValueView>>>::empty(), domains_wf(out@),
    {
        let rows = Vec::new();
        let ghost empty = Map::<FieldView, Option<Set<ValueView>>>::empty();
        assert(names(rows@).to_set() =~= empty.dom());
        proof { rows_wf(rows@, empty); }
        Self(Declarations { rows, #[cfg(verus_keep_ghost)] declared: Ghost(empty) })
    }

    /// Replace the finite domain of `field`, retaining the first occurrence of each value.
    /// Once declared, a field cannot change type, even when its values are replaced.
    pub fn with_domain(self, field: &str, values: &[Value]) -> (out: Result<Self, DomainError>)
        ensures ({
            let set = values@.map_values(|v: Value| v@).to_set();
            let t = value_ty(values@[0]@);
            let mixed = !all_of_type(set,t) || (self@.contains_key(field@)
                && !all_of_type(self@[field@].unwrap(),t));
            match out {
                Ok(d) => values@.len() > 0 && !mixed && domains_wf(d@)
                    && d@ == self@.insert(field@, Some(set)),
                Err(DomainError::Empty) => values@.len() == 0,
                Err(DomainError::Capacity) => values@.len() > 0 && !self@.contains_key(field@)
                    && self@.dom().len() == MAX_ARITY,
                Err(DomainError::Mixed) => values@.len() > 0 && mixed,
            }
        }),
    {
        proof { use_type_invariant(&self.0); rows_wf(self.0.rows@,self@); }
        if values.is_empty() { return Err(DomainError::Empty); }
        let ty = values[0].ty();
        let mut i = 0;
        while i < self.0.rows.len() && self.0.rows[i].0.as_str() != field
            invariant rows_ok(self.0.rows@,self@), i <= self.0.rows.len(),
                self@.dom().len() == self.0.rows.len(), values.len() > 0, ty == value_ty(values@[0]@),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.0.rows@[j]).0@ != field@,
            decreases self.0.rows.len() - i,
        {
            i += 1;
        }
        let ghost old_rows = self.0.rows@;
        let ghost old_d = self@;
        proof {
            if i < old_rows.len() { assert(names(old_rows)[i as int] == field@); }
            else { assert(!names(old_rows).contains(field@)) by {
                if names(old_rows).contains(field@) { let j = names(old_rows).lemma_contains_to_index(field@); assert(old_rows[j].0@ == field@); }
            } }
        }
        if i < self.0.rows.len() {
            let es = &self.0.rows[i].1;
            if es[0].0.ty() != ty {
                assert(vals(es@)[0] == es@[0].0@);
                assert(vals(es@).to_set().contains(es@[0].0@));
                assert(old_d[field@] == Some(vals(es@).to_set()));
                return Err(DomainError::Mixed);
            }
        } else if i == MAX_ARITY { return Err(DomainError::Capacity); }
        #[allow(clippy::question_mark, reason = "propagate the exact domain error without a From conversion in the proof")]
        let entries = match unique_values(values, ty) { Ok(es) => es, Err(e) => return Err(e) };
        let mut rows = self.0.rows;
        if i < rows.len() { rows[i].1 = entries; }
        else { rows.push((field.to_owned(), entries)); }
        let ghost d = old_d.insert(field@, Some(vals(entries@).to_set()));
        proof {
            if i < old_rows.len() { assert(names(rows@) =~= names(old_rows)); }
            else {
                assert(names(rows@) =~= names(old_rows).push(field@));
                names(old_rows).lemma_push_to_set_commute(field@);
            }
            assert forall|j: int| 0 <= j < rows.len() implies {
                let row = #[trigger] rows@[j];
                row_ok(row.1@) && d[row.0@] == Some(vals(row.1@).to_set())
            } by {
                if j != i {
                    assert(old_rows[j].0@ != field@) by {
                        assert(names(old_rows)[j] == old_rows[j].0@);
                        if i < old_rows.len() { assert(names(old_rows)[i as int] == field@); }
                    }
                }
            }
            assert(names(rows@).no_duplicates());
            assert(names(rows@).to_set() =~= d.dom());
            rows_wf(rows@, d);
        }
        Ok(Self(Declarations { rows, #[cfg(verus_keep_ghost)] declared: Ghost(d) }))
    }
}

fn unique_values(values: &[Value], t: Ty) -> (out: Result<Entries, DomainError>)
    requires values@.len() > 0, value_ty(values@[0]@) == t,
    ensures match out {
        Ok(es) => row_ok(es@) && vals(es@).to_set() == values@.map_values(|v: Value| v@).to_set()
            && all_of_type(vals(es@).to_set(),t),
        Err(e) => e == DomainError::Mixed && !all_of_type(values@.map_values(|v: Value| v@).to_set(),t),
    },
{
    let mut table = NativeMap::<Value, ()>::new();
    let ghost input = values@.map_values(|v: Value| v@);
    let mut i = 0;
    proof { junco_core::verify::keys::lemma_key_laws_value(); }
    while i < values.len()
        invariant i <= values.len(), input == values@.map_values(|v: Value| v@),
            values.len() > 0, t == value_ty(values@[0]@),
            junco_core::spec::hypotheses::key_laws::<Value>(),
            vals(table@).no_duplicates(), vals(table@).to_set() == input.take(i as int).to_set(),
            all_of_type(vals(table@).to_set(),t),
        decreases values.len() - i,
    {
        let v = &values[i];
        assert(input[i as int] == v@);
        if v.ty() != t {
            assert(input.to_set().contains(v@));
            assert(!all_of_type(input.to_set(),t));
            return Err(DomainError::Mixed);
        }
        let ghost prev = vals(table@);
        let found = table.find(v);
        if found.is_none() {
            assert(!prev.contains(v@)) by {
                if prev.contains(v@) { let j = prev.lemma_contains_to_index(v@); assert(table@[j].0@ == v@); }
            }
            table.insert_fresh(v.clone(), ());
            proof { assert(vals(table@) =~= prev.push(v@)); prev.lemma_push_to_set_commute(v@); }
        } else { assert(prev[found.unwrap() as int] == v@); }
        proof {
            assert(input.take(i + 1) =~= input.take(i as int).push(v@));
            input.take(i as int).lemma_push_to_set_commute(v@);
        }
        i += 1;
    }
    proof {
        assert(input.take(i as int) =~= input);
        assert(input.contains(input[0]));
        assert(input.to_set().contains(input[0]));
        assert(vals(table@).to_set().contains(input[0]));
        assert(vals(table@).contains(input[0]));
        assert(vals(table@)[0] == table@[0].0@);
        assert(vals(table@).to_set().contains(table@[0].0@));
        assert(value_ty(table@[0].0@) == t);
    }
    Ok(table.into_entries())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replacing_a_domain_keeps_its_type_and_coordinate() {
        let domains = Domains::infinite()
            .with_domain("a", &[1.into()])
            .unwrap()
            .with_domain("b", &[2.into()])
            .unwrap();
        assert_eq!(
            domains.clone().with_domain("a", &["x".into()]).unwrap_err(),
            DomainError::Mixed
        );
        let analyzer = PolicyAnalyzer::new(
            &[("a", Ty::Int), ("b", Ty::Int)],
            domains
                .with_domain("a", &[3.into(), 2.into(), 3.into()])
                .unwrap(),
        )
        .unwrap();
        assert_eq!(
            analyzer.constants.values,
            [
                (Component(0), 3.into()),
                (Component(0), 2.into()),
                (Component(1), 2.into())
            ]
        );
        assert_eq!(analyzer.universes[0].as_deref().unwrap().as_slice(), [1, 2]);
        assert_eq!(analyzer.universes[1].as_deref().unwrap().as_slice(), [3]);
    }
}
