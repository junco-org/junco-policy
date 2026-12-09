//! Sparse record encoding against a declared record type, in one sorted scan.

use super::FieldRegistry;
use crate::store::Event as NumericEvent;
use history_syntax::{Component, MAX_ARITY, Record, Value};
use junco_core::{
    FieldResolver, FlatEncoder, HistoryError, limits::Limits, observation::ObservationWorld,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use {
    alloc::string::String,
    history_syntax::{spec::records::*, verify::records::lemma_first_field},
    junco_core::{
        compile::*,
        spec::semantics::{input_error, resource_error},
        verify::{encoding as enc, record_language as lang},
    },
    vstd::utf8::{encode_utf8, encode_utf8_decode_utf8},
};

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas,
    vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};

pub open spec fn numeric_values(n: NumericEvent) -> Seq<u64> {
    n@.map(|_: int, v: nat| v as u64)
}

/// Record subtyping: duplicates, then type conflicts in scan order, then the first missing
/// declared field in coordinate order. Undeclared fields are accepted and get no coordinate.
pub open spec fn encode_result(fields: RegistryView, book: enc::Codebook<Value>, record: Record,
    result: Result<NumericEvent,HistoryError>) -> bool {
    let ty = registry_ty(fields);
    let r = record@;
    &&& match result {
        Ok(n) => record_wf(record) && record_typed(fields, r)
            && lang::record_encoded(fields, book, r, numeric_values(n))
            && enc::event_representation(numeric_values(n), n@),
        Err(HistoryError::DuplicateField { field }) => !record_wf(record) && r.contains_key(field@),
        Err(HistoryError::FieldType { field, expected, found }) => ty.contains_key(field@)
            && ty[field@] == expected && r.contains_key(field@) && record_ty(r)[field@] == found
            && expected != found,
        Err(HistoryError::MissingField { field }) => registry_names(fields).contains(field@)
            && !r.contains_key(field@),
        Err(e) => resource_error(e),
    }
    &&& record_wf(record) && record_typed(fields, r) ==> (result matches Err(e) ==> !input_error(e))
}

// A name appearing before the current row must also appear immediately before it.
proof fn bytes_antisymmetric(a: Seq<u8>, b: Seq<u8>)
    requires bytes_le(a,b), bytes_le(b,a), ensures a == b, decreases a.len(),
{
    if a.len() > 0 {
        bytes_antisymmetric(a.drop_first(), b.drop_first());
        assert forall|j: int| 0 <= j < a.len() implies #[trigger] a[j] == b[j] by {
            if j > 0 { assert(a.drop_first()[j-1] == b.drop_first()[j-1]); }
        }
        assert(a =~= b);
    }
}

proof fn fresh_name(rows: Seq<(String, Value)>, i: int)
    requires fields_sorted(rows), 0 <= i < rows.len(), i == 0 || rows[i-1].0@ != rows[i].0@,
    ensures !fields_view(rows.take(i)).contains_key(rows[i].0@),
        forall|j: int| 0 <= j < i ==> (#[trigger] rows[j]).0@ != rows[i].0@,
{
    assert forall|j: int| 0 <= j < i implies (#[trigger] rows[j]).0@ != rows[i].0@ by {
        if j < i-1 && rows[j].0@ == rows[i].0@ {
            assert(field_le(rows[j].0@, rows[i-1].0@));
            assert(field_le(rows[i-1].0@, rows[i].0@));
            bytes_antisymmetric(encode_utf8(rows[i].0@), encode_utf8(rows[i-1].0@));
            encode_utf8_decode_utf8(rows[i].0@); encode_utf8_decode_utf8(rows[i-1].0@);
        }
    }
    let names = field_names(rows.take(i));
    assert forall|j: int| 0 <= j < i implies #[trigger] names[j] != rows[i].0@ by { assert(names[j] == rows[j].0@); }
    names.to_set_ensures();
}

proof fn push_row(rows: Seq<(String,Value)>, row: (String,Value))
    requires !fields_view(rows).contains_key(row.0@), field_names(rows).no_duplicates(),
    ensures fields_view(rows.push(row)) == fields_view(rows).insert(row.0@, row.1@),
        field_names(rows.push(row)).no_duplicates(),
{
    let f = row.0@;
    let names = field_names(rows);
    names.to_set_ensures();
    assert(field_names(rows.push(row)) =~= names.push(f));
    assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] rows.push(row)[j]).0@ != f by { assert(names[j] == rows[j].0@); }
    lemma_first_field(rows.push(row), rows.len() as int, f);
    assert forall|g: FieldView| g != f implies #[trigger] rows_at(rows.push(row), g) == rows_at(rows, g) by {
        rows.lemma_filter_push(row, named::<Value>(g));
    }
    assert(names.push(f).to_set() =~= names.to_set().insert(f)) by {
        names.push(f).to_set_ensures();
        assert forall|g: FieldView| #[trigger] names.push(f).contains(g) implies names.contains(g) || g == f by {
            let j = names.push(f).index_of(g);
            if j < names.len() { assert(names[j] == g); }
        }
        assert forall|g: FieldView| #[trigger] names.contains(g) implies names.push(f).contains(g) by {
            assert(names.push(f)[names.index_of(g)] == g);
        }
    }
    assert forall|g: FieldView| g != f && #[trigger] fields_view(rows).contains_key(g) implies
        fields_view(rows.push(row))[g] == fields_view(rows)[g] by { assert(rows_at(rows.push(row), g) == rows_at(rows, g)); }
    assert(fields_view(rows.push(row)) =~= fields_view(rows).insert(f,row.1@));
}

proof fn encode_slot(fields: RegistryView, book: enc::Codebook<Value>, r: RecordView, slots: Seq<u64>,
    c: Component, v: Value, id: u64)
    requires registry_wf(fields,book.len()), c.0 < fields.len(), lang::record_encoded(fields,book,r,slots),
        enc::encoded(book,lang::value_equality(),c,v,id),
    ensures lang::record_encoded(fields,book,r.insert(fields[c.0 as int].0,v@),slots.update(c.0 as int,id)),
{
    let f = fields[c.0 as int].0;
    let s = r.insert(f,v@); let out = slots.update(c.0 as int,id);
    let j = choose|j: int| 0 <= j < book[c.0 as int].len() && (#[trigger] book[c.0 as int][j]).1 == id
        && lang::value_equality()(c,v,book[c.0 as int][j].0);
    assert(lang::value_receipt(book,c,v@,id));
    assert forall|k: int| 0 <= k < slots.len() implies lang::sparse_slot(fields,book,s,k,#[trigger] out[k]) by {
        assert(lang::sparse_slot(fields,book,r,k,slots[k]));
        if k != c.0 && k < fields.len() { assert(fields[k].0 != f); }
    }
}

#[expect(clippy::collapsible_if, reason = "Pinned Verus does not support let chains.")]
pub(crate) fn encode_record<M: FlatEncoder<Value>, L: Limits>(reg: &FieldRegistry, encoder: &mut M,
    record: &Record, limits: &mut L, world: &mut ObservationWorld) -> (result: Result<NumericEvent,HistoryError>)
    requires registry_wf(reg.fields(),reg.capacity_spec()),
        old(encoder).state_wf(), encoder_wf(*old(encoder)), old(encoder).errors_are_resource(),
        old(encoder).maps().len() == reg.capacity_spec(),
        M::domain() == lang::value_domain(), M::equality() == lang::value_equality(),
    ensures final(encoder).state_wf(), encoder_wf(*final(encoder)), final(encoder).errors_are_resource(),
        final(encoder).restoration() == old(encoder).restoration(),
        final(encoder).maps().len() == old(encoder).maps().len(), enc::extends(old(encoder).maps(),final(encoder).maps(),M::equality()),
        encode_result(reg.fields(),final(encoder).maps(),*record,result),
{
    let width = reg.capacity();
    let rows = record.fields();
    let entries = reg.entries();
    let mut slots = [0u64; MAX_ARITY];
    let ghost fields = reg.fields(); let ghost initial = encoder.maps();
    proof {
        assert(fields_view(rows@.take(0)) =~= Map::empty());
        assert(field_names(rows@.take(0)) =~= Seq::empty());
        assert(lang::record_encoded(fields,initial,fields_view(rows@.take(0)),slots@.take(width as int)));
    }
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), rows@ == record.field_seq(), fields_sorted(rows@),
            fields == reg.fields(), width == reg.capacity_spec(), registry_wf(fields,width as nat),
            entries@ == reg.rows(), super::fields_view_of(entries@) == fields,
            initial == old(encoder).maps(), initial.len() == width, encoder.maps().len() == width,
            encoder.state_wf(), encoder_wf(*encoder), encoder.errors_are_resource(),
            encoder.restoration() == old(encoder).restoration(), enc::extends(initial,encoder.maps(),M::equality()),
            M::domain() == lang::value_domain(), M::equality() == lang::value_equality(),
            field_names(rows@.take(i as int)).no_duplicates(),
            compatible(registry_ty(fields),record_ty(fields_view(rows@.take(i as int)))),
            lang::record_encoded(fields,encoder.maps(),fields_view(rows@.take(i as int)),slots@.take(width as int)),
        decreases rows.len() - i,
    {
        let row = &rows[i]; let name = row.0.as_str();
        let ghost book = encoder.maps(); let ghost prefix = rows@.take(i as int);
        if i > 0 && rows[i-1].0.as_str() == name {
            proof {
                assert(field_names(rows@)[i as int] == name@ && field_names(rows@)[i-1] == name@);
                field_names(rows@).to_set_ensures();
            }
            return Err(HistoryError::DuplicateField { field: row.0.clone() });
        }
        let ghost s = fields_view(rows@.take(i+1));
        proof {
            fresh_name(rows@,i as int); lemma_first_field(rows@,i as int,name@);
            assert(prefix.push(*row) =~= rows@.take(i+1));
            push_row(prefix,*row);
            assert(record_ty(s) =~= record_ty(fields_view(prefix)).insert(name@,value_ty(row.1@)));
        }
        match reg.find(name) {
            None => {
                // An undeclared field has no coordinate: the row is unchanged.
                proof {
                    assert(!registry_ty(fields).contains_key(name@));
                    assert forall|k: int| 0 <= k < width implies
                        lang::sparse_slot(fields,encoder.maps(),s,k,#[trigger] slots@.take(width as int)[k]) by {
                        assert(lang::sparse_slot(fields,encoder.maps(),fields_view(prefix),k,slots@.take(width as int)[k]));
                        if k < fields.len() { lemma_registry_at(fields,width as nat,k); }
                    }
                }
            },
            Some(c) => {
                proof { lemma_registry_at(fields,width as nat,c as int); }
                let found = row.1.ty();
                if let Some(expected) = entries[c].1 {
                    if expected != found {
                        return Err(HistoryError::FieldType { field: row.0.clone(), expected, found });
                    }
                }
                let encoded = encoder.encode(Component(c as u8),&row.1,limits,world);
                proof { enc::lemma_extends_transitive(initial,book,encoder.maps(),M::equality()); }
                #[allow(clippy::question_mark, reason = "the extension proof precedes the error return")]
                let id = match encoded {
                    Ok(id) => id,
                    Err(e) => return Err(e),
                };
                let ghost old_slots = slots@.take(width as int);
                slots[c] = id;
                proof {
                    lang::lemma_record_extends(fields,fields,book,encoder.maps(),fields_view(prefix),old_slots);
                    encode_slot(fields,encoder.maps(),fields_view(prefix),old_slots,Component(c as u8),row.1,id);
                    assert(slots@.take(width as int) =~= old_slots.update(c as int,id));
                }
            },
        }
        i += 1;
    }
    proof { assert(rows@.take(i as int) =~= rows@); }
    let mut c = 0;
    while c < entries.len()
        invariant c <= entries.len(), rows@ == record.field_seq(), fields_sorted(rows@),
            field_names(rows@).no_duplicates(), compatible(registry_ty(fields),record_ty(record@)),
            fields == reg.fields(), width == reg.capacity_spec(), registry_wf(fields,width as nat),
            entries@ == reg.rows(), super::fields_view_of(entries@) == fields,
            initial == old(encoder).maps(), initial.len() == width, encoder.maps().len() == width,
            encoder.state_wf(), encoder_wf(*encoder), encoder.errors_are_resource(),
            encoder.restoration() == old(encoder).restoration(), enc::extends(initial,encoder.maps(),M::equality()),
            lang::record_encoded(fields,encoder.maps(),record@,slots@.take(width as int)),
            forall|k: int| 0 <= k < c ==> slots@[k] != 0,
        decreases entries.len() - c,
    {
        if slots[c] == 0 {
            proof {
                assert(lang::sparse_slot(fields,encoder.maps(),record@,c as int,slots@.take(width as int)[c as int]));
                lemma_registry_at(fields,width as nat,c as int);
            }
            return Err(HistoryError::MissingField { field: entries[c].0.clone() });
        }
        c += 1;
    }
    let n = NumericEvent::from_encoded(&slots[..width]);
    proof {
        assert forall|f: FieldView| registry_names(fields).contains(f) implies #[trigger] record@.contains_key(f) by {
            lemma_registry_named(fields,f);
            let k = choose|k: int| 0 <= k < fields.len() && (#[trigger] fields[k]).0 == f;
            assert(lang::sparse_slot(fields,encoder.maps(),record@,k,slots@.take(width as int)[k]));
        }
        assert(numeric_values(n) =~= slots@.take(width as int));
    }
    Ok(n)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::Store;
    use history_syntax::Ty;
    use junco_core::limits::Unmetered;

    #[test]
    fn duplicate_wins_before_type_and_missing_field() {
        let store = Store::new(&[("a", Ty::Int), ("b", Ty::Int)]).unwrap();
        let declared = [
            (alloc::string::String::from("a"), Some(Ty::Int)),
            (alloc::string::String::from("b"), Some(Ty::Int)),
        ];
        let encode = |row: Record| store.encode_record(&row, &mut Unmetered, &mut ObservationWorld);
        assert!(matches!(
            encode(Record::new([("a", Value::int(1)), ("a", Value::str("x"))])),
            Err(HistoryError::DuplicateField { field }) if field == "a"
        ));
        assert!(matches!(
            encode(Record::new([("a", Value::str("x"))])),
            Err(HistoryError::FieldType { field, expected: Ty::Int, found: Ty::Str }) if field == "a"
        ));
        assert!(matches!(
            encode(Record::new([("a", Value::int(1))])),
            Err(HistoryError::MissingField { field }) if field == "b"
        ));
        assert!(
            encode(Record::new([
                ("a", Value::int(1)),
                ("b", Value::int(2)),
                ("z", Value::str("extra")),
            ]))
            .is_ok()
        );
        assert_eq!(store.fields(), declared);
    }

    #[test]
    fn byte_limit_fails_without_changing_the_declared_type() {
        use junco_core::limits::LimitError;
        struct NoMemory;
        impl Limits for NoMemory {
            fn checkpoint(&mut self) -> Result<(), LimitError> {
                Ok(())
            }
            fn publication_checkpoint(&mut self) -> Result<(), LimitError> {
                Ok(())
            }
            fn enforce_memory(&mut self) -> Result<(), LimitError> {
                Err(LimitError::MemoryLimitExceeded { usage: 1, limit: 0 })
            }
        }
        let store = Store::new(&[("a", Ty::Str), ("z", Ty::Int)]).unwrap();
        let row = Record::new([
            ("a", Value::str("unique-byte-limit-regression")),
            ("z", Value::int(2)),
        ]);
        assert!(matches!(
            store.encode_record(&row, &mut NoMemory, &mut ObservationWorld),
            Err(HistoryError::Limit(_))
        ));
        assert_eq!(
            store.fields(),
            [
                (alloc::string::String::from("a"), Some(Ty::Str)),
                (alloc::string::String::from("z"), Some(Ty::Int)),
            ]
        );
    }
}
