#![cfg(feature = "runtime")]

use history_store::Store;
use history_syntax::{Component, Record, Ty, Value};
use junco_core::{HistoryError, limits::Unmetered, observation::ObservationWorld};

#[test]
fn shared_byte_domains_do_not_share_field_types() {
    let strings = Store::new(&[("x", Ty::Str)]).unwrap();
    let integers = Store::new(&[("x", Ty::Int)]).unwrap();
    let s = Value::str("42");
    let text = strings
        .encode_record(
            &Record::new([("x", s.clone())]),
            &mut Unmetered,
            &mut ObservationWorld,
        )
        .unwrap();
    let number = integers
        .encode_record(
            &Record::new([("x", Value::int(42))]),
            &mut Unmetered,
            &mut ObservationWorld,
        )
        .unwrap();
    let bytes = integers.numeric_store();
    assert_eq!(bytes.validate_event(&text), Ok(()));
    assert_eq!(number.component(0), 42u64 + (1 << 63));
    assert_eq!(
        bytes.intern(
            Component(0),
            &s.to_bytes(),
            &mut Unmetered,
            &mut ObservationWorld
        ),
        Ok(text.component(0))
    );
    assert_ne!(text.component(0), number.component(0));
    assert_eq!(strings.fields(), [("x".into(), Some(Ty::Str))]);
    assert_eq!(integers.fields(), [("x".into(), Some(Ty::Int))]);
}

#[test]
fn typed_store_reports_missing_then_type_errors() {
    let store = Store::new(&[("z", Ty::Int)]).unwrap();
    let encode = |r: Record| store.encode_record(&r, &mut Unmetered, &mut ObservationWorld);
    encode(Record::new([("z", Value::int(1))])).unwrap();
    assert_eq!(
        encode(Record::new([("a", Value::int(1))])),
        Err(HistoryError::MissingField { field: "z".into() })
    );
    assert_eq!(
        encode(Record::new([("z", Value::str("s"))])),
        Err(HistoryError::FieldType {
            field: "z".into(),
            expected: Ty::Int,
            found: Ty::Str
        })
    );
    assert_eq!(store.fields(), [("z".into(), Some(Ty::Int))]);
}
