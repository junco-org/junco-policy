//! Record values share the numeric byte interner; only the proof keeps representatives.

use crate::store::HistoryStore;
#[cfg(verus_keep_ghost)]
use crate::store::{
    ByteBindingReceipt, lemma_byte_binding_reuse, lemma_byte_binding_separation,
    verify::{
        byte_binding_result, lemma_byte_binding_pair_facts, numeric_store_wf, singleton_store,
    },
};
use alloc::string::String;
use history_syntax::{Component, Ty, Value};
#[cfg(verus_keep_ghost)]
use history_syntax::{
    MAX_ARITY,
    spec::records::{ValueView, lemma_value_bytes_injective, value_bytes},
};
#[cfg(verus_keep_ghost)]
use junco_core::compile::RegistryView;
#[cfg(verus_keep_ghost)]
use junco_core::verify::{
    encoding as enc,
    record_language::{int_ordered, value_domain, value_equality, value_order},
};
use junco_core::{
    compile::FlatEncoder, errors::HistoryError, limits::Limits, observation::ObservationWorld,
};
use vstd::prelude::*;

verus! {

broadcast use vstd::seq::group_seq_lemmas;

pub(crate) struct ByteBook {
    #[cfg(verus_keep_ghost)]
    ints: Ghost<Seq<bool>>,
    #[cfg(verus_keep_ghost)]
    rows: Ghost<enc::Codebook<Value>>,
    #[cfg(verus_keep_ghost)]
    receipts: Tracked<Map<(int, int), ByteBindingReceipt>>,
}

/// Order-preserving id of an integer: `v + 2^63`, so `i64::MIN` alone would collide with the absent id `0`.
pub(crate) open spec fn int_code(v: i64) -> u64 { (v as int + 0x8000_0000_0000_0000) as u64 }

impl ByteBook {
    pub(crate) closed spec fn maps(&self) -> enc::Codebook<Value> { self.rows@ }

    /// Coordinates whose ids are integer codes rather than interned bytes; fixed at construction.
    pub(crate) closed spec fn ints(&self) -> Seq<bool> { self.ints@ }

    /// The integer coordinates are exactly the `Int`-declared fields.
    pub(crate) open spec fn typed(&self, fields: RegistryView) -> bool {
        self.ints().len() == fields.len()
            && forall|k: int| 0 <= k < fields.len() ==> self.ints()[k] == ((#[trigger] fields[k]).1 == Some(Ty::Int))
    }

    pub(crate) closed spec fn canonical(&self) -> bool {
        forall|f: int, i: int| #![trigger self.rows@[f][i]]
            0 <= f < self.rows@.len() && 0 <= i < self.rows@[f].len() && self.ints@[f] ==>
            (self.rows@[f][i].0@ matches ValueView::Int(v) && v > i64::MIN && self.rows@[f][i].1 == int_code(v))
    }

    pub(crate) open spec fn empty(capacity: nat) -> enc::Codebook<Value> {
        Seq::new(capacity, |_: int| Seq::empty())
    }

    pub(crate) closed spec fn has_receipts(&self, capacity: nat) -> bool {
        forall|f: int, i: int| #![trigger self.rows@[f][i]]
            0 <= f < self.rows@.len() && 0 <= i < self.rows@[f].len() && !self.ints@[f] ==> {
            let (v, id) = self.rows@[f][i];
            self.receipts@.contains_key((f, i)) && byte_binding_result(&*singleton_store(capacity),
                f, value_bytes(v@), id, self.receipts@[(f, i)])
        }
    }

    pub(crate) open(crate) spec fn wf(&self, capacity: nat) -> bool {
        self.maps().len() == capacity && self.ints().len() == capacity
            && enc::maps_wf(self.maps(), value_equality(), value_domain())
            && self.has_receipts(capacity) && self.canonical()
    }

    pub(crate) fn new(_capacity: usize, Ghost(ints): Ghost<Seq<bool>>) -> (book: Self)
        requires 1 <= _capacity <= MAX_ARITY, ints.len() == _capacity,
        ensures book.wf(_capacity as nat), book.maps() == Self::empty(_capacity as nat), book.ints() == ints,
    {
        Self {
            #[cfg(verus_keep_ghost)] ints: Ghost(ints),
            #[cfg(verus_keep_ghost)] rows: Ghost(Self::empty(_capacity as nat)),
            #[cfg(verus_keep_ghost)] receipts: Tracked(Map::tracked_empty()),
        }
    }

    proof fn remember(tracked &mut self, store: &HistoryStore, field: Component, value: Value,
        id: u64, tracked receipt: ByteBindingReceipt)
        requires numeric_store_wf(*store), old(self).wf(store.arity_spec()),
            field.0 < store.arity_spec(), id > 0, !old(self).ints()[field.0 as int],
            byte_binding_result(store, field.0 as int, value_bytes(value@), id, receipt),
        ensures final(self).wf(store.arity_spec()), final(self).ints() == old(self).ints(),
            enc::extends(old(self).maps(), final(self).maps(), value_equality()),
            enc::grows_by(old(self).maps(), final(self).maps(), enc::only_value(field, value)),
            enc::encoded(final(self).maps(), value_equality(), field, value, id),
    {
        let before = self.rows@;
        let f = field.0 as int;
        let i = before[f].len() as int;
        let after = before.update(f, before[f].push((value, id)));
        if exists|j: int| 0 <= j < i &&
            (((#[trigger] before[f][j]).0@ == value@) != (before[f][j].1 == id)) {
            let j = choose|j: int| 0 <= j < i &&
                (((#[trigger] before[f][j]).0@ == value@) != (before[f][j].1 == id));
            let (v, prior) = before[f][j];
            let tracked held = self.receipts.borrow().tracked_borrow((f, j));
            lemma_byte_binding_pair_facts(store, f, value_bytes(v@), prior, *held,
                value_bytes(value@), id, receipt);
            lemma_value_bytes_injective(v@, value@);
            if held.path() == receipt.path() { lemma_byte_binding_reuse(held, &receipt); }
            else { lemma_byte_binding_separation(held, &receipt); }
        }
        self.receipts.borrow_mut().tracked_insert((f, i), receipt);
        self.rows = Ghost(after);
        assert forall|k: int, j: int| #![trigger after[k][j]]
            0 <= k < after.len() && 0 <= j < after[k].len() && !self.ints@[k] implies {
            let (v, code) = after[k][j];
            self.receipts@.contains_key((k, j)) && byte_binding_result(store, k,
                value_bytes(v@), code, self.receipts@[(k, j)])
        } by {
            if (k, j) != (f, i) { assert(after[k][j] == before[k][j]); }
        }
        assert forall|k: int, a: int, b: int| 0 <= k < after.len() && 0 <= a < after[k].len()
            && 0 <= b < after[k].len() implies
            ((#[trigger] after[k][a]).0@ == (#[trigger] after[k][b]).0@)
                == (after[k][a].1 == after[k][b].1) by {
            if (k, a) != (f, i) { assert(after[k][a] == before[k][a]); }
            if (k, b) != (f, i) { assert(after[k][b] == before[k][b]); }
        }
        assert forall|c: Component, v: Value, code: u64| enc::encoded(before, value_equality(), c, v, code)
            implies enc::encoded(after, value_equality(), c, v, code) by {
            let n = c.0 as int;
            let j = choose|j: int| 0 <= j < before[n].len() && before[n][j].1 == code
                && value_equality()(c, v, before[n][j].0);
            assert(after[n][j] == before[n][j]);
        }
        assert forall|k: int, j: int| #![trigger after[k][j]]
            0 <= k < after.len() && 0 <= j < after[k].len() implies
            (exists|p: int| 0 <= p < before[k].len() && (#[trigger] before[k][p]).0 == after[k][j].0)
                || enc::only_value(field, value)(enc::field_at(k), after[k][j].0) by {
            if (k, j) != (f, i) { assert(after[k][j] == before[k][j]); }
        }
        assert forall|k: int, j: int| #![trigger after[k][j]]
            0 <= k < after.len() && 0 <= j < after[k].len() && self.ints@[k] implies
            (after[k][j].0@ matches ValueView::Int(v) && v > i64::MIN && after[k][j].1 == int_code(v)) by {
            assert(after[k][j] == before[k][j]);
        }
        assert(after[f][i] == (value, id));
    }

    proof fn remember_int(tracked &mut self, capacity: nat, field: Component, value: Value, id: u64)
        requires old(self).wf(capacity), field.0 < capacity, old(self).ints()[field.0 as int],
            (value@ matches ValueView::Int(v) && v > i64::MIN && id == int_code(v)),
        ensures final(self).wf(capacity), final(self).ints() == old(self).ints(),
            enc::extends(old(self).maps(), final(self).maps(), value_equality()),
            enc::grows_by(old(self).maps(), final(self).maps(), enc::only_value(field, value)),
            enc::encoded(final(self).maps(), value_equality(), field, value, id),
    {
        let before = self.rows@;
        let f = field.0 as int;
        let i = before[f].len() as int;
        let after = before.update(f, before[f].push((value, id)));
        self.rows = Ghost(after);
        assert forall|k: int, j: int| #![trigger after[k][j]]
            0 <= k < after.len() && 0 <= j < after[k].len() && !self.ints@[k] implies {
            let (v, code) = after[k][j];
            self.receipts@.contains_key((k, j)) && byte_binding_result(&*singleton_store(capacity), k,
                value_bytes(v@), code, self.receipts@[(k, j)])
        } by {
            assert(k != f);
            assert(after[k][j] == before[k][j]);
        }
        assert forall|k: int, j: int| #![trigger after[k][j]]
            0 <= k < after.len() && 0 <= j < after[k].len() && self.ints@[k] implies
            (after[k][j].0@ matches ValueView::Int(v) && v > i64::MIN && after[k][j].1 == int_code(v)) by {
            if (k, j) != (f, i) { assert(after[k][j] == before[k][j]); }
        }
        assert forall|k: int, a: int, b: int| 0 <= k < after.len() && 0 <= a < after[k].len()
            && 0 <= b < after[k].len() implies
            ((#[trigger] after[k][a]).0@ == (#[trigger] after[k][b]).0@)
                == (after[k][a].1 == after[k][b].1) by {
            if (k, a) != (f, i) { assert(after[k][a] == before[k][a]); }
            if (k, b) != (f, i) { assert(after[k][b] == before[k][b]); }
            if k != f {
                assert(before[k][a].0@ == before[k][b].0@ <==> before[k][a].1 == before[k][b].1);
            }
        }
        assert forall|c: Component, v: Value, code: u64| enc::encoded(before, value_equality(), c, v, code)
            implies enc::encoded(after, value_equality(), c, v, code) by {
            let n = c.0 as int;
            let j = choose|j: int| 0 <= j < before[n].len() && before[n][j].1 == code
                && value_equality()(c, v, before[n][j].0);
            assert(after[n][j] == before[n][j]);
        }
        assert forall|k: int, j: int| #![trigger after[k][j]]
            0 <= k < after.len() && 0 <= j < after[k].len() implies
            (exists|p: int| 0 <= p < before[k].len() && (#[trigger] before[k][p]).0 == after[k][j].0)
                || enc::only_value(field, value)(enc::field_at(k), after[k][j].0) by {
            if (k, j) != (f, i) { assert(after[k][j] == before[k][j]); }
        }
        assert(after[f][i] == (value, id));
    }

    /// Integer-code rows order their ids as their integers.
    pub(crate) proof fn lemma_int_ordered(&self, capacity: nat, fields: RegistryView)
        requires self.wf(capacity), self.typed(fields),
        ensures int_ordered(fields, self.maps()),
    {
        assert forall|k: int| 0 <= k < fields.len() && (#[trigger] fields[k]).1 == Some(Ty::Int)
            implies enc::ordered_at(self.maps(), value_order(), k) by {
            assert(self.ints@[k]);
            assert forall|i: int, j: int| 0 <= i < self.rows@[k].len() && 0 <= j < self.rows@[k].len() implies
                #[trigger] value_order()(enc::field_at(k), self.rows@[k][i].0, self.rows@[k][j].0)
                    == (self.rows@[k][i].1 > self.rows@[k][j].1) by {
                assert(self.rows@[k][i] == self.rows@[k][i]);
                assert(self.rows@[k][j] == self.rows@[k][j]);
            }
        }
    }
}

pub(crate) struct BorrowedEncoder<'a> {
    #[cfg(verus_keep_ghost)]
    pub(crate) book: &'a mut ByteBook,
    pub(crate) numeric: &'a HistoryStore,
    /// Declared field types; `Int` coordinates get order-preserving codes instead of interned bytes.
    pub(crate) types: &'a [(String, Option<Ty>)],
    #[cfg(verus_keep_ghost)]
    pub(crate) calls: Ghost<nat>,
}

impl<'a> BorrowedEncoder<'a> {
    pub(crate) fn new(_book: &'a mut ByteBook, numeric: &'a HistoryStore, types: &'a [(String, Option<Ty>)]) -> (out: Self)
        requires old(_book).wf(numeric.arity_spec()), numeric_store_wf(*numeric),
            old(_book).typed(super::fields::fields_view_of(types@)),
        ensures out.state_wf(), out.maps() == old(_book).maps(), out.encoding_calls() == 0,
            out.restoration() == (final(_book).maps(), final(_book).wf(numeric.arity_spec())
                && final(_book).typed(super::fields::fields_view_of(types@))),
    {
        Self { #[cfg(verus_keep_ghost)] book: _book, numeric, types, #[cfg(verus_keep_ghost)] calls: Ghost(0nat) }
    }

    pub(crate) fn finish(self)
        requires self.state_wf(),
        ensures self.restoration() == (self.maps(), true),
    {}
}

impl<'a> FlatEncoder<Value> for BorrowedEncoder<'a> {
    open spec fn equality() -> enc::Equality<Value> { value_equality() }
    open spec fn domain() -> enc::Domain<Value> { value_domain() }
    open(crate) spec fn maps(&self) -> enc::Codebook<Value> { self.book.maps() }
    open(crate) spec fn encoding_calls(&self) -> nat { self.calls@ }
    open(crate) spec fn state_wf(&self) -> bool {
        numeric_store_wf(*self.numeric) && self.book.wf(self.numeric.arity_spec())
            && self.book.typed(super::fields::fields_view_of(self.types@))
    }
    open spec fn obeys_encoding_spec(&self) -> bool { true }
    open spec fn errors_are_non_invariant(&self) -> bool { true }
    open spec fn errors_are_resource(&self) -> bool { true }

    #[verifier::prophetic]
    open(crate) spec fn restoration(&self) -> (enc::Codebook<Value>, bool) {
        let restored = mut_ref_future(self.book);
        (restored.maps(), restored.wf(self.numeric.arity_spec())
            && restored.typed(super::fields::fields_view_of(self.types@)))
    }

    fn encode<L: Limits>(&mut self, field: Component, value: &Value, limits: &mut L,
        world: &mut ObservationWorld) -> (result: Result<u64, HistoryError>)
        ensures field.0 >= old(self).maps().len() ==> result is Err,
            result matches Err(error) ==> final(self).maps() == old(self).maps() &&
                (if field.0 < old(self).maps().len() { junco_core::spec::semantics::resource_error(error) }
                 else { crate::store::verify::component_index_error(error) }),
    {
        proof { self.calls = Ghost(self.calls@ + 1); }
        let index = field.index();
        let int_field = index < self.types.len() && matches!(self.types[index].1, Some(Ty::Int));
        if int_field {
            proof { assert(self.book.ints()[index as int] == (super::fields::fields_view_of(self.types@)[index as int].1 == Some(Ty::Int))); }
            return match value {
                // shortcut: i64::MIN has no order-preserving id beside the absent id 0; widen event slots if a caller needs it
                Value::Int(v) if *v != i64::MIN => {
                    let id = (*v as i128 + 0x8000_0000_0000_0000i128) as u64;
                    proof { self.book.remember_int(self.numeric.arity_spec(), field, *value, id); }
                    Ok(id)
                }
                _ => {
                    proof { enc::lemma_grows_by_refl(self.maps(), enc::only_value(field, *value)); }
                    Err(HistoryError::IdExhausted { domain: "integer" })
                }
            };
        }
        proof { if index < self.types@.len() {
            assert(super::fields::fields_view_of(self.types@)[index as int].1 == self.types@[index as int].1);
            assert(!self.book.ints()[index as int]);
        } }
        let bytes = value.to_bytes();
        match self.numeric.intern_observed(field, bytes.as_slice(), limits, world) {
            Ok((id, _receipt)) => {
                proof { self.book.remember(self.numeric, field, *value, id, _receipt.get()); }
                Ok(id)
            }
            Err(error) => {
                proof { enc::lemma_grows_by_refl(self.maps(), enc::only_value(field, *value)); }
                Err(error)
            }
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use junco_core::limits::{LimitError, Unmetered};

    #[test]
    fn record_encoder_uses_the_byte_domain_and_callers_budget() {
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

        let store = HistoryStore::new(1);
        let value = Value::str("record-encoder-budget-test");
        let mut book = ByteBook::new(1, Ghost::assume_new());
        let types = [(String::from("actor"), Some(Ty::Str))];
        let mut encoder = BorrowedEncoder::new(&mut book, &store, &types);
        let mut world = ObservationWorld;
        assert!(matches!(
            encoder.encode(Component(0), &value, &mut NoMemory, &mut world),
            Err(HistoryError::Limit(LimitError::MemoryLimitExceeded { .. }))
        ));
        let id = store
            .intern(Component(0), &value.to_bytes(), &mut Unmetered, &mut world)
            .unwrap();
        assert_eq!(
            encoder.encode(Component(0), &value, &mut NoMemory, &mut world),
            Ok(id)
        );
        assert!(matches!(
            encoder.encode(Component(1), &value, &mut NoMemory, &mut world),
            Err(HistoryError::InvalidPolicy { .. })
        ));
    }
}
