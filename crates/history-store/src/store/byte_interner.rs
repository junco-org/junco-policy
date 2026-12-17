use crate::graph::{allocation, arena};
use alloc::vec::Vec;
use hashconsius::index::Buckets;
use junco_core::errors::HistoryError;
use junco_core::limits::MAX_DOMAIN_BYTES;
use junco_core::observation::ObservationWorld;
use verus_bumpalo::SliceArena;
use vstd::prelude::*;

verus! {

/// Index shards: a full index's doubling rehashes every entry in one call, a ~0.7 s engine stall
/// at a few million paths; a shard's doubling rehashes only its 1/SHARDS share.
const SHARDS: usize = 64;

/// One process-lifetime chunk per coordinate in the arity singleton. Slots are local;
/// the corresponding IDs come from the shared numeric issuance authority.
pub(super) struct ByteInterner {
    bytes: SliceArena<u8>,
    ids: Vec<u64>,
    /// `shards[s]` indexes the hashes of `slots[s]`: its local ids are positions in `slots[s]`.
    shards: Vec<Buckets>,
    slots: Vec<Vec<usize>>,
}

impl View for ByteInterner {
    type V = Map<Seq<u8>, nat>;
    closed spec fn view(&self) -> Self::V {
        Map::new(self.bytes@.to_set(), |path: Seq<u8>| self.ids@[self.bytes@.index_of(path)] as nat)
    }
}

// Like Vec::with_capacity in singleton installation, startup allocation failure is fatal.
#[verifier::external_body]
fn domain_arena() -> (a: SliceArena<u8>)
    ensures a@ == Seq::<Seq<u8>>::empty(),
{
    SliceArena::with_capacity(MAX_DOMAIN_BYTES).expect("domain arena allocation")
}

// Use native slice equality (memcmp) inside a matching hash bucket.
#[verifier::external_body]
fn bytes_equal(left: &[u8], right: &[u8]) -> (r: bool)
    ensures r == (left@ == right@),
{ left == right }

impl ByteInterner {
    pub(super) closed spec fn hash_prefix(bytes: Seq<u8>, n: nat) -> u64
        recommends n <= bytes.len(),
        decreases n,
    {
        if n == 0 { bytes.len() as u64 }
        else { hashconsius::spec_mix(Self::hash_prefix(bytes, (n - 1) as nat), bytes[n - 1] as u64) }
    }

    spec fn hashes(&self) -> Seq<u64> {
        self.bytes@.map_values(|bytes: Seq<u8>| Self::hash_prefix(bytes, bytes.len()))
    }

    /// Fibonacci hashing of the top bits, independent of the low bits each shard buckets by.
    /// Opaque: its wrapping multiply otherwise drags nonlinear arithmetic into every wf proof.
    #[verifier::opaque]
    spec fn shard_of(h: u64) -> int {
        (vstd::wrapping::u64_specs::wrapping_mul(h, 0x9E37_79B9_7F4A_7C15u64) >> 58u64) as int
    }

    spec fn shard_hashes(&self, s: int) -> Seq<u64> {
        self.slots@[s]@.map_values(|slot: usize| self.hashes()[slot as int])
    }

    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.ids@.len() == self.bytes@.len() && self.bytes@.no_duplicates()
        &&& self.bytes@.len() <= usize::MAX + 1
        &&& self.shards@.len() == SHARDS && self.slots@.len() == SHARDS
        &&& forall|s: int| 0 <= s < SHARDS ==> #[trigger] self.shards@[s].inv(self.shard_hashes(s))
            && self.slots@[s]@.len() <= self.bytes@.len()
        &&& forall|s: int, j: int| 0 <= s < SHARDS && 0 <= j < self.slots@[s]@.len() ==>
            (#[trigger] self.slots@[s]@[j]) < self.bytes@.len()
        &&& forall|u: int| 0 <= u < self.bytes@.len() ==>
            self.slots@[Self::shard_of(#[trigger] self.hashes()[u])]@.contains(u as usize)
    }

    fn shard(h: u64) -> (s: usize)
        ensures s as int == Self::shard_of(h), s < SHARDS,
    {
        let m = h.wrapping_mul(0x9E37_79B9_7F4A_7C15u64);
        proof {
            reveal(ByteInterner::shard_of);
            assert(m >> 58u64 < 64u64) by (bit_vector);
        }
        (m >> 58u64) as usize
    }

    pub(super) fn new() -> (r: Self)
        ensures r.wf(), r@ == Map::<Seq<u8>, nat>::empty(),
    {
        let mut shards: Vec<Buckets> = Vec::new();
        let mut slots: Vec<Vec<usize>> = Vec::new();
        while shards.len() < SHARDS
            invariant
                shards@.len() == slots@.len() <= SHARDS,
                forall|s: int| 0 <= s < slots@.len() ==>
                    #[trigger] slots@[s]@.len() == 0 && shards@[s].inv(Seq::<u64>::empty()),
            decreases SHARDS - shards@.len(),
        {
            shards.push(Buckets::new(4));
            slots.push(Vec::new());
        }
        let r = Self { bytes: domain_arena(), ids: Vec::new(), shards, slots };
        proof {
            assert(r.hashes() =~= Seq::<u64>::empty());
            assert forall|s: int| 0 <= s < SHARDS implies #[trigger] r.shards@[s].inv(r.shard_hashes(s)) && r.slots@[s]@.len() <= r.bytes@.len() by {
                assert(r.shard_hashes(s) =~= Seq::<u64>::empty());
            }
            r.bytes@.to_set_ensures();
            assert(r@ =~= Map::<Seq<u8>, nat>::empty());
        }
        r
    }

    pub(super) fn hash(bytes: &[u8]) -> (h: u64)
        ensures h == Self::hash_prefix(bytes@, bytes@.len()),
    {
        let mut h = bytes.len() as u64;
        let mut i = 0;
        while i < bytes.len()
            invariant i <= bytes.len(), h == Self::hash_prefix(bytes@, i as nat),
            decreases bytes.len() - i,
        {
            h = hashconsius::mix(h, bytes[i] as u64);
            i += 1;
        }
        h
    }

    proof fn lemma_absent(&self, path: Seq<u8>, hash: u64, s: int, bucket: Seq<(u64, usize)>)
        requires
            hash == Self::hash_prefix(path, path.len()), s == Self::shard_of(hash), 0 <= s < SHARDS,
            self.bytes@.len() <= usize::MAX + 1, self.slots@[s]@.len() <= self.bytes@.len(),
            self.shards@[s].inv(self.shard_hashes(s)), bucket == self.shards@[s].bucket_of(hash),
            forall|u: int| 0 <= u < self.bytes@.len() ==>
                self.slots@[Self::shard_of(#[trigger] self.hashes()[u])]@.contains(u as usize),
            forall|k: int| 0 <= k < bucket.len() ==> (#[trigger] bucket[k].1 < self.slots@[s]@.len()
                && !(bucket[k].0 == hash && self.bytes@[self.slots@[s]@[bucket[k].1 as int] as int] == path)),
        ensures !self.bytes@.contains(path),
    {
        if self.bytes@.contains(path) {
            let slot = self.bytes@.index_of(path);
            assert(0 <= slot < self.bytes@.len() && self.bytes@[slot] == path);
            let local = self.slots@[s]@;
            let sh = self.shard_hashes(s);
            assert(self.hashes()[slot] == hash);
            assert(local.contains(slot as usize));
            let lj = local.index_of(slot as usize);
            assert(0 <= lj < local.len() && local[lj] == slot as usize && (slot as usize) as int == slot);
            assert(self.hashes()[local[lj] as int] == hash);
            assert(sh.len() == local.len());
            assert(sh[lj] == self.hashes()[local[lj] as int]);
            assert(sh[lj] == hash);
            self.shards@[s].lemma_complete(sh, lj);
            assert(bucket.contains((hash, lj as usize)));
            let k = bucket.lemma_contains_to_index((hash, lj as usize));
            assert(bucket[k] == (hash, lj as usize));
            assert(self.bytes@[local[bucket[k].1 as int] as int] == path);
        }
    }

    pub(super) fn lookup(&self, path: &[u8], hash: u64) -> (r: Option<u64>)
        requires self.wf(), hash == Self::hash_prefix(path@, path@.len()),
        ensures match r {
            Some(id) => self@.contains_key(path@) && self@[path@] == id as nat,
            None => !self@.contains_key(path@),
        },
    {
        let s = Self::shard(hash);
        let ghost sh = self.shard_hashes(s as int);
        let shard = &self.shards[s];
        let local = &self.slots[s];
        proof {
            shard.lemma_nonempty(sh);
            self.bytes@.to_set_ensures();
        }
        let bucket = shard.bucket(hash);
        let mut j = 0;
        while j < bucket.len()
            invariant
                self.wf(), s < SHARDS, s as int == Self::shard_of(hash),
                hash == Self::hash_prefix(path@, path@.len()), *shard == self.shards@[s as int],
                *local == self.slots@[s as int], sh.len() == local@.len(), shard.inv(sh),
                self.ids@.len() == self.bytes@.len(), self.bytes@.no_duplicates(),
                forall|i: int| 0 <= i < local@.len() ==> (#[trigger] local@[i]) < self.bytes@.len(),
                bucket@ == shard.bucket_of(hash), j <= bucket@.len(),
                forall|k: int| 0 <= k < j ==> (#[trigger] bucket@[k].1 < local@.len()
                    && !(bucket@[k].0 == hash && self.bytes@[local@[bucket@[k].1 as int] as int] == path@)),
            decreases bucket@.len() - j,
        {
            let (h, lj) = bucket[j];
            proof { shard.lemma_sound(sh, hash, j as int); }
            if h == hash {
                let slot = local[lj];
                let bytes = self.bytes.get(slot).unwrap();
                if bytes_equal(bytes, path) {
                    proof {
                        self.bytes@.to_set_ensures();
                        assert(self.bytes@.contains(path@));
                        assert(self.bytes@.index_of(path@) == slot);
                    }
                    return Some(self.ids[slot]);
                }
            }
            j += 1;
        }
        proof {
            self.lemma_absent(path@, hash, s as int, bucket@);
            self.bytes@.to_set_ensures();
        }
        None
    }

    proof fn lemma_frame(a: Self, b: Self)
        requires a.wf(), b.bytes@ == a.bytes@, b.ids@ == a.ids@, b.shards@ == a.shards@,
            b.slots@ == a.slots@,
        ensures b.wf(), b@ == a@,
    {
        assert(b.hashes() =~= a.hashes());
        assert forall|s: int| 0 <= s < SHARDS implies #[trigger] b.shards@[s].inv(b.shard_hashes(s)) && b.slots@[s]@.len() <= b.bytes@.len() by {
            assert(b.shard_hashes(s) =~= a.shard_hashes(s));
        }
        assert(b@ =~= a@);
    }

    pub(super) fn insert(&mut self, path: &[u8], hash: u64, id: u64, world: &mut ObservationWorld)
        -> (r: Result<(), HistoryError>)
        requires old(self).wf(), !old(self)@.contains_key(path@),
            hash == Self::hash_prefix(path@, path@.len()),
        ensures final(self).wf(),
            r is Ok ==> final(self)@ == old(self)@.insert(path@, id as nat),
            r matches Err(e) ==> final(self)@ == old(self)@ && junco_core::spec::semantics::resource_error(e),
    {
        let ghost before = *self;
        let ghost hashes = self.hashes();
        let reserved = allocation(world.try_reserve_vec(&mut self.ids, 1));
        proof { Self::lemma_frame(before, *self); }
        reserved?;
        let pushed = arena(self.bytes.try_push(path));
        proof { if pushed is Err { Self::lemma_frame(before, *self); } }
        let slot = pushed?;
        self.ids.push(id);
        let s = Self::shard(hash);
        let ghost sh = before.shard_hashes(s as int);
        let lj = self.slots[s].len();
        self.slots[s].push(slot);
        proof {
            assert(self.hashes() =~= hashes.push(hash));
            vstd::std_specs::vec::axiom_spec_len(&self.slots@[s as int]);
            assert forall|t: int| 0 <= t < SHARDS implies
                #[trigger] self.shard_hashes(t) == if t == s { sh.push(hash) } else { before.shard_hashes(t) } by {
                if t == s {
                    assert(self.shard_hashes(t) =~= sh.push(hash));
                } else {
                    assert(self.shard_hashes(t) =~= before.shard_hashes(t));
                }
            }
        }
        self.shards[s].insert(hash, lj, Ghost(sh));
        proof {
            assert forall|t: int| 0 <= t < SHARDS implies #[trigger] self.shards@[t].inv(self.shard_hashes(t)) && self.slots@[t]@.len() <= self.bytes@.len() by {
                assert(before.shards@[t].inv(before.shard_hashes(t)));
                assert(self.shard_hashes(t) == if t == s { sh.push(hash) } else { before.shard_hashes(t) });
            }
            assert forall|t: int, k: int| 0 <= t < SHARDS && 0 <= k < self.slots@[t]@.len() implies
                (#[trigger] self.slots@[t]@[k]) < self.bytes@.len() by {
                if t == s && k == lj as int {
                } else {
                    assert(self.slots@[t]@[k] == before.slots@[t]@[k]);
                }
            }
            assert forall|u: int| 0 <= u < self.bytes@.len() implies
                self.slots@[Self::shard_of(#[trigger] self.hashes()[u])]@.contains(u as usize) by {
                if u == slot as int {
                    assert(self.slots@[s as int]@[lj as int] == slot);
                } else {
                    assert(self.hashes()[u] == before.hashes()[u]);
                    let t = Self::shard_of(before.hashes()[u]);
                    assert(before.slots@[t]@.contains(u as usize));
                    let k = before.slots@[t]@.index_of(u as usize);
                    assert(self.slots@[t]@[k] == u as usize);
                }
            }
        }
        proof {
            let old_keys = before.bytes@;
            let keys = self.bytes@;
            old_keys.to_set_ensures();
            keys.to_set_ensures();
            assert(keys.no_duplicates());
            old_keys.lemma_push_to_set_commute(path@);
            assert forall|p: Seq<u8>| #[trigger] self@.contains_key(p) implies
                self@[p] == before@.insert(path@, id as nat)[p] by {
                let new_slot = keys.index_of(p);
                if p == path@ {
                    assert(keys[slot as int] == p);
                    assert(new_slot == slot);
                } else {
                    let old_slot = old_keys.index_of(p);
                    assert(keys[old_slot] == p);
                    assert(new_slot == old_slot);
                }
            }
            assert(self@ =~= before@.insert(path@, id as nat));
        }
        Ok(())
    }
}
} // verus!

impl core::fmt::Debug for ByteInterner {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ByteInterner")
            .field("len", &self.ids.len())
            .finish_non_exhaustive()
    }
}
