//! Per-coordinate links from each retained event to the previous event with the same value.
//! Positions index the retained events, so eviction rewrites them.

use super::History;
#[cfg(verus_keep_ghost)]
use super::verify::*;
use crate::store::Event;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use history_syntax::MAX_ARITY;
use vstd::pervasive::VecAdditionalExecFns;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// Link of a position with no earlier event of the same coordinate value.
pub const NO_LINK: usize = usize::MAX;

/// Coordinate of a numeric event as `Event::component` reads it: zero outside the tuple.
pub open spec fn coord(event: Seq<nat>, field: int) -> nat {
    if 0 <= field < event.len() { event[field] } else { 0 }
}

/// Newest position below `bound` whose coordinate `field` is `value`.
pub open spec fn last_match(events: Seq<Event>, field: int, value: nat, bound: int) -> Option<int>
    decreases bound,
{
    if bound <= 0 { None }
    else if coord(events[bound - 1]@, field) == value { Some(bound - 1) }
    else { last_match(events, field, value, bound - 1) }
}

pub open spec fn link(p: usize) -> Option<int> {
    if p == NO_LINK { None } else { Some(p as int) }
}

pub open spec fn found(result: Option<usize>) -> Option<int> {
    match result { Some(p) => Some(p as int), None => None }
}

pub open spec fn head(heads: Map<(usize, u64), usize>, field: usize, value: u64) -> Option<int> {
    if heads.dom().contains((field, value)) { Some(heads[(field, value)] as int) } else { None }
}

pub open spec fn index_wf(events: Seq<Event>, links: Seq<[usize; MAX_ARITY]>, heads: Map<(usize, u64), usize>) -> bool {
    links.len() == events.len()
    && (forall|i: int, f: int| 0 <= i < events.len() && 0 <= f < MAX_ARITY ==>
        link(#[trigger] links[i]@[f]) == last_match(events, f, coord(events[i]@, f), i))
    && (forall|f: usize, v: u64| f < MAX_ARITY ==>
        #[trigger] head(heads, f, v) == last_match(events, f as int, v as nat, events.len() as int))
}

pub proof fn lemma_last_match(events: Seq<Event>, f: int, v: nat, bound: int)
    requires 0 <= bound <= events.len(),
    ensures
        match last_match(events, f, v, bound) {
            Some(p) => 0 <= p < bound && coord(events[p]@, f) == v
                && forall|j: int| p < j < bound ==> coord(#[trigger] events[j]@, f) != v,
            None => forall|j: int| 0 <= j < bound ==> coord(#[trigger] events[j]@, f) != v,
        },
    decreases bound,
{
    if bound > 0 && coord(events[bound - 1]@, f) != v {
        lemma_last_match(events, f, v, bound - 1);
    }
}

pub proof fn lemma_last_match_agrees(a: Seq<Event>, b: Seq<Event>, f: int, v: nat, bound: int)
    requires 0 <= bound <= a.len(), bound <= b.len(), forall|j: int| 0 <= j < bound ==> a[j] == b[j],
    ensures last_match(a, f, v, bound) == last_match(b, f, v, bound),
    decreases bound,
{
    if bound > 0 {
        assert(a[bound - 1] == b[bound - 1]);
        lemma_last_match_agrees(a, b, f, v, bound - 1);
    }
}

pub proof fn lemma_last_match_skip(events: Seq<Event>, count: int, f: int, v: nat, bound: int)
    requires 0 <= count, 0 <= bound, count + bound <= events.len(),
    ensures last_match(events.skip(count), f, v, bound) == match last_match(events, f, v, count + bound) {
        Some(p) => if p >= count { Some(p - count) } else { None },
        None => None,
    },
    decreases bound,
{
    if bound > 0 {
        assert(events.skip(count)[bound - 1] == events[count + bound - 1]);
        lemma_last_match_skip(events, count, f, v, bound - 1);
    } else {
        lemma_last_match(events, f, v, count);
    }
}

pub proof fn lemma_last_match_below(events: Seq<Event>, f: int, v: nat, upper: int, bound: int)
    requires 0 <= bound <= upper <= events.len(),
    ensures (last_match(events, f, v, upper) matches Some(p) && p >= bound)
        || last_match(events, f, v, upper) == last_match(events, f, v, bound),
    decreases upper - bound,
{
    if upper > bound && coord(events[upper - 1]@, f) != v {
        lemma_last_match_below(events, f, v, upper - 1, bound);
    }
}

// shortcut: index memory is neither charged to mlimit nor fallibly reserved, charge it in record_bytes when stores with an mlimit hold large histories
/// Newest retained position of each `(field, value)`.
#[verifier::external_body]
pub struct Heads {
    map: BTreeMap<(usize, u64), usize>,
}

pub uninterp spec fn heads_view(heads: Heads) -> Map<(usize, u64), usize>;

impl View for Heads {
    type V = Map<(usize, u64), usize>;
    open spec fn view(&self) -> Map<(usize, u64), usize> { heads_view(*self) }
}

impl Heads {
    #[verifier::external_body]
    pub fn new() -> (result: Self)
        ensures result@ == Map::<(usize, u64), usize>::empty(),
    {
        Self { map: BTreeMap::new() }
    }

    #[verifier::external_body]
    pub fn get(&self, field: usize, value: u64) -> (result: Option<usize>)
        ensures result == if self@.dom().contains((field, value)) { Some(self@[(field, value)]) } else { None },
    {
        self.map.get(&(field, value)).copied()
    }

    #[verifier::external_body]
    pub fn set(&mut self, field: usize, value: u64, position: usize)
        ensures final(self)@ == old(self)@.insert((field, value), position),
    {
        self.map.insert((field, value), position);
    }

    #[verifier::external_body]
    pub fn remove(&mut self, field: usize, value: u64)
        ensures final(self)@ == old(self)@.remove((field, value)),
    {
        self.map.remove(&(field, value));
    }

    #[verifier::external_body]
    pub fn shift(&mut self, count: usize)
        ensures
            forall|k: (usize, u64)| #[trigger] final(self)@.dom().contains(k)
                == (old(self)@.dom().contains(k) && old(self)@[k] >= count),
            forall|k: (usize, u64)| #[trigger] final(self)@.dom().contains(k)
                ==> final(self)@[k] == old(self)@[k] - count,
    {
        self.map.retain(|_, p| if *p >= count { *p -= count; true } else { false });
    }

    #[verifier::external_body]
    pub fn duplicate(&self) -> (result: Self)
        ensures result@ == self@,
    {
        Self { map: self.map.clone() }
    }
}

pub(super) fn index_append(links: &mut Vec<[usize; MAX_ARITY]>, heads: &mut Heads, event: &Event,
    Ghost(events): Ghost<Seq<Event>>)
    requires index_wf(events, old(links)@, old(heads)@), old(links)@.len() < usize::MAX,
    ensures index_wf(events.push(*event), final(links)@, final(heads)@),
{
    let ghost pushed = events.push(*event);
    let ghost h0 = heads@;
    let n = links.len();
    let mut row = [NO_LINK; MAX_ARITY];
    let mut f: usize = 0;
    while f < MAX_ARITY
        invariant
            f <= MAX_ARITY, links@.len() == n, n < usize::MAX, n == events.len(),
            index_wf(events, links@, h0), pushed == events.push(*event),
            forall|g: int| 0 <= g < f ==> link(#[trigger] row@[g]) == last_match(pushed, g, coord(event@, g), n as int),
            forall|g: usize, v: u64| g < f ==> #[trigger] head(heads@, g, v) == last_match(pushed, g as int, v as nat, n + 1),
            forall|g: usize, v: u64| f <= g < MAX_ARITY ==> #[trigger] head(heads@, g, v) == head(h0, g, v),
        decreases MAX_ARITY - f,
    {
        let v = event.component(f);
        let prior = heads.get(f, v);
        let ghost h1 = heads@;
        proof {
            assert(v as nat == coord(event@, f as int));
            assert(head(h1, f, v) == head(h0, f, v));
            assert(head(h0, f, v) == last_match(events, f as int, v as nat, n as int));
            lemma_last_match(events, f as int, v as nat, n as int);
            lemma_last_match_agrees(events, pushed, f as int, v as nat, n as int);
        }
        row[f] = match prior { Some(p) => p, None => NO_LINK };
        heads.set(f, v, n);
        proof {
            assert(pushed[n as int] == *event);
            assert forall|g: usize, w: u64| g <= f implies
                #[trigger] head(heads@, g, w) == last_match(pushed, g as int, w as nat, n + 1) by {
                if g == f && w != v {
                    assert(head(heads@, g, w) == head(h1, g, w));
                    assert(head(h0, g, w) == last_match(events, g as int, w as nat, n as int));
                    lemma_last_match_agrees(events, pushed, g as int, w as nat, n as int);
                } else if g < f {
                    assert(head(heads@, g, w) == head(h1, g, w));
                }
            }
            assert forall|g: usize, w: u64| f + 1 <= g < MAX_ARITY implies
                #[trigger] head(heads@, g, w) == head(h0, g, w) by {
                assert(head(heads@, g, w) == head(h1, g, w));
            }
        }
        f += 1;
    }
    let ghost l0 = links@;
    links.push(row);
    proof {
        assert forall|i: int, g: int| 0 <= i < pushed.len() && 0 <= g < MAX_ARITY implies
            link(#[trigger] links@[i]@[g]) == last_match(pushed, g, coord(pushed[i]@, g), i) by {
            if i < n {
                assert(links@[i] == l0[i]);
                assert(pushed[i] == events[i]);
                assert(link(l0[i]@[g]) == last_match(events, g, coord(events[i]@, g), i));
                lemma_last_match_agrees(events, pushed, g, coord(events[i]@, g), i);
            } else {
                assert(links@[i] == row);
                assert(pushed[i] == *event);
            }
        }
    }
}

pub(super) fn index_evict(links: &mut Vec<[usize; MAX_ARITY]>, heads: &mut Heads, count: usize,
    Ghost(events): Ghost<Seq<Event>>)
    requires index_wf(events, old(links)@, old(heads)@), count <= events.len(),
    ensures index_wf(events.skip(count as int), final(links)@, final(heads)@),
{
    let ghost kept = events.skip(count as int);
    let ghost l0 = links@;
    let ghost h0 = heads@;
    super::retention::drain_prefix(links, count);
    let mut i: usize = 0;
    while i < links.len()
        invariant
            links@.len() == kept.len(), i <= links@.len(), kept == events.skip(count as int),
            count <= events.len(), index_wf(events, l0, h0),
            forall|j: int| i <= j < links@.len() ==> #[trigger] links@[j] == l0[count + j],
            forall|j: int, g: int| 0 <= j < i && 0 <= g < MAX_ARITY ==>
                link(#[trigger] links@[j]@[g]) == last_match(kept, g, coord(kept[j]@, g), j),
        decreases links@.len() - i,
    {
        let mut row = links[i];
        let ghost old_row = row;
        let mut f: usize = 0;
        while f < MAX_ARITY
            invariant
                f <= MAX_ARITY, i < kept.len(), kept == events.skip(count as int), count <= events.len(),
                index_wf(events, l0, h0), old_row == l0[count + i],
                forall|g: int| f <= g < MAX_ARITY ==> #[trigger] row@[g] == old_row@[g],
                forall|g: int| 0 <= g < f ==>
                    link(#[trigger] row@[g]) == last_match(kept, g, coord(kept[i as int]@, g), i as int),
            decreases MAX_ARITY - f,
        {
            let p = row[f];
            row[f] = if p != NO_LINK && p >= count { p - count } else { NO_LINK };
            proof {
                let c = coord(kept[i as int]@, f as int);
                assert(kept[i as int] == events[count + i]);
                assert(link(l0[count + i]@[f as int]) == last_match(events, f as int, c, count + i));
                lemma_last_match_skip(events, count as int, f as int, c, i as int);
            }
            f += 1;
        }
        links.set(i, row);
        i += 1;
    }
    heads.shift(count);
    proof {
        assert forall|g: usize, v: u64| g < MAX_ARITY implies
            #[trigger] head(heads@, g, v) == last_match(kept, g as int, v as nat, kept.len() as int) by {
            assert(head(h0, g, v) == last_match(events, g as int, v as nat, events.len() as int));
            lemma_last_match_skip(events, count as int, g as int, v as nat, kept.len() as int);
        }
    }
}

pub(super) fn index_truncate(links: &mut Vec<[usize; MAX_ARITY]>, heads: &mut Heads, events: &[Event], len: usize)
    requires index_wf(events@, old(links)@, old(heads)@), len <= events@.len(),
    ensures index_wf(events@.take(len as int), final(links)@, final(heads)@),
{
    let ghost l0 = links@;
    let ghost h0 = heads@;
    let mut i = events.len();
    while i > len
        invariant
            len <= i <= events@.len(), links@ == l0, index_wf(events@, l0, h0),
            forall|g: usize, v: u64| g < MAX_ARITY ==>
                #[trigger] head(heads@, g, v) == last_match(events@, g as int, v as nat, i as int),
        decreases i,
    {
        let q = i - 1;
        let event = events[q];
        let row = links[q];
        let ghost h1 = heads@;
        let mut f: usize = 0;
        while f < MAX_ARITY
            invariant
                f <= MAX_ARITY, q < events@.len(), event == events@[q as int], row == l0[q as int],
                index_wf(events@, l0, h0),
                forall|g: usize, v: u64| g < f ==>
                    #[trigger] head(heads@, g, v) == last_match(events@, g as int, v as nat, q as int),
                forall|g: usize, v: u64| f <= g < MAX_ARITY ==> #[trigger] head(heads@, g, v) == head(h1, g, v),
                forall|g: usize, v: u64| g < MAX_ARITY ==>
                    #[trigger] head(h1, g, v) == last_match(events@, g as int, v as nat, q + 1),
            decreases MAX_ARITY - f,
        {
            let v = event.component(f);
            let ghost h2 = heads@;
            if row[f] == NO_LINK {
                heads.remove(f, v);
            } else {
                heads.set(f, v, row[f]);
            }
            proof {
                assert(v as nat == coord(event@, f as int));
                assert(link(row@[f as int]) == last_match(events@, f as int, v as nat, q as int));
                assert forall|g: usize, w: u64| g <= f implies
                    #[trigger] head(heads@, g, w) == last_match(events@, g as int, w as nat, q as int) by {
                    if g == f && w != v {
                        assert(head(heads@, g, w) == head(h2, g, w));
                        assert(head(h1, g, w) == last_match(events@, g as int, w as nat, q + 1));
                    } else if g < f {
                        assert(head(heads@, g, w) == head(h2, g, w));
                    }
                }
                assert forall|g: usize, w: u64| f + 1 <= g < MAX_ARITY implies
                    #[trigger] head(heads@, g, w) == head(h1, g, w) by {
                    assert(head(heads@, g, w) == head(h2, g, w));
                }
            }
            f += 1;
        }
        i = q;
    }
    links.truncate(len);
    proof {
        let kept = events@.take(len as int);
        assert forall|j: int| 0 <= j < len implies events@[j] == kept[j] by {}
        assert forall|i: int, g: int| 0 <= i < kept.len() && 0 <= g < MAX_ARITY implies
            link(#[trigger] links@[i]@[g]) == last_match(kept, g, coord(kept[i]@, g), i) by {
            assert(links@[i] == l0[i]);
            assert(link(l0[i]@[g]) == last_match(events@, g, coord(events@[i]@, g), i));
            lemma_last_match_agrees(events@, kept, g, coord(events@[i]@, g), i);
        }
        assert forall|g: usize, v: u64| g < MAX_ARITY implies
            #[trigger] head(heads@, g, v) == last_match(kept, g as int, v as nat, kept.len() as int) by {
            lemma_last_match_agrees(events@, kept, g as int, v as nat, len as int);
        }
    }
}

impl History {
    /// Newest retained position below `bound` whose coordinate `field` is `value`.
    pub fn last_match(&self, field: usize, value: u64, bound: usize) -> (result: Option<usize>)
        requires history_wf(*self), field < MAX_ARITY, bound <= stored_events(self.spec_numeric()).len(),
        ensures found(result)
            == last_match(stored_events(self.spec_numeric()), field as int, value as nat, bound as int),
    {
        let ghost events = self.numeric.events@;
        let mut p = self.heads.get(field, value);
        let ghost mut upper: int = events.len() as int;
        proof { assert(head(self.heads@, field, value) == last_match(events, field as int, value as nat, upper)); }
        loop
            invariant
                bound <= upper <= events.len(), history_wf(*self), field < MAX_ARITY,
                events == self.numeric.events@,
                found(p) == last_match(events, field as int, value as nat, upper),
            ensures
                bound <= upper <= events.len(), events == self.numeric.events@,
                found(p) == last_match(events, field as int, value as nat, upper),
                p matches Some(q) ==> q < bound,
            decreases upper,
        {
            let q = match p { Some(q) => q, None => break };
            if q < bound { break; }
            proof {
                lemma_last_match(events, field as int, value as nat, upper);
                assert(link(self.links@[q as int]@[field as int])
                    == last_match(events, field as int, coord(events[q as int]@, field as int), q as int));
            }
            let next = self.links[q][field];
            p = if next == NO_LINK { None } else { Some(next) };
            proof { upper = q as int; }
        }
        proof { lemma_last_match_below(events, field as int, value as nat, upper, bound as int); }
        p
    }

    /// Previous retained position whose coordinate `field` equals that of `position`.
    pub fn prev_match(&self, field: usize, position: usize) -> (result: Option<usize>)
        requires history_wf(*self), field < MAX_ARITY, position < stored_events(self.spec_numeric()).len(),
        ensures found(result) == last_match(stored_events(self.spec_numeric()), field as int,
            coord(stored_events(self.spec_numeric())[position as int]@, field as int), position as int),
    {
        proof {
            assert(link(self.links@[position as int]@[field as int]) == last_match(self.numeric.events@,
                field as int, coord(self.numeric.events@[position as int]@, field as int), position as int));
        }
        let next = self.links[position][field];
        if next == NO_LINK { None } else { Some(next) }
    }
}

} // verus!
