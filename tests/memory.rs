#[path = "common/limit_scenario.rs"]
mod scenario;

use history_semantics::Validator;
use history_store::Store;
use junco_core::{
    Request,
    limits::{MAX_DOMAIN_BYTES, MAX_GRAPH_BYTES},
};
use junco_policy::{
    Action, Ty,
    fields::{ACTION, PRINCIPAL, RESOURCE},
};
use scenario::{prior_edit_rule, record};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering::Relaxed},
};

struct Counting;
#[global_allocator]
static GLOBAL: Counting = Counting;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static ARENA_LIVE: AtomicUsize = AtomicUsize::new(0);
static ARENA_CHUNKS: AtomicUsize = AtomicUsize::new(0);

fn account(size: usize, align: usize, allocate: bool) {
    let change = |counter: &AtomicUsize, n| {
        if allocate {
            counter.fetch_add(n, Relaxed)
        } else {
            counter.fetch_sub(n, Relaxed)
        };
    };
    change(&LIVE, size);
    if align == 16 && matches!(size, MAX_GRAPH_BYTES | MAX_DOMAIN_BYTES) {
        change(&ARENA_LIVE, size);
        change(&ARENA_CHUNKS, 1);
    }
}

// SAFETY: all allocations and frees are forwarded to System with their original layouts.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller supplies a valid allocation layout.
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            account(layout.size(), layout.align(), true);
        }
        ptr
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        account(layout.size(), layout.align(), false);
        // SAFETY: ptr was allocated by System for this layout.
        unsafe { System.dealloc(ptr, layout) };
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: ptr, layout and size satisfy the caller's GlobalAlloc contract.
        let new = unsafe { System.realloc(ptr, layout, size) };
        if !new.is_null() {
            account(layout.size(), layout.align(), false);
            account(size, layout.align(), true);
        }
        new
    }
}

fn snapshot(phase: &str) -> (usize, usize, usize) {
    let live = LIVE.load(Relaxed);
    let arena = ARENA_LIVE.load(Relaxed);
    let chunks = ARENA_CHUNKS.load(Relaxed);
    eprintln!(
        "{phase:>16} {live:10} {arena:10} {chunks:6} {:10}",
        live - arena
    );
    (arena, chunks, live - arena)
}

// Keep this test alone in its binary: the allocator measures the whole process.
#[test]
fn arena_versus_heap() {
    eprintln!("           phase       live      arena chunks       heap");
    let store = Arc::new(
        Store::new(&[(PRINCIPAL, Ty::Int), (ACTION, Ty::Str), (RESOURCE, Ty::Int)]).unwrap(),
    );
    let base = snapshot("store");
    assert_eq!((base.0, base.1), (3 * MAX_DOMAIN_BYTES, 3));
    let build = |rules| {
        let mut builder = Validator::builder(store.clone());
        for _ in 0..rules {
            builder.add_rule(prior_edit_rule()).unwrap();
        }
        builder.finish().unwrap()
    };
    let mut validator = build(1);
    let one = snapshot("one rule");
    assert_eq!((one.0 - base.0, one.1 - base.1), (6 * MAX_GRAPH_BYTES, 6));
    let two_rules = build(2);
    let two = snapshot("plus two rules");
    assert_eq!((two.0 - one.0, two.1 - one.1), (12 * MAX_GRAPH_BYTES, 12));
    let read = record(0, Action::Read, 0);
    let mut heap4096 = 0;
    for (len, label) in [
        (16, "16 reads"),
        (4096, "4096 reads"),
        (16384, "16384 reads"),
    ] {
        for _ in validator.history().len()..len {
            assert!(
                validator
                    .check(Request::new(read.clone(), ()))
                    .unwrap()
                    .is_grant()
            );
        }
        let (arena, _, heap) = snapshot(label);
        assert_eq!(arena, two.0);
        if len == 4096 {
            heap4096 = heap;
        }
        if len == 16384 {
            let per_event = (heap - heap4096) / (16384 - 4096);
            // Requested layouts only: System's allocation headers are invisible here.
            let payload = size_of::<history_store::store::Event>()
                + size_of_val(&read)
                + size_of_val(read.fields())
                + read
                    .fields()
                    .iter()
                    .map(|(name, value)| {
                        name.len()
                            + match value {
                                history_syntax::Value::Str(s) => s.len(),
                                history_syntax::Value::Int(_) => 0,
                            }
                    })
                    .sum::<usize>();
            eprintln!("{per_event} non-arena bytes/event");
            assert!(
                (payload..=800).contains(&per_event),
                "{per_event} bytes/event"
            );
        }
    }
    assert!(!validator.permits(&record(0, Action::Release, 0)).unwrap());
    snapshot("permits");
    let before_actors = store.graph_bytes();
    for actor in 1..=4096 {
        assert!(
            validator
                .check(Request::new(record(actor, Action::Read, 0), ()))
                .unwrap()
                .is_grant()
        );
    }
    snapshot("4096 new actors");
    let after_actors = store.graph_bytes();
    assert_eq!(
        after_actors - before_actors,
        4096 * (history_syntax::Value::int(1).to_bytes().len() + 24)
    );
    drop((validator, two_rules));
    assert_eq!(
        after_actors - store.graph_bytes(),
        3 * history_store::graph::GRAPH_ARENA_BYTES
    );
    assert_eq!(snapshot("dropped").1, base.1);
}
