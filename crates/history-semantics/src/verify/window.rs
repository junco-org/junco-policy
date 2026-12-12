//! Timestamps rebased relative to the candidate, linking `Rule::timed` to the monitor.

use crate::verify::refinement::semantics::{
    Renaming, collapse_ok, lemma_violation_collapse, pair_values, rename_history, rename_record,
};
use history_syntax::Record;
use history_syntax::spec::records::{
    FieldView, PatternView, RecordView, RuleView, ValueView, timed, timestamp,
};
use junco_core::spec::questions::denies_view;
use junco_core::spec::semantics::{
    history_view, occurrence_names, policy_denies, recent, rule_history, rule_occurrences,
    rule_violated, rule_violated_view, value_gt, window_start,
};
use junco_core::verify::window::lemma_timed;
use vstd::prelude::*;

verus! {

broadcast use vstd::seq::group_seq_lemmas;

/// Timestamps relative to `now`, saturated where no `u32` window can tell them apart.
pub open spec fn rebase(now: i64) -> Renaming {
    |k: FieldView, v: ValueView| if k == timestamp() { match v {
        ValueView::Int(at) => {
            let d = at as int - now as int;
            ValueView::Int(if d < -(u32::MAX as int) - 1 { (-(u32::MAX as int) - 1) as i64 }
                else if d > i64::MAX as int { i64::MAX } else { d as i64 })
        },
        _ => v,
    } } else { v }
}

/// Neither head nor tail mentions `_timestamp`.
pub open spec fn untimed(rule: RuleView) -> bool {
    forall|i: int| 0 <= i < rule_occurrences(rule).len()
        ==> (#[trigger] rule_occurrences(rule)[i]).0 != timestamp()
}

proof fn lemma_rebase_recent(seconds: u32, c: RecordView, e: RecordView, now: i64)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(now),
    ensures recent(seconds, rename_record(rebase(now), c), rename_record(rebase(now), e))
        == recent(seconds, c, e),
{}

proof fn lemma_rebase_window_start(seconds: u32, c: RecordView, h: Seq<RecordView>, now: i64)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(now),
    ensures window_start(seconds, rename_record(rebase(now), c), rename_history(rebase(now), h))
        == window_start(seconds, c, h),
    decreases h.len(),
{
    let f = rebase(now);
    let c0 = rename_record(f, c);
    let h0 = rename_history(f, h);
    if h.len() > 0 {
        assert(h0.last() == rename_record(f, h.last()));
        lemma_rebase_recent(seconds, c, h.last(), now);
        if recent(seconds, c, h.last()) {
            assert(h0.drop_last() =~= rename_history(f, h.drop_last()));
            lemma_rebase_window_start(seconds, c, h.drop_last(), now);
        }
    }
}

/// Rebasing timestamps relative to `now` leaves every untimed rule's violation unchanged.
pub proof fn lemma_rebase(rule: RuleView, c: RecordView, h: Seq<RecordView>, now: i64)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(now), untimed(rule),
    ensures ({ let c0 = rename_record(rebase(now), c); let h0 = rename_history(rebase(now), h);
        c0[timestamp()] == ValueView::Int(0)
        && rule_violated_view(rule, c, rule_history(rule, c, h))
            == rule_violated_view(rule, c0, rule_history(rule, c0, h0)) }),
{
    let f = rebase(now);
    let c0 = rename_record(f, c);
    let h0 = rename_history(f, h);
    let w = rule_history(rule, c, h);
    let w0 = rule_history(rule, c0, h0);
    match rule.last {
        None => {
            assert(w0 =~= rename_history(f, w));
        },
        Some(seconds) => {
            junco_core::verify::window::lemma_rule_history(rule, c, h);
            lemma_rebase_window_start(seconds, c, h, now);
            let k = window_start(seconds, c, h) as int;
            assert(w0 =~= rename_history(f, w)) by {
                assert(w0.len() == rename_history(f, w).len());
                assert forall|i: int| 0 <= i < w0.len() implies w0[i] == rename_history(f, w)[i] by {
                    assert(w0[i] == h0[k + i]);
                    assert(rename_history(f, w)[i] == rename_record(f, h[k + i]));
                }
            }
        },
    }
    let vals = pair_values(c, w);
    let rows = rule_occurrences(rule);
    assert forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k, x)
        && #[trigger] rows.contains((k, PatternView::Constant(v)))
        implies (f(k, x) == v <==> x == v) && value_gt(f(k, x), v) == value_gt(x, v) by {
        let i = rows.index_of((k, PatternView::Constant(v)));
        assert(rows[i].0 == k);
        assert(k != timestamp());
    }
    assert forall|k: FieldView, x: ValueView| #[trigger] vals(k, x) && c.contains_key(k)
        implies (f(k, x) == f(k, c[k]) <==> x == c[k])
            && value_gt(f(k, x), f(k, c[k])) == value_gt(x, c[k]) by {
        if k == timestamp() {
            assert(f(k, c[k]) == ValueView::Int(0));
            match x {
                ValueView::Int(_) => {},
                _ => {},
            }
        }
    }
    assert(collapse_ok(f, vals, rows, c));
    lemma_violation_collapse(rule, c, w, f);
}

/// A policy of untimed rules denies `(c, h)` iff its `timed` lowering denies the rebased inputs.
pub proof fn theorem_timed_denial(p: Seq<RuleView>, c: Record, h: Seq<Record>, now: i64)
    requires c@.contains_key(timestamp()), c@[timestamp()] == ValueView::Int(now),
        forall|i: int| 0 <= i < p.len() ==> untimed(#[trigger] p[i]),
    ensures policy_denies(p, c, h) == denies_view(p.map_values(|r: RuleView| timed(r)),
        rename_record(rebase(now), c@), rename_history(rebase(now), history_view(h))),
{
    let f = rebase(now);
    let c0 = rename_record(f, c@);
    let h0 = rename_history(f, history_view(h));
    let tp = p.map_values(|r: RuleView| timed(r));
    assert forall|i: int| 0 <= i < p.len() implies
        rule_violated(p[i], c, h) == rule_violated_view(tp[i], c0, h0) by {
        let r = p[i];
        assert(untimed(r));
        assert(!occurrence_names(r.head).contains(timestamp())) by {
            if occurrence_names(r.head).contains(timestamp()) {
                let j = occurrence_names(r.head).index_of(timestamp());
                assert(rule_occurrences(r)[j] == r.head[j]);
                assert(rule_occurrences(r)[j].0 == timestamp());
            }
        }
        lemma_rebase(r, c@, history_view(h), now);
        lemma_timed(r, c0, h0);
        assert(tp[i] == timed(r));
    }
    if policy_denies(p, c, h) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] rule_violated(p[i], c, h);
        assert(rule_violated_view(tp[i], c0, h0));
    }
    if denies_view(tp, c0, h0) {
        let i = choose|i: int| 0 <= i < tp.len() && #[trigger] rule_violated_view(tp[i], c0, h0);
        assert(rule_violated(p[i], c, h));
    }
}

} // verus!
