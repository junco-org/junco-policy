//! Window boundary and `timed` lowering lemmas for `last` rules.

use crate::spec::semantics as dsl;
use crate::spec::semantics::{
    head_matches, head_pattern, lang, occurrence_names, recent, resolve_pattern, rule_history,
    rule_start, test_sem, window_start,
};
use crate::verify::encoding as enc;
use alloc::boxed::Box;
use history_syntax::spec::records::{
    FieldView, HeadView, PatternView, RecordView, RegexView, RuleView, TestView, ValueView, since,
    timed, timestamp, windowed_tail,
};
use vstd::prelude::*;

verus! {

broadcast use vstd::seq::group_seq_lemmas;

/// The window starts at `k` when `k..h.len()` is all recent and `k == 0` or `h[k - 1]` is not.
pub proof fn lemma_window_start(seconds: u32, c: RecordView, h: Seq<RecordView>, k: int)
    requires 0 <= k <= h.len(),
        forall|j: int| k <= j < h.len() ==> recent(seconds, c, #[trigger] h[j]),
        k == 0 || !recent(seconds, c, h[k - 1]),
    ensures window_start(seconds, c, h) == k,
    decreases h.len() - k,
{
    if k == h.len() {
        if h.len() > 0 {
            assert(h.last() == h[k - 1]);
            assert(!recent(seconds, c, h.last()));
        }
    } else {
        assert(h.last() == h[h.len() - 1]);
        assert(recent(seconds, c, h.last()));
        let prefix = h.drop_last();
        assert forall|j: int| k <= j < prefix.len() implies recent(seconds, c, #[trigger] prefix[j]) by {
            assert(prefix[j] == h[j]);
        }
        if k > 0 {
            assert(prefix[k - 1] == h[k - 1]);
        }
        lemma_window_start(seconds, c, prefix, k);
    }
}

/// `window_start` never exceeds the history length and characterizes the boundary.
proof fn lemma_window_start_props(seconds: u32, c: RecordView, h: Seq<RecordView>)
    ensures window_start(seconds, c, h) <= h.len(),
        forall|j: int| window_start(seconds, c, h) <= j < h.len() ==> recent(seconds, c, #[trigger] h[j]),
        window_start(seconds, c, h) == 0 || !recent(seconds, c, h[window_start(seconds, c, h) - 1]),
    decreases h.len(),
{
    if h.len() > 0 && recent(seconds, c, h.last()) {
        let p = h.drop_last();
        lemma_window_start_props(seconds, c, p);
        let k = window_start(seconds, c, p);
        assert forall|j: int| k <= j < h.len() implies recent(seconds, c, #[trigger] h[j]) by {
            if j < p.len() {
                assert(h[j] == p[j]);
            } else {
                assert(h[j] == h.last());
            }
        }
        if k > 0 {
            assert(h[k - 1] == p[k - 1]);
        }
    }
}

/// `rule_history` is always `h.skip(rule_start)` with `rule_start <= h.len()`.
pub proof fn lemma_rule_history(rule: RuleView, c: RecordView, h: Seq<RecordView>)
    ensures rule_history(rule, c, h) == h.skip(rule_start(rule, c, h) as int),
        rule_start(rule, c, h) <= h.len(),
{
    match rule.last {
        None => {
            assert(h.skip(0) =~= h);
        },
        Some(seconds) => {
            lemma_window_start_props(seconds, c, h);
        },
    }
}

proof fn lemma_head_push_timestamp(head: HeadView, c: RecordView)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(0),
    ensures head_matches(head.push((timestamp(), PatternView::Constant(ValueView::Int(0)))), c)
        == head_matches(head, c),
{
    let h2 = head.push((timestamp(), PatternView::Constant(ValueView::Int(0))));
    if head_matches(h2, c) {
        assert forall|i: int| 0 <= i < head.len() implies
            c.contains_key((#[trigger] head[i]).0)
                && dsl::head_pattern_matches(head[i].1, c[head[i].0]) by {
            assert(h2[i] == head[i]);
        }
    }
    if head_matches(head, c) {
        assert forall|i: int| 0 <= i < h2.len() implies
            c.contains_key((#[trigger] h2[i]).0)
                && dsl::head_pattern_matches(h2[i].1, c[h2[i].0]) by {
            if i < head.len() {
                assert(h2[i] == head[i]);
            } else {
                assert(h2[i] == (timestamp(), PatternView::Constant(ValueView::Int(0))));
            }
        }
    }
}

proof fn lemma_resolve_push_timestamp(pattern: PatternView, head: HeadView, f: FieldView, c: RecordView)
    requires !occurrence_names(head).contains(timestamp()),
    ensures resolve_pattern(pattern, head.push((timestamp(), PatternView::Constant(ValueView::Int(0)))), f, c)
        == resolve_pattern(pattern, head, f, c),
{
    let h2 = head.push((timestamp(), PatternView::Constant(ValueView::Int(0))));
    let n1 = occurrence_names(head);
    let n2 = occurrence_names(h2);
    assert(n2 =~= n1.push(timestamp()));
    if f == timestamp() {
        n1.index_of_first_ensures(f);
        assert(n1.index_of_first(f) is None);
        assert(head_pattern(head, f) is None);
        n2.index_of_first_ensures(f);
        if let Some(i) = n2.index_of_first(f) {
            if i < n1.len() {
                assert(n1[i] == f);
                assert(n1.contains(f));
            }
            assert(i == head.len());
            assert(head_pattern(h2, f) == Some(PatternView::Constant(ValueView::Int(0))));
        }
    } else {
        n1.index_of_first_ensures(f);
        n2.index_of_first_ensures(f);
        match (n1.index_of_first(f), n2.index_of_first(f)) {
            (Some(i), Some(j)) => {
                if j < i {
                    assert(n1[j] == f);
                }
                if i < j {
                    assert(n2[i] == f);
                }
                assert(i == j);
                assert(h2[i] == head[i]);
            },
            (Some(i), None) => {
                assert(n2[i] == f);
                assert(n2.contains(f));
            },
            (None, Some(j)) => {
                if j < n1.len() {
                    assert(n1[j] == f);
                    assert(n1.contains(f));
                } else {
                    assert(n2[j] == timestamp());
                }
            },
            (None, None) => {},
        }
        assert(head_pattern(h2, f) == head_pattern(head, f));
    }
}

proof fn lemma_test_push_timestamp(t: TestView, head: HeadView, c: RecordView, e: RecordView)
    requires !occurrence_names(head).contains(timestamp()),
    ensures test_sem(t, head.push((timestamp(), PatternView::Constant(ValueView::Int(0)))), c, e)
        == test_sem(t, head, c, e),
    decreases t,
{
    let h2 = head.push((timestamp(), PatternView::Constant(ValueView::Int(0))));
    match t {
        TestView::Atom { pattern, .. } => {
            lemma_resolve_push_timestamp(pattern.pattern, head, pattern.field, c);
        },
        TestView::And(xs) | TestView::Or(xs) => {
            assert forall|i: int| 0 <= i < xs.len() implies
                test_sem(#[trigger] xs[i], h2, c, e) == test_sem(xs[i], head, c, e) by {
                lemma_test_push_timestamp(xs[i], head, c, e);
            }
        },
        TestView::Not(child) => lemma_test_push_timestamp(*child, head, c, e),
        TestView::True | TestView::False => {},
    }
}

proof fn lemma_lang_push_timestamp(re: RegexView, head: HeadView, c: RecordView, w: Seq<RecordView>)
    requires !occurrence_names(head).contains(timestamp()),
    ensures lang(re, head.push((timestamp(), PatternView::Constant(ValueView::Int(0)))), c, w)
        == lang(re, head, c, w),
    decreases re,
{
    let h2 = head.push((timestamp(), PatternView::Constant(ValueView::Int(0))));
    let eq = |a: RecordView, b: RecordView| a == b;
    match re {
        RegexView::Test(t) => if w.len() == 1 {
            lemma_test_push_timestamp(t, head, c, w[0]);
        },
        RegexView::Union(xs) | RegexView::Intersect(xs) | RegexView::Concat(xs) => {
            let left = |i: int, x: Seq<RecordView>| lang(xs[i], h2, c, x);
            let right = |i: int, x: Seq<RecordView>| lang(xs[i], head, c, x);
            assert forall|i: int, x: Seq<RecordView>, y: Seq<RecordView>| 0 <= i < xs.len()
                && #[trigger] enc::pointwise(x, y, eq) implies (#[trigger] left(i, x) == right(i, y)) by {
                assert(x =~= y);
                lemma_lang_push_timestamp(xs[i], head, c, x);
            }
            if re is Concat {
                assert(enc::pointwise(w, w, eq));
                enc::lemma_partition_language(w, w, eq, Some(xs.len()), left, right);
                assert(lang(re, h2, c, w) == enc::partitioned(w, Some(xs.len()), left));
                assert(lang(re, head, c, w) == enc::partitioned(w, Some(xs.len()), right));
            } else {
                assert forall|i: int| 0 <= i < xs.len() implies
                    lang(#[trigger] xs[i], h2, c, w) == lang(xs[i], head, c, w) by {
                    lemma_lang_push_timestamp(xs[i], head, c, w);
                }
            }
        },
        RegexView::Not(child) => lemma_lang_push_timestamp(*child, head, c, w),
        RegexView::Star(child) => {
            let left = |_: int, x: Seq<RecordView>| lang(*child, h2, c, x);
            let right = |_: int, x: Seq<RecordView>| lang(*child, head, c, x);
            assert forall|i: int, x: Seq<RecordView>, y: Seq<RecordView>| 0 <= i
                && #[trigger] enc::pointwise(x, y, eq) implies (#[trigger] left(i, x) == right(i, y)) by {
                assert(x =~= y);
                lemma_lang_push_timestamp(*child, head, c, x);
            }
            assert(enc::pointwise(w, w, eq));
            enc::lemma_partition_language(w, w, eq, None, left, right);
        },
        RegexView::Empty | RegexView::All | RegexView::Epsilon => {},
    }
}

proof fn lemma_since_recent(seconds: u32, head: HeadView, c: RecordView, e: RecordView)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(0),
    ensures test_sem(since(seconds), head, c, e) == recent(seconds, c, e),
{}

proof fn lemma_flatten_pair<T>(a: Seq<T>, b: Seq<T>)
    ensures seq![a, b].flatten() =~= a + b,
{
    reveal_with_fuel(Seq::flatten, 3);
}

proof fn lemma_union_intro(xs: Seq<RegexView>, i: int, head: HeadView, c: RecordView, w: Seq<RecordView>)
    requires 0 <= i < xs.len(), lang(xs[i], head, c, w),
    ensures lang(RegexView::Union(xs), head, c, w),
{
    let r = RegexView::Union(xs);
    assert(r->Union_0 == xs);
    assert(lang(r->Union_0[i], head, c, w));
}

proof fn lemma_intersect_elim(xs: Seq<RegexView>, i: int, head: HeadView, c: RecordView, w: Seq<RecordView>)
    requires 0 <= i < xs.len(), lang(RegexView::Intersect(xs), head, c, w),
    ensures lang(xs[i], head, c, w),
{
    let r = RegexView::Intersect(xs);
    assert(r->Intersect_0 == xs);
    assert(lang(r->Intersect_0[i], head, c, w));
}

proof fn lemma_windowed_tail_intro(r: RegexView, seconds: u32, head: HeadView, c: RecordView, h: Seq<RecordView>)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(0),
        lang(r, head, c, h.skip(window_start(seconds, c, h) as int)),
    ensures lang(windowed_tail(r, seconds), head, c, h),
{
    let s_test = since(seconds);
    let old_children = seq![RegexView::All, RegexView::Test(TestView::Not(Box::new(s_test)))];
    let old_prefix = RegexView::Concat(old_children);
    let u_children = seq![RegexView::Epsilon, old_prefix];
    let prefix_re = RegexView::Union(u_children);
    let star_recent = RegexView::Star(Box::new(RegexView::Test(s_test)));
    let i_children = seq![r, star_recent];
    let suffix_re = RegexView::Intersect(i_children);
    let w_children = seq![prefix_re, suffix_re];
    assert(windowed_tail(r, seconds) == RegexView::Concat(w_children));

    lemma_window_start_props(seconds, c, h);
    let k = window_start(seconds, c, h) as int;
    let p = h.take(k);
    let s = h.skip(k);
    lemma_flatten_pair(p, s);
    assert(seq![p, s].flatten() =~= h);

    if k == 0 {
        assert(lang(u_children[0], head, c, p));
        lemma_union_intro(u_children, 0, head, c, p);
    } else {
        let p_init = p.take(k - 1);
        let p_last = seq![h[k - 1]];
        lemma_flatten_pair(p_init, p_last);
        assert(seq![p_init, p_last].flatten() =~= p);
        lemma_since_recent(seconds, head, c, h[k - 1]);
        let op = seq![p_init, p_last];
        assert(lang(old_children[0], head, c, op[0]));
        assert(lang(old_children[1], head, c, op[1]));
        assert(forall|i: int| 0 <= i < old_children.len() ==> lang(old_children[i], head, c, op[i]));
        assert(lang(RegexView::Concat(old_children), head, c, p));
        assert(lang(u_children[1], head, c, p));
        lemma_union_intro(u_children, 1, head, c, p);
    }
    assert forall|i: int| 0 <= i < s.len() implies test_sem(s_test, head, c, s[i]) by {
        assert(s[i] == h[k + i]);
        lemma_since_recent(seconds, head, c, h[k + i]);
    }
    crate::verify::dsl::lemma_star_test_lang(s_test, head, c, s);
    assert(lang(i_children[0], head, c, s));
    assert(lang(i_children[1], head, c, s));
    assert(forall|i: int| 0 <= i < i_children.len() ==> lang(i_children[i], head, c, s));
    assert(lang(RegexView::Intersect(i_children), head, c, s));
    let parts = seq![p, s];
    assert(lang(w_children[0], head, c, parts[0]));
    assert(lang(w_children[1], head, c, parts[1]));
    assert(forall|i: int| 0 <= i < w_children.len() ==> lang(w_children[i], head, c, parts[i]));
    assert(lang(RegexView::Concat(w_children), head, c, h));
}

proof fn lemma_windowed_tail_elim(r: RegexView, seconds: u32, head: HeadView, c: RecordView, h: Seq<RecordView>)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(0),
        lang(windowed_tail(r, seconds), head, c, h),
    ensures lang(r, head, c, h.skip(window_start(seconds, c, h) as int)),
{
    let s_test = since(seconds);
    let old_children = seq![RegexView::All, RegexView::Test(TestView::Not(Box::new(s_test)))];
    let old_prefix = RegexView::Concat(old_children);
    let u_children = seq![RegexView::Epsilon, old_prefix];
    let prefix_re = RegexView::Union(u_children);
    let star_recent = RegexView::Star(Box::new(RegexView::Test(s_test)));
    let i_children = seq![r, star_recent];
    let suffix_re = RegexView::Intersect(i_children);
    let w_children = seq![prefix_re, suffix_re];
    assert(windowed_tail(r, seconds) == RegexView::Concat(w_children));

    let parts = choose|parts: Seq<Seq<RecordView>>|
        parts.len() == w_children.len() && h == parts.flatten()
        && forall|i: int| 0 <= i < w_children.len() ==> lang(w_children[i], head, c, parts[i]);
    let p = parts[0];
    let s = parts[1];
    assert(parts =~= seq![p, s]);
    lemma_flatten_pair(p, s);
    assert(h =~= p + s);
    let m = p.len() as int;
    assert(s =~= h.skip(m));
    assert(lang(RegexView::Union(u_children), head, c, p));
    assert(lang(RegexView::Intersect(i_children), head, c, s));
    lemma_intersect_elim(i_children, 0, head, c, s);
    lemma_intersect_elim(i_children, 1, head, c, s);
    crate::verify::dsl::lemma_star_test_lang(s_test, head, c, s);
    assert forall|j: int| m <= j < h.len() implies recent(seconds, c, #[trigger] h[j]) by {
        assert(s[j - m] == h[j]);
        assert(test_sem(s_test, head, c, s[j - m]));
        lemma_since_recent(seconds, head, c, h[j]);
    }
    let ui = choose|ui: int| 0 <= ui < u_children.len() && lang(u_children[ui], head, c, p);
    if ui == 0 {
        assert(p.len() == 0);
    } else {
        assert(ui == 1);
        assert(lang(RegexView::Concat(old_children), head, c, p));
        let c_parts = choose|cp: Seq<Seq<RecordView>>|
            cp.len() == old_children.len() && p == cp.flatten()
            && forall|i: int| 0 <= i < old_children.len() ==> lang(old_children[i], head, c, cp[i]);
        assert(c_parts =~= seq![c_parts[0], c_parts[1]]);
        lemma_flatten_pair(c_parts[0], c_parts[1]);
        assert(p =~= c_parts[0] + c_parts[1]);
        assert(lang(old_children[1], head, c, c_parts[1]));
        assert(c_parts[1].len() == 1);
        assert(m >= 1);
        assert(h[m - 1] == c_parts[1][0]);
        lemma_since_recent(seconds, head, c, h[m - 1]);
        assert(!recent(seconds, c, h[m - 1]));
    }
    lemma_window_start(seconds, c, h, m);
}

proof fn lemma_windowed_tail(r: RegexView, seconds: u32, head: HeadView, c: RecordView, h: Seq<RecordView>)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(0),
    ensures lang(windowed_tail(r, seconds), head, c, h)
        == lang(r, head, c, h.skip(window_start(seconds, c, h) as int)),
{
    if lang(r, head, c, h.skip(window_start(seconds, c, h) as int)) {
        lemma_windowed_tail_intro(r, seconds, head, c, h);
    }
    if lang(windowed_tail(r, seconds), head, c, h) {
        lemma_windowed_tail_elim(r, seconds, head, c, h);
    }
}

/// On a candidate stamped 0, the plain rule `timed(rule)` agrees with `rule` on its window.
pub proof fn lemma_timed(rule: RuleView, c: RecordView, h: Seq<RecordView>)
    requires c.contains_key(timestamp()), c[timestamp()] == ValueView::Int(0),
        !dsl::occurrence_names(rule.head).contains(timestamp()),
    ensures dsl::rule_violated_view(timed(rule), c, h)
        == dsl::rule_violated_view(rule, c, dsl::rule_history(rule, c, h)),
{
    let tr = timed(rule);
    lemma_head_push_timestamp(rule.head, c);
    if head_matches(rule.head, c) {
        match rule.last {
            None => {
                lemma_lang_push_timestamp(rule.tail, rule.head, c, h);
            },
            Some(seconds) => {
                lemma_windowed_tail(rule.tail, seconds, tr.head, c, h);
                lemma_lang_push_timestamp(
                    rule.tail,
                    rule.head,
                    c,
                    h.skip(window_start(seconds, c, h) as int),
                );
            },
        }
    }
}

} // verus!
