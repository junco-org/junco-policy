//! Policy reduction and invariance under field-local renaming of present values.
use history_syntax::RuleMode;
use history_syntax::spec::records::*;
use junco_core::spec::questions::{
    DomainsView, KnownView, covers, covers_typed, denies_view, domain_at, event_in, event_ints,
    gets_points, in_domain, in_domains, inputs_int, int_points, near, ordered_domains, refines,
    refines_typed, tails_included, tails_included_typed,
};
use junco_core::spec::semantics::*;
use junco_core::verify::{dsl, encoding as enc};
use vstd::prelude::*;

verus! {
broadcast use vstd::seq::group_seq_lemmas;

/// `P ⊑ Q` iff `P` covers every rule of `Q` (appendix `app:policy-reduction`).
pub open spec fn stmt_refines_iff_covers() -> bool {
    forall|domains: DomainsView, p: Seq<RuleView>, q: Seq<RuleView>|
        #[trigger] refines(domains, p, q) <==> forall|i: int| 0 <= i < q.len() ==> covers(domains, p, #[trigger] q[i])
}

/// Removing a covered rule changes no decision (appendix `app:policy-reduction`): with `others` the policy
/// without the rule, the two policies deny the same pairs iff `others` covers the rule.
pub open spec fn stmt_redundant_iff_covered() -> bool {
    forall|domains: DomainsView, others: Seq<RuleView>, rule: RuleView|
        #[trigger] covers(domains, others, rule) <==> forall|c: RecordView, h: Seq<RecordView>|
            in_domains(domains, c, h)
                ==> (#[trigger] denies_view(others.push(rule), c, h) == denies_view(others, c, h))
}

pub proof fn lemma_policy_denies_push(
    policy: Seq<RuleView>, rule: RuleView, c: RecordView, h: Seq<RecordView>,
)
    ensures
        denies_view(policy.push(rule), c, h)
            == (denies_view(policy, c, h) || rule_violated_view(rule, c, h)),
{
    let q = policy.push(rule);
    if denies_view(policy, c, h) {
        let i = choose|i: int| 0 <= i < policy.len() && #[trigger] rule_violated_view(policy[i], c, h);
        assert(q[i] == policy[i]);
        assert(rule_violated_view(q[i], c, h));
    }
    if rule_violated_view(rule, c, h) {
        let n = policy.len() as int;
        assert(q[n] == rule);
        assert(rule_violated_view(q[n], c, h));
    }
    if denies_view(q, c, h) {
        let i = choose|i: int| 0 <= i < q.len() && #[trigger] rule_violated_view(q[i], c, h);
        if i < policy.len() {
            assert(q[i] == policy[i]);
            assert(rule_violated_view(policy[i], c, h));
        }
    }
}

pub proof fn theorem_refines_iff_covers()
    ensures stmt_refines_iff_covers(),
{
    assert forall|domains: DomainsView, p: Seq<RuleView>, q: Seq<RuleView>|
        #[trigger] refines(domains, p, q) <==> forall|i: int| 0 <= i < q.len() ==> covers(domains, p, #[trigger] q[i])
    by {
        if refines(domains, p, q) {
            assert forall|i: int| 0 <= i < q.len() implies covers(domains, p, #[trigger] q[i]) by {
                assert forall|c: RecordView, h: Seq<RecordView>|
                    in_domains(domains, c, h) && #[trigger] rule_violated_view(q[i], c, h)
                    implies denies_view(p, c, h) by {
                    assert(denies_view(q, c, h));
                    assert(denies_view(q, c, h));
                }
            }
        }
        if forall|i: int| 0 <= i < q.len() ==> covers(domains, p, #[trigger] q[i]) {
            assert forall|c: RecordView, h: Seq<RecordView>|
                in_domains(domains, c, h) && !denies_view(p, c, h)
                implies !#[trigger] denies_view(q, c, h) by {
                if denies_view(q, c, h) {
                    let i = choose|i: int| 0 <= i < q.len() && #[trigger] rule_violated_view(q[i], c, h);
                    assert(covers(domains, p, q[i]));
                }
            }
        }
    }
}

pub proof fn theorem_redundant_iff_covered()
    ensures stmt_redundant_iff_covered(),
{
    assert forall|domains: DomainsView, others: Seq<RuleView>, rule: RuleView|
        #[trigger] covers(domains, others, rule) <==> forall|c: RecordView, h: Seq<RecordView>|
            in_domains(domains, c, h)
                ==> (#[trigger] denies_view(others.push(rule), c, h) == denies_view(others, c, h))
    by {
        if covers(domains, others, rule) {
            assert forall|c: RecordView, h: Seq<RecordView>|
                in_domains(domains, c, h)
                implies (#[trigger] denies_view(others.push(rule), c, h)
                    == denies_view(others, c, h)) by {
                lemma_policy_denies_push(others, rule, c, h);
            }
        }
        if forall|c: RecordView, h: Seq<RecordView>|
            in_domains(domains, c, h)
                ==> (#[trigger] denies_view(others.push(rule), c, h) == denies_view(others, c, h))
        {
            assert forall|c: RecordView, h: Seq<RecordView>|
                in_domains(domains, c, h) && #[trigger] rule_violated_view(rule, c, h)
                implies denies_view(others, c, h) by {
                lemma_policy_denies_push(others, rule, c, h);
                assert(denies_view(others.push(rule), c, h) == denies_view(others, c, h));
            }
        }
    }
}

pub type Renaming = spec_fn(FieldView, ValueView) -> ValueView;
pub type Values = spec_fn(FieldView, ValueView) -> bool;

pub open spec fn rename_record(f: Renaming, r: RecordView) -> RecordView {
    Map::new(r.dom(), |k: FieldView| f(k, r[k]))
}

pub open spec fn rename_history(f: Renaming, h: Seq<RecordView>) -> Seq<RecordView> {
    h.map_values(|e: RecordView| rename_record(f, e))
}

pub open spec fn pair_values(c: RecordView, h: Seq<RecordView>) -> Values {
    |k: FieldView, v: ValueView| (c.contains_key(k) && c[k] == v) ||
        exists|i: int| 0 <= i < h.len() && (#[trigger] h[i]).contains_key(k) && h[i][k] == v
}

pub open spec fn renaming_ok(f: Renaming, vals: Values, rows: HeadView) -> bool {
    &&& forall|k: FieldView, x: ValueView, y: ValueView| vals(k,x) && vals(k,y) ==>
        (#[trigger] f(k,x) == #[trigger] f(k,y) <==> x == y) && value_gt(f(k,x), f(k,y)) == value_gt(x, y)
    &&& forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] rows.contains((k,PatternView::Constant(v))) ==> (f(k,x) == v <==> x == v)
            && value_gt(f(k,x), v) == value_gt(x, v)
}

pub open spec fn values_in(r: RecordView, vals: Values) -> bool {
    forall|k: FieldView| #[trigger] r.contains_key(k) ==> vals(k,r[k])
}

spec fn relation(f: Renaming, vals: Values) -> spec_fn(RecordView, RecordView) -> bool {
    |a: RecordView, b: RecordView| values_in(a, vals) && b == rename_record(f,a)
}

/// A renaming that keeps every comparison a rule can make: equality and order against its constants, and against
/// the candidate's value at the same field (variables are field-local).
pub open spec fn collapse_ok(f: Renaming, vals: Values, rows: HeadView, c: RecordView) -> bool {
    &&& forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] rows.contains((k,PatternView::Constant(v))) ==> (f(k,x) == v <==> x == v)
            && value_gt(f(k,x), v) == value_gt(x, v)
    &&& forall|k: FieldView, x: ValueView| #[trigger] vals(k,x) && c.contains_key(k) ==>
        (f(k,x) == f(k,c[k]) <==> x == c[k]) && value_gt(f(k,x), f(k,c[k])) == value_gt(x, c[k])
}

pub proof fn lemma_renaming_collapse(f: Renaming, vals: Values, rows: HeadView, c: RecordView)
    requires renaming_ok(f,vals,rows), values_in(c,vals),
    ensures collapse_ok(f,vals,rows,c),
{
    assert forall|k: FieldView, x: ValueView| #[trigger] vals(k,x) && c.contains_key(k) implies
        (f(k,x) == f(k,c[k]) <==> x == c[k]) && value_gt(f(k,x), f(k,c[k])) == value_gt(x, c[k]) by {
        assert(vals(k,c[k]));
    }
}

proof fn child_collapse(parts: Seq<HeadView>, i: int, f: Renaming, vals: Values, c: RecordView)
    requires 0 <= i < parts.len(), collapse_ok(f,vals,parts.flatten(),c),
    ensures collapse_ok(f,vals,parts[i],c),
{
    assert forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] parts[i].contains((k,PatternView::Constant(v))) implies (f(k,x) == v <==> x == v)
            && value_gt(f(k,x), v) == value_gt(x, v) by {
        dsl::lemma_flatten_contains(parts,(k,PatternView::Constant(v)));
    }
}

pub proof fn lemma_test_collapse(t: TestView, head: HeadView, c: RecordView, e: RecordView, f: Renaming, vals: Values)
    requires collapse_ok(f,vals,test_occurrences(t),c), values_in(e,vals),
    ensures test_sem(t,head,c,e) == test_sem(t,head,rename_record(f,c),rename_record(f,e)),
    decreases t,
{
    match t {
        TestView::Atom {comparison,pattern} => {
            dsl::lemma_test_occurrences(t);
            let k = pattern.field;
            if e.contains_key(k) {
                assert(vals(k,e[k]));
                match pattern.pattern {
                    PatternView::Constant(v) => { assert(test_occurrences(t)[0] == (k,PatternView::Constant(v))); assert(test_occurrences(t).contains((k,PatternView::Constant(v)))); },
                    PatternView::Variable(_) => {},
                }
            }
        },
        TestView::And(xs) | TestView::Or(xs) => {
            let parts = test_child_occurrences(xs);
            assert forall|i: int| 0 <= i < xs.len() implies test_sem(#[trigger] xs[i],head,c,e) ==
                test_sem(xs[i],head,rename_record(f,c),rename_record(f,e)) by {
                child_collapse(parts,i,f,vals,c);
                lemma_test_collapse(xs[i],head,c,e,f,vals);
            }
        },
        TestView::Not(child) => {
            dsl::lemma_test_occurrences(t);
            lemma_test_collapse(*child,head,c,e,f,vals);
        },
        _ => {},
    }
}

proof fn lang_collapse(re: RegexView, head: HeadView, c: RecordView, w: Seq<RecordView>, rw: Seq<RecordView>, f: Renaming, vals: Values)
    requires collapse_ok(f,vals,regex_occurrences(re),c), enc::pointwise(w,rw,relation(f,vals)),
    ensures lang(re,head,c,w) == lang(re,head,rename_record(f,c),rw),
    decreases re,
{
    let rc = rename_record(f,c);
    let rel = relation(f,vals);
    match re {
        RegexView::Test(t) => if w.len() == 1 {
            assert(rel(w[0],rw[0]));
            lemma_test_collapse(t,head,c,w[0],f,vals);
        },
        RegexView::Union(xs) | RegexView::Intersect(xs) | RegexView::Concat(xs) => {
            let parts = regex_child_occurrences(xs);
            let left = |i:int, h:Seq<RecordView>| lang(xs[i],head,c,h);
            let right = |i:int, h:Seq<RecordView>| lang(xs[i],head,rc,h);
            assert forall|i:int,h:Seq<RecordView>,rh:Seq<RecordView>| 0 <= i < xs.len() &&
                #[trigger] enc::pointwise(h,rh,rel) implies (#[trigger] left(i,h) == right(i,rh)) by {
                child_collapse(parts,i,f,vals,c);
                lang_collapse(xs[i],head,c,h,rh,f,vals);
            }
            if re is Concat {
                enc::lemma_partition_language(w,rw,rel,Some(xs.len()),left,right);
                assert(lang(re,head,c,w) == enc::partitioned(w,Some(xs.len()),left));
                assert(lang(re,head,rc,rw) == enc::partitioned(rw,Some(xs.len()),right));
            } else {
                assert forall|i:int| 0 <= i < xs.len() implies lang(#[trigger] xs[i],head,c,w) == lang(xs[i],head,rc,rw) by {
                    assert(left(i,w) == right(i,rw));
                }
            }
        },
        RegexView::Not(b) => lang_collapse(*b,head,c,w,rw,f,vals),
        RegexView::Star(b) => {
            let left = |_:int,h:Seq<RecordView>| lang(*b,head,c,h);
            let right = |_:int,h:Seq<RecordView>| lang(*b,head,rc,h);
            assert forall|i:int,h:Seq<RecordView>,rh:Seq<RecordView>| 0 <= i &&
                #[trigger] enc::pointwise(h,rh,rel) implies (#[trigger] left(i,h) == right(i,rh)) by {
                lang_collapse(*b,head,c,h,rh,f,vals);
            }
            enc::lemma_partition_language(w,rw,rel,None,left,right);
        },
        _ => {},
    }
}

pub proof fn lemma_violation_collapse(rule: RuleView, c: RecordView, h: Seq<RecordView>, f: Renaming)
    requires collapse_ok(f,pair_values(c,h),rule_occurrences(rule),c),
    ensures rule_violated_view(rule,c,h) == rule_violated_view(rule,rename_record(f,c),rename_history(f,h)),
{
    let vals = pair_values(c,h);
    let occ = rule_occurrences(rule);
    let rc = rename_record(f,c);
    assert forall|i: int| 0 <= i < rule.head.len() implies (c.contains_key((#[trigger] rule.head[i]).0) &&
        head_pattern_matches(rule.head[i].1,c[rule.head[i].0])) == (rc.contains_key(rule.head[i].0) &&
        head_pattern_matches(rule.head[i].1,rc[rule.head[i].0])) by {
        let (k,p) = rule.head[i];
        assert(occ[i] == (k,p));
        assert(occ.contains((k,p)));
        if c.contains_key(k) { assert(vals(k,c[k])); }
    }
    let tail = regex_occurrences(rule.tail);
    assert forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] tail.contains((k,PatternView::Constant(v))) implies (f(k,x) == v <==> x == v)
            && value_gt(f(k,x), v) == value_gt(x, v) by {
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(rule.head,tail,(k,PatternView::Constant(v)));
    }
    assert forall|i:int| 0 <= i < h.len() implies values_in(#[trigger] h[i], vals) by {
        assert forall|k: FieldView| #[trigger] h[i].contains_key(k) implies vals(k,h[i][k]) by {
            assert(exists|j:int| 0 <= j < h.len() && (#[trigger] h[j]).contains_key(k) && h[j][k] == h[i][k]);
        }
    }
    assert(enc::pointwise(h,rename_history(f,h),relation(f,vals)));
    lang_collapse(rule.tail,rule.head,c,h,rename_history(f,h),f,vals);
}

pub proof fn lemma_test_rename(t: TestView, head: HeadView, c: RecordView, e: RecordView, f: Renaming, vals: Values)
    requires renaming_ok(f,vals,test_occurrences(t)), values_in(c,vals), values_in(e,vals),
    ensures test_sem(t,head,c,e) == test_sem(t,head,rename_record(f,c),rename_record(f,e)),
{
    lemma_renaming_collapse(f,vals,test_occurrences(t),c);
    lemma_test_collapse(t,head,c,e,f,vals);
}

proof fn lang_rename(re: RegexView, head: HeadView, c: RecordView, w: Seq<RecordView>, rw: Seq<RecordView>, f: Renaming, vals: Values)
    requires renaming_ok(f,vals,regex_occurrences(re)), values_in(c,vals), enc::pointwise(w,rw,relation(f,vals)),
    ensures lang(re,head,c,w) == lang(re,head,rename_record(f,c),rw),
{
    lemma_renaming_collapse(f,vals,regex_occurrences(re),c);
    lang_collapse(re,head,c,w,rw,f,vals);
}

pub proof fn lemma_violation_rename(rule: RuleView, c: RecordView, h: Seq<RecordView>, f: Renaming)
    requires renaming_ok(f,pair_values(c,h),rule_occurrences(rule)),
    ensures rule_violated_view(rule,c,h) == rule_violated_view(rule,rename_record(f,c),rename_history(f,h)),
{
    let vals = pair_values(c,h);
    assert forall|k: FieldView| #[trigger] c.contains_key(k) implies vals(k,c[k]) by {}
    lemma_renaming_collapse(f,vals,rule_occurrences(rule),c);
    lemma_violation_collapse(rule,c,h,f);
}

// The order collapse: at each `>`-compared field without a declared domain, an integer outside the known constants
// moves into its gap between neighbouring constants, next to the gap's lower (else upper) end, keeping its order
// against the candidate's value.

spec fn kin(ks: Set<ValueView>, y: i64) -> bool {
    ks.contains(ValueView::Int(y))
}

spec fn has_below(ks: Set<ValueView>, x: i64) -> bool {
    exists|y: i64| #[trigger] kin(ks,y) && y < x
}

spec fn is_below(ks: Set<ValueView>, x: i64, l: i64) -> bool {
    kin(ks,l) && l < x && forall|y: i64| #[trigger] kin(ks,y) && y < x ==> y <= l
}

spec fn below(ks: Set<ValueView>, x: i64) -> i64 {
    choose|l: i64| is_below(ks,x,l)
}

spec fn has_above(ks: Set<ValueView>, x: i64) -> bool {
    exists|y: i64| #[trigger] kin(ks,y) && y > x
}

spec fn is_above(ks: Set<ValueView>, x: i64, u: i64) -> bool {
    kin(ks,u) && u > x && forall|y: i64| #[trigger] kin(ks,y) && y > x ==> y >= u
}

spec fn above(ks: Set<ValueView>, x: i64) -> i64 {
    choose|u: i64| is_above(ks,x,u)
}

/// Lowest integer of the gap holding `x`.
spec fn lo(ks: Set<ValueView>, x: i64) -> int {
    if has_below(ks,x) { below(ks,x) + 1 } else { i64::MIN as int }
}

/// Highest integer of the gap holding `x`.
spec fn hi(ks: Set<ValueView>, x: i64) -> int {
    if has_above(ks,x) { above(ks,x) - 1 } else { i64::MAX as int }
}

/// Image of the candidate value `r` when it lies in the gap of `x`.
spec fn collapse_mid(ks: Set<ValueView>, r: i64, x: i64) -> int {
    if has_below(ks,x) { if r <= below(ks,x) + 2 { r as int } else { below(ks,x) + 2 } }
    else if has_above(ks,x) { if r >= above(ks,x) - 2 { r as int } else { above(ks,x) - 2 } }
    else { 1 }
}

spec fn collapse_int(ks: Set<ValueView>, r: i64, x: i64) -> int {
    if kin(ks,x) { x as int }
    else if !(lo(ks,x) <= r <= hi(ks,x)) { if has_below(ks,x) { below(ks,x) + 1 } else { above(ks,x) - 1 } }
    else if x < r { collapse_mid(ks,r,x) - 1 }
    else if x == r { collapse_mid(ks,r,x) }
    else { collapse_mid(ks,r,x) + 1 }
}

/// The renaming `theorem_order_collapse` applies, relative to the candidate `c`.
spec fn order_collapse(d: DomainsView, known: KnownView, fs: Set<FieldView>, c: RecordView) -> Renaming {
    |k: FieldView, v: ValueView| if gets_points(d,fs,k) && c.contains_key(k) && c[k] is Int && v is Int {
        ValueView::Int(collapse_int(known[k], c[k]->Int_0, v->Int_0) as i64)
    } else { v }
}

proof fn lemma_below_exists(ks: Set<ValueView>, x: i64)
    requires has_below(ks,x),
    ensures is_below(ks,x,below(ks,x)),
    decreases ks.len(),
{
    let y0 = choose|y: i64| #[trigger] kin(ks,y) && y < x;
    let t = ks.remove(ValueView::Int(y0));
    vstd::set::lemma_set_remove_len(ks, ValueView::Int(y0));
    if has_below(t,x) {
        lemma_below_exists(t,x);
        let l = below(t,x);
        let m = if l < y0 { y0 } else { l };
        assert forall|y: i64| #[trigger] kin(ks,y) && y < x implies y <= m by {
            if y != y0 { assert(kin(t,y)); }
        }
        assert(is_below(ks,x,m));
    } else {
        assert forall|y: i64| #[trigger] kin(ks,y) && y < x implies y <= y0 by {
            if y != y0 { assert(kin(t,y)); }
        }
        assert(is_below(ks,x,y0));
    }
}

proof fn lemma_above_exists(ks: Set<ValueView>, x: i64)
    requires has_above(ks,x),
    ensures is_above(ks,x,above(ks,x)),
    decreases ks.len(),
{
    let y0 = choose|y: i64| #[trigger] kin(ks,y) && y > x;
    let t = ks.remove(ValueView::Int(y0));
    vstd::set::lemma_set_remove_len(ks, ValueView::Int(y0));
    if has_above(t,x) {
        lemma_above_exists(t,x);
        let u = above(t,x);
        let m = if u > y0 { y0 } else { u };
        assert forall|y: i64| #[trigger] kin(ks,y) && y > x implies y >= m by {
            if y != y0 { assert(kin(t,y)); }
        }
        assert(is_above(ks,x,m));
    } else {
        assert forall|y: i64| #[trigger] kin(ks,y) && y > x implies y >= y0 by {
            if y != y0 { assert(kin(t,y)); }
        }
        assert(is_above(ks,x,y0));
    }
}

/// The gap of an unknown `x` holds `x` and no known integer.
proof fn lemma_region(ks: Set<ValueView>, x: i64)
    requires !kin(ks,x),
    ensures i64::MIN <= lo(ks,x) <= x <= hi(ks,x) <= i64::MAX,
        has_below(ks,x) ==> is_below(ks,x,below(ks,x)),
        has_above(ks,x) ==> is_above(ks,x,above(ks,x)),
        forall|y: i64| #[trigger] kin(ks,y) ==> (y < x ==> y < lo(ks,x)) && (y > x ==> y > hi(ks,x)),
{
    if has_below(ks,x) { lemma_below_exists(ks,x); }
    if has_above(ks,x) { lemma_above_exists(ks,x); }
}

/// An unknown image lies in its gap, within three of a known neighbour (or in `0..=2` with none known).
proof fn lemma_collapse_range(ks: Set<ValueView>, r: i64, x: i64)
    requires !kin(ks,x),
    ensures lo(ks,x) <= collapse_int(ks,r,x) <= hi(ks,x),
        has_below(ks,x) ==> below(ks,x) + 1 <= collapse_int(ks,r,x) <= below(ks,x) + 3,
        !has_below(ks,x) && has_above(ks,x) ==> above(ks,x) - 3 <= collapse_int(ks,r,x) <= above(ks,x) - 1,
        !has_below(ks,x) && !has_above(ks,x) ==> 0 <= collapse_int(ks,r,x) <= 2,
{
    lemma_region(ks,x);
}

/// A candidate value in the gap of `x` has the same gap.
proof fn lemma_same_region(ks: Set<ValueView>, x: i64, r: i64)
    requires !kin(ks,x), lo(ks,x) <= r <= hi(ks,x),
    ensures !kin(ks,r), lo(ks,r) == lo(ks,x), hi(ks,r) == hi(ks,x), collapse_mid(ks,r,r) == collapse_mid(ks,r,x),
{
    lemma_region(ks,x);
    assert(!kin(ks,r));
    lemma_region(ks,r);
    if has_below(ks,r) {
        let l = below(ks,r);
        assert(kin(ks,l) && l < x);
    }
    if has_below(ks,x) {
        let l = below(ks,x);
        assert(kin(ks,l) && l < r);
        assert(has_below(ks,r));
        let l2 = below(ks,r);
        assert(kin(ks,l2));
        assert(l2 <= l);
        assert(l <= l2);
    }
    if has_above(ks,r) {
        let u = above(ks,r);
        assert(kin(ks,u) && u > x);
    }
    if has_above(ks,x) {
        let u = above(ks,x);
        assert(kin(ks,u) && u > r);
        assert(has_above(ks,r));
        let u2 = above(ks,r);
        assert(kin(ks,u2));
        assert(u2 >= u);
        assert(u >= u2);
    }
}

/// The collapse keeps `==` and `>` against every known integer and against the candidate value `r`.
proof fn lemma_collapse_int(ks: Set<ValueView>, r: i64, x: i64)
    ensures
        i64::MIN <= collapse_int(ks,r,x) <= i64::MAX,
        forall|y: i64| #[trigger] kin(ks,y) ==>
            (collapse_int(ks,r,x) == y <==> x == y) && (collapse_int(ks,r,x) > y <==> x > y),
        (collapse_int(ks,r,x) == collapse_int(ks,r,r)) == (x == r),
        (collapse_int(ks,r,x) > collapse_int(ks,r,r)) == (x > r),
{
    let g = collapse_int(ks,r,x);
    let gr = collapse_int(ks,r,r);
    if !kin(ks,r) {
        lemma_region(ks,r);
        lemma_collapse_range(ks,r,r);
    }
    if kin(ks,x) {
        if !kin(ks,r) {
            assert(kin(ks,x));
        }
    } else {
        lemma_region(ks,x);
        lemma_collapse_range(ks,r,x);
        if kin(ks,r) {
            assert(kin(ks,r));
        } else if r < lo(ks,x) {
            let l = below(ks,x);
            assert(kin(ks,l));
            assert(l > r);
            assert(g > gr);
        } else if r > hi(ks,x) {
            let u = above(ks,x);
            assert(kin(ks,u));
            assert(u < r);
            assert(g < gr);
        } else {
            lemma_same_region(ks,x,r);
            assert(gr == collapse_mid(ks,r,x));
        }
    }
}

proof fn lemma_near(v: i64, g: int)
    requires v - 3 <= g <= v + 3, i64::MIN <= g <= i64::MAX,
    ensures near(ValueView::Int(v)).contains(ValueView::Int(g as i64)),
{
    let s = Seq::new(7, |d: int| v as int + d - 3);
    let p = |x: int| i64::MIN <= x <= i64::MAX;
    let idx = g - v + 3;
    assert(s[idx] == g);
    s.lemma_filter_contains(p, idx);
    let fl = s.filter(p);
    assert(fl.contains(g));
    let j = choose|j: int| 0 <= j < fl.len() && fl[j] == g;
    let ms = fl.map_values(|x: int| ValueView::Int(x as i64));
    assert(ms[j] == ValueView::Int(g as i64));
    assert(ms.contains(ValueView::Int(g as i64)));
    assert(near(ValueView::Int(v)) == ms.to_set());
}

/// Every image is one of the points of the known constants.
proof fn lemma_collapse_points(ks: Set<ValueView>, r: i64, x: i64)
    ensures int_points(ks).contains(ValueView::Int(collapse_int(ks,r,x) as i64)),
{
    broadcast use Set::lemma_flatten_contains, Set::lemma_map_contains;
    lemma_collapse_int(ks,r,x);
    let g = collapse_int(ks,r,x);
    if kin(ks,x) {
        lemma_near(x, g);
        assert(ks.map(|v: ValueView| near(v)).contains(near(ValueView::Int(x))));
    } else {
        lemma_region(ks,x);
        lemma_collapse_range(ks,r,x);
        if has_below(ks,x) {
            let l = below(ks,x);
            lemma_near(l, g);
            assert(ks.contains(ValueView::Int(l)));
            assert(ks.map(|v: ValueView| near(v)).contains(near(ValueView::Int(l))));
        } else if has_above(ks,x) {
            let u = above(ks,x);
            lemma_near(u, g);
            assert(ks.contains(ValueView::Int(u)));
            assert(ks.map(|v: ValueView| near(v)).contains(near(ValueView::Int(u))));
        } else {
            assert forall|v: ValueView| #[trigger] ks.contains(v) implies !(v is Int) by {
                if v is Int { assert(kin(ks, v->Int_0)); }
            }
        }
    }
}

proof fn lemma_order_collapse_ok(d: DomainsView, known: KnownView, fs: Set<FieldView>, c: RecordView,
    rows: HeadView, vals: Values)
    requires forall|k: FieldView, v: ValueView| fs.contains(k) && #[trigger] rows.contains((k, PatternView::Constant(v)))
        ==> known[k].contains(v),
    ensures collapse_ok(order_collapse(d,known,fs,c), vals, rows, c),
{
    let f = order_collapse(d,known,fs,c);
    assert forall|k: FieldView, x: ValueView, v: ValueView| #[trigger] vals(k,x) &&
        #[trigger] rows.contains((k,PatternView::Constant(v))) implies (f(k,x) == v <==> x == v)
            && value_gt(f(k,x), v) == value_gt(x, v) by {
        if gets_points(d,fs,k) && c.contains_key(k) && c[k] is Int && x is Int {
            assert(known[k].contains(v));
            lemma_collapse_int(known[k], c[k]->Int_0, x->Int_0);
            if v is Int { assert(kin(known[k], v->Int_0)); }
        }
    }
    assert forall|k: FieldView, x: ValueView| #[trigger] vals(k,x) && c.contains_key(k) implies
        (f(k,x) == f(k,c[k]) <==> x == c[k]) && value_gt(f(k,x), f(k,c[k])) == value_gt(x, c[k]) by {
        if gets_points(d,fs,k) && c[k] is Int {
            let r = c[k]->Int_0;
            lemma_collapse_int(known[k], r, r);
            if x is Int { lemma_collapse_int(known[k], r, x->Int_0); }
        }
    }
}

proof fn lemma_points_event(d: DomainsView, known: KnownView, fs: Set<FieldView>, c: RecordView, e: RecordView)
    requires event_in(d,e), event_ints(fs,e), event_ints(fs,c),
    ensures event_in(ordered_domains(d,known,fs), rename_record(order_collapse(d,known,fs,c), e)),
{
    let od = ordered_domains(d,known,fs);
    let re = rename_record(order_collapse(d,known,fs,c), e);
    assert forall|k: FieldView| #[trigger] junco_core::spec::questions::domain_at(od,k) is Some implies
        re.contains_key(k) && junco_core::spec::questions::in_domain(junco_core::spec::questions::domain_at(od,k), re[k]) by {
        if gets_points(d,fs,k) {
            assert(fs.contains(k));
            assert(od.contains_key(k));
            lemma_collapse_points(known[k], c[k]->Int_0, e[k]->Int_0);
        } else if od.contains_key(k) {
            assert(od[k] == junco_core::spec::questions::domain_at(d,k));
        }
    }
}

/// Every constant a rule compares at a field of `fs` is a known value of that field.
pub open spec fn constants_known(known: KnownView, fs: Set<FieldView>, rules: Seq<RuleView>) -> bool {
    forall|i: int, j: int| 0 <= i < rules.len() && 0 <= j < rule_constants(rules[i]).len()
        && fs.contains(#[trigger] rule_constants(rules[i])[j].0)
        ==> known[rule_constants(rules[i])[j].0].contains(rule_constants(rules[i])[j].1)
}

/// Moving every `>`-compared integer without a declared domain onto the points of its known constants changes no
/// rule's verdict, so the finite ordered domains decide the questions for all integer inputs.
pub proof fn theorem_order_collapse(d: DomainsView, known: KnownView, fs: Set<FieldView>, rules: Seq<RuleView>,
    c: RecordView, h: Seq<RecordView>) -> (out: (RecordView, Seq<RecordView>))
    requires in_domains(d, c, h), inputs_int(fs, c, h), fs.subset_of(known.dom()), constants_known(known, fs, rules),
    ensures in_domains(ordered_domains(d, known, fs), out.0, out.1), out.1.len() == h.len(),
        forall|i: int| 0 <= i < rules.len() ==> #[trigger] rule_violated_view(rules[i], out.0, out.1) == rule_violated_view(rules[i], c, h),
{
    let f = order_collapse(d,known,fs,c);
    let rc = rename_record(f,c);
    let rh = rename_history(f,h);
    let od = ordered_domains(d,known,fs);
    lemma_points_event(d,known,fs,c,c);
    assert forall|i: int| 0 <= i < rh.len() implies #[trigger] event_in(od, rh[i]) by {
        lemma_points_event(d,known,fs,c,h[i]);
    }
    assert forall|i: int| 0 <= i < rules.len() implies #[trigger] rule_violated_view(rules[i], rc, rh)
        == rule_violated_view(rules[i], c, h) by {
        let rows = rule_occurrences(rules[i]);
        assert forall|k: FieldView, v: ValueView| fs.contains(k) && #[trigger] rows.contains((k, PatternView::Constant(v)))
            implies known[k].contains(v) by {
            dsl::lemma_occurrence_constant(rows,k,v);
            let j = choose|j: int| 0 <= j < rule_constants(rules[i]).len() && rule_constants(rules[i])[j] == (k,v);
            assert(fs.contains(rule_constants(rules[i])[j].0));
        }
        lemma_order_collapse_ok(d,known,fs,c,rows,pair_values(c,h));
        lemma_violation_collapse(rules[i],c,h,f);
    }
    (rc, rh)
}

/// Denial by a slice `p` of the collapsed policy is unchanged.
proof fn lemma_denies_slice(rules: Seq<RuleView>, start: int, p: Seq<RuleView>, c: RecordView, h: Seq<RecordView>,
    c2: RecordView, h2: Seq<RecordView>)
    requires 0 <= start, start + p.len() <= rules.len(), forall|i: int| 0 <= i < p.len() ==> rules[start + i] == p[i],
        forall|i: int| 0 <= i < rules.len() ==> #[trigger] rule_violated_view(rules[i], c2, h2) == rule_violated_view(rules[i], c, h),
    ensures denies_view(p, c2, h2) == denies_view(p, c, h),
{
    assert forall|i: int| 0 <= i < p.len() implies #[trigger] rule_violated_view(p[i], c2, h2) == rule_violated_view(p[i], c, h) by {
        assert(rules[start + i] == p[i]);
        assert(rule_violated_view(rules[start + i], c2, h2) == rule_violated_view(rules[start + i], c, h));
    }
    if denies_view(p, c, h) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] rule_violated_view(p[i], c, h);
        assert(rule_violated_view(p[i], c2, h2));
    }
    if denies_view(p, c2, h2) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] rule_violated_view(p[i], c2, h2);
        assert(rule_violated_view(p[i], c, h));
    }
}

pub proof fn lemma_covers_typed(d: DomainsView, known: KnownView, fs: Set<FieldView>, p: Seq<RuleView>, r: RuleView)
    requires covers(ordered_domains(d, known, fs), p, r), fs.subset_of(known.dom()), constants_known(known, fs, p.push(r)),
    ensures covers_typed(fs, d, p, r),
{
    let rules = p.push(r);
    assert forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && inputs_int(fs, c, h)
        && #[trigger] rule_violated_view(r, c, h) implies denies_view(p, c, h) by {
        let (c2, h2) = theorem_order_collapse(d, known, fs, rules, c, h);
        assert(rules[p.len() as int] == r);
        assert(rule_violated_view(rules[p.len() as int], c2, h2));
        lemma_denies_slice(rules, 0, p, c, h, c2, h2);
    }
}

pub proof fn lemma_refines_typed(d: DomainsView, known: KnownView, fs: Set<FieldView>, p: Seq<RuleView>, q: Seq<RuleView>)
    requires refines(ordered_domains(d, known, fs), p, q), fs.subset_of(known.dom()), constants_known(known, fs, p + q),
    ensures refines_typed(fs, d, p, q),
{
    assert forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && inputs_int(fs, c, h) && !denies_view(p, c, h)
        implies !#[trigger] denies_view(q, c, h) by {
        let (c2, h2) = theorem_order_collapse(d, known, fs, p + q, c, h);
        lemma_denies_slice(p + q, 0, p, c, h, c2, h2);
        lemma_denies_slice(p + q, p.len() as int, q, c, h, c2, h2);
    }
}

pub proof fn lemma_tails_typed(d: DomainsView, known: KnownView, fs: Set<FieldView>, head: HeadView, left: RegexView,
    right: RegexView)
    requires tails_included(ordered_domains(d, known, fs), head, left, right), fs.subset_of(known.dom()),
        constants_known(known, fs, seq![RuleView { mode: RuleMode::Forbid, head, tail: left },
            RuleView { mode: RuleMode::Forbid, head, tail: right }]),
    ensures tails_included_typed(fs, d, head, left, right),
{
    let rules = seq![RuleView { mode: RuleMode::Forbid, head, tail: left }, RuleView { mode: RuleMode::Forbid, head, tail: right }];
    assert forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && inputs_int(fs, c, h) && head_matches(head, c)
        && #[trigger] lang(left, head, c, h) implies lang(right, head, c, h) by {
        let (c2, h2) = theorem_order_collapse(d, known, fs, rules, c, h);
        assert(rule_violated_view(rules[0], c2, h2) == rule_violated_view(rules[0], c, h));
        assert(rule_violated_view(rules[1], c2, h2) == rule_violated_view(rules[1], c, h));
    }
}

pub proof fn lemma_denials_typed(d: DomainsView, known: KnownView, fs: Set<FieldView>, p: Seq<RuleView>, q: Seq<RuleView>)
    requires forall|c: RecordView, h: Seq<RecordView>| in_domains(ordered_domains(d, known, fs), c, h)
            ==> #[trigger] denies_view(p, c, h) == denies_view(q, c, h),
        fs.subset_of(known.dom()), constants_known(known, fs, p + q),
    ensures forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && inputs_int(fs, c, h)
        ==> #[trigger] denies_view(p, c, h) == denies_view(q, c, h),
{
    assert forall|c: RecordView, h: Seq<RecordView>| in_domains(d, c, h) && inputs_int(fs, c, h)
        implies #[trigger] denies_view(p, c, h) == denies_view(q, c, h) by {
        let (c2, h2) = theorem_order_collapse(d, known, fs, p + q, c, h);
        lemma_denies_slice(p + q, 0, p, c, h, c2, h2);
        lemma_denies_slice(p + q, p.len() as int, q, c, h, c2, h2);
        assert(denies_view(p, c2, h2) == denies_view(q, c2, h2));
    }
}

/// The points of known constants: integers within three of a known integer, or `0..=2` with none known.
pub proof fn lemma_int_points_member(ks: Set<ValueView>, v: ValueView)
    ensures int_points(ks).contains(v) <==> match v {
        ValueView::Int(x) => if exists|a: ValueView| #[trigger] ks.contains(a) && a is Int {
                exists|i: i64| #[trigger] ks.contains(ValueView::Int(i)) && i - 3 <= x <= i + 3
            } else { 0 <= x <= 2 },
        _ => false,
    },
{
    broadcast use Set::lemma_flatten_contains, Set::lemma_map_contains;
    let m = ks.map(|a: ValueView| near(a));
    if exists|a: ValueView| #[trigger] ks.contains(a) && a is Int {
        assert(int_points(ks) == m.flatten());
        if int_points(ks).contains(v) {
            let s = choose|s: Set<ValueView>| #[trigger] m.contains(s) && s.contains(v);
            let a = choose|a: ValueView| #[trigger] ks.contains(a) && s == near(a);
            if let ValueView::Int(i) = a {
                let sq = Seq::new(7, |d: int| i as int + d - 3);
                let p = |x: int| i64::MIN <= x <= i64::MAX;
                let fl = sq.filter(p);
                let ms = fl.map_values(|x: int| ValueView::Int(x as i64));
                assert(near(a) == ms.to_set());
                assert(ms.contains(v));
                let j = choose|j: int| 0 <= j < ms.len() && ms[j] == v;
                sq.lemma_filter_pred(p, j);
                assert(fl.contains(fl[j]));
                sq.lemma_filter_contains_rev(p, fl[j]);
                let dd = choose|dd: int| 0 <= dd < sq.len() && sq[dd] == fl[j];
                assert(ks.contains(ValueView::Int(i)));
            } else {
                assert(!s.contains(v));
            }
        }
        if let ValueView::Int(x) = v {
            if exists|i: i64| #[trigger] ks.contains(ValueView::Int(i)) && i - 3 <= x <= i + 3 {
                let i = choose|i: i64| #[trigger] ks.contains(ValueView::Int(i)) && i - 3 <= x <= i + 3;
                lemma_near(i, x as int);
                assert(m.contains(near(ValueView::Int(i))));
            }
        }
    }
}

proof fn lemma_ordered_event(d: DomainsView, known: KnownView, fs: Set<FieldView>, e: RecordView)
    requires event_in(ordered_domains(d, known, fs), e),
        forall|k: FieldView| #[trigger] fs.contains(k) ==> (domain_at(d,k) matches Some(vs) ==> forall|v: ValueView| #[trigger] vs.contains(v) ==> v is Int),
    ensures event_in(d, e), event_ints(fs, e),
{
    let o = ordered_domains(d, known, fs);
    assert forall|k: FieldView| #[trigger] domain_at(d, k) is Some implies e.contains_key(k) && in_domain(domain_at(d, k), e[k]) by {
        assert(o.contains_key(k));
        assert(domain_at(o, k) is Some);
    }
    assert forall|k: FieldView| #[trigger] fs.contains(k) implies e.contains_key(k) && e[k] is Int by {
        assert(o.contains_key(k));
        assert(domain_at(o, k) is Some);
        if gets_points(d, fs, k) {
            lemma_int_points_member(known[k], e[k]);
        } else {
            assert(domain_at(d, k)->Some_0.contains(e[k]));
        }
    }
}

pub proof fn lemma_ordered_instance(d: DomainsView, known: KnownView, fs: Set<FieldView>, c: RecordView, h: Seq<RecordView>)
    requires in_domains(ordered_domains(d, known, fs), c, h), fs.subset_of(known.dom()),
        forall|k: FieldView| #[trigger] fs.contains(k) ==> (domain_at(d,k) matches Some(vs) ==> forall|v: ValueView| #[trigger] vs.contains(v) ==> v is Int),
    ensures in_domains(d, c, h), inputs_int(fs, c, h),
{
    lemma_ordered_event(d, known, fs, c);
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] event_in(d, h[i]) by {
        assert(event_in(ordered_domains(d, known, fs), h[i]));
        lemma_ordered_event(d, known, fs, h[i]);
    }
    assert forall|i: int| 0 <= i < h.len() implies #[trigger] event_ints(fs, h[i]) by {
        assert(event_in(ordered_domains(d, known, fs), h[i]));
        lemma_ordered_event(d, known, fs, h[i]);
    }
}

pub open spec fn stmt_genericity() -> bool {
    forall|r: RuleView,c: RecordView,h: Seq<RecordView>,f: Renaming| renaming_ok(f,pair_values(c,h),rule_occurrences(r)) ==>
        rule_violated_view(r,c,h) == #[trigger] rule_violated_view(r,rename_record(f,c),rename_history(f,h))
}

pub proof fn theorem_genericity()
    ensures stmt_genericity(),
{
    assert forall|r: RuleView,c: RecordView,h: Seq<RecordView>,f: Renaming| renaming_ok(f,pair_values(c,h),rule_occurrences(r)) implies
        rule_violated_view(r,c,h) == #[trigger] rule_violated_view(r,rename_record(f,c),rename_history(f,h)) by {
        lemma_violation_rename(r,c,h,f);
    }
}
} // verus!
