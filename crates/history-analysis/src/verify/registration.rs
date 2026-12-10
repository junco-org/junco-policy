//! What registration retains, including partial registration on an error.

use crate::analyzer::Constants;
use crate::spec::analyzer::{known_at, known_le, known_with, rule_known};
use crate::verify::constant_book;
use crate::verify::frontend::{
    constants_frame, constants_wf, known_values, lemma_encoded_code, lemma_field_book,
    lemma_field_entry_source, lemma_known_member,
};
use history_syntax::{Component, Rule, Value, spec::records::*};
use junco_core::compile::{
    FieldResolver, RegistryView, field_at_coord, lemma_registry_named, registry_names,
};
use junco_core::flat::{FlatHead, FlatPair, FlatRegex, FlatRule, FlatTerm, FlatTest};
use junco_core::spec::{questions::constants_at, semantics as dsl};
use junco_core::verify::{
    dsl as occurrence, encoding as enc, flatten as fl, record_language as record,
};
use vstd::prelude::*;

verus! {
broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas,
    vstd::map::group_map_lemmas, vstd::set::group_set_lemmas};

// A source constant retains both the authored field name and the literal's strict value view.
spec fn represents_literal(p: FlatPair<Value>, fields: RegistryView, k: FieldView, v: ValueView,
    f: Component, x: Value) -> bool {
    field_at_coord(fields, f, k) && x@ == v && enc::source_constant(p, f, x)
}

proof fn lemma_test_literal(p: FlatPair<Value>, id: nat, t: TestView, head: HeadView, fields: RegistryView,
    k: FieldView, v: ValueView, negated: bool)
    requires fl::test_represents(p.tests@, id, t, head, fields, negated),
        dsl::test_occurrences(t).contains((k, PatternView::Constant(v))),
    ensures exists|f: Component, x: Value| #[trigger] represents_literal(p, fields, k, v, f, x),
    decreases t,
{
    reveal_with_fuel(fl::test_represents, 2);
    occurrence::lemma_test_occurrences(t);
    let row = (k, PatternView::Constant(v));
    match t {
        TestView::Atom { comparison, pattern } => {
            assert(row == (pattern.field, pattern.pattern));
            fl::lemma_test_operands(p.tests@[id as int]);
            // Neq lowers to an And or Or: its first operand tests the literal, the second tests absence.
            let i = if comparison is Neq { fl::test_operands(p.tests@[id as int])[0] as int } else { id as int };
            assert(0 <= i < p.tests@.len());
            assert(p.tests@[i] is Atom || p.tests@[i] is Gt);
            if let FlatTest::Atom { field, term, .. } | FlatTest::Gt { field, term, .. } = p.tests@[i] {
                assert(fl::atom_term_represents(field, term, pattern, head, fields));
                if let FlatTerm::Constant(x) = term {
                    enc::lemma_test_source_constant(p, i);
                    assert(enc::test_constant_of(p.tests@[i])(field, x));
                    assert(represents_literal(p, fields, k, v, field, x));
                }
            }
        },
        TestView::And(xs) | TestView::Or(xs) => {
            let parts = xs.map_values(|t: TestView| dsl::test_occurrences(t));
            assert(parts.flatten().contains(row));
            occurrence::lemma_flatten_contains(parts, row);
            let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(row);
            let ids = fl::test_operands(p.tests@[id as int]);
            assert(parts[i] == dsl::test_occurrences(xs[i]));
            lemma_test_literal(p, ids[i] as nat, xs[i], head, fields, k, v, negated);
        },
        TestView::Not(child) => lemma_test_literal(p, id, *child, head, fields, k, v, !negated),
        _ => {},
    }
}

proof fn lemma_regex_literal(p: FlatPair<Value>, id: nat, r: RegexView, head: HeadView, fields: RegistryView,
    k: FieldView, v: ValueView)
    requires fl::regex_represents(p.tests@, p.regexes@, id, r, head, fields),
        dsl::regex_occurrences(r).contains((k, PatternView::Constant(v))),
    ensures exists|f: Component, x: Value| #[trigger] represents_literal(p, fields, k, v, f, x),
    decreases r,
{
    reveal_with_fuel(fl::regex_represents, 2);
    occurrence::lemma_regex_occurrences(r);
    match r {
        RegexView::Test(t) => if let FlatRegex::Test(j) = p.regexes@[id as int] {
            lemma_test_literal(p, j as nat, t, head, fields, k, v, false);
        },
        RegexView::Star(child) | RegexView::Not(child) => match p.regexes@[id as int] {
            FlatRegex::Star(j) | FlatRegex::Complement(j) =>
                lemma_regex_literal(p, j as nat, *child, head, fields, k, v),
            _ => {},
        },
        RegexView::Concat(xs) | RegexView::Union(xs) | RegexView::Intersect(xs) => {
            let row = (k, PatternView::Constant(v));
            let parts = xs.map_values(|r: RegexView| dsl::regex_occurrences(r));
            assert(parts.flatten().contains(row));
            occurrence::lemma_flatten_contains(parts, row);
            let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(row);
            let ids = fl::regex_operands(p.regexes@[id as int]);
            assert(parts[i] == dsl::regex_occurrences(xs[i]));
            lemma_regex_literal(p, ids[i] as nat, xs[i], head, fields, k, v);
        },
        _ => {},
    }
}

proof fn lemma_rule_literal(rule: Rule, flat: FlatRule<Value>, fields: RegistryView, k: FieldView, v: ValueView)
    requires fl::flattened(rule, flat, fields), dsl::rule_constants(rule@).contains((k,v)),
    ensures exists|f: Component, x: Value| #[trigger] represents_literal(flat.source, fields, k, v, f, x),
{
    let p = flat.source;
    let row = (k, PatternView::Constant(v));
    occurrence::lemma_occurrence_constant(dsl::rule_occurrences(rule@), k, v);
    vstd::seq_lib::lemma_seq_concat_contains_all_elements(rule.head@, dsl::regex_occurrences(rule.tail@), row);
    if rule.head@.contains(row) {
        let j = rule.head@.index_of(row);
        assert(rule.head@[j] == row);
        assert(fl::row_has_slot(p.head@, fields, row));
        let i = choose|i: int| fl::slot_for(p.head@, fields, i, row);
        let f = enc::field_at(i);
        if let FlatHead::Constant(x) = p.head@[i] {
            enc::lemma_head_source_constant(p, i);
            assert(enc::head_constant_of(p.head@[i], f)(f, x));
            assert(represents_literal(p, fields, k, v, f, x));
        }
    } else {
        lemma_regex_literal(p, p.root as nat, rule.tail@, rule.head@, fields, k, v);
    }
}

proof fn lemma_rule_names(rule: Rule, flat: FlatRule<Value>, fields: RegistryView)
    requires fl::flattened(rule, flat, fields),
    ensures dsl::rule_fields(rule@).subset_of(registry_names(fields)),
{
    let p = flat.source;
    fl::lemma_regex_installed(p.tests@, p.regexes@, p.root as nat, rule.tail@, rule.head@, fields, p.head@.len());
    let rows = dsl::rule_occurrences(rule@);
    let names = dsl::occurrence_names(rows);
    names.to_set_ensures();
    assert forall|k: FieldView| #[trigger] names.to_set().contains(k) implies registry_names(fields).contains(k) by {
        let i = names.index_of(k);
        assert(rows[i].0 == k);
        if i < rule.head@.len() {
            assert(rule.head@[i] == rows[i]);
            assert(rule.head@.contains(rows[i]));
        } else {
            assert(dsl::regex_occurrences(rule.tail@)[i - rule.head@.len()] == rows[i]);
            assert(dsl::regex_occurrences(rule.tail@).contains(rows[i]));
        }
        assert(fl::row_installed(rows[i], fields));
    }
}

spec fn for_name(k: FieldView) -> spec_fn((FieldView,ValueView)) -> bool {
    |p: (FieldView,ValueView)| p.0 == k
}

proof fn lemma_rule_member(rule: RuleView, k: FieldView, v: ValueView)
    ensures known_at(rule_known(rule), k).contains(v) == dsl::rule_constants(rule).contains((k,v)),
{
    let cs = dsl::rule_constants(rule);
    let pred = for_name(k);
    let at = cs.filter(pred);
    let vs = at.map_values(|p: (FieldView, ValueView)| p.1);
    vs.to_set_ensures();
    if cs.contains((k,v)) {
        cs.lemma_filter_contains(pred, cs.index_of((k,v)));
        let i = at.index_of((k,v));
        assert(at[i] == (k,v));
        assert(vs[i] == v);
        let rows = dsl::rule_occurrences(rule);
        occurrence::lemma_occurrence_constant(rows, k, v);
        let j = rows.index_of((k, PatternView::Constant(v)));
        let names = dsl::occurrence_names(rows);
        assert(names[j] == k);
        names.to_set_ensures();
        assert(rule_known(rule).contains_key(k));
    } else if constants_at(cs, k).contains(v) {
        let i = vs.index_of(v);
        assert(vs[i] == v);
        cs.lemma_filter_pred(pred, i);
        assert(at[i] == (k,v));
        assert(at.contains((k,v)));
        cs.lemma_filter_contains_rev(pred, (k,v));
    }
}

pub(crate) proof fn lemma_lowered_literal(p: FlatPair<Value>, target: FlatPair<u64>, book: enc::Codebook<Value>,
    f: Component, x: Value)
    requires enc::source_constant(p, f, x), enc::lowering(p, target, book, record::value_equality()),
    ensures exists|code: u64| #[trigger] enc::encoded(book, record::value_equality(), f, x, code),
{
    if exists|i: int| 0 <= i < p.head@.len() && enc::field_at(i) == f && #[trigger] p.head@[i] == FlatHead::Constant(x) {
        let i = choose|i: int| 0 <= i < p.head@.len() && enc::field_at(i) == f && #[trigger] p.head@[i] == FlatHead::Constant(x);
        assert(enc::head_encoded(p.head@[i], target.head@[i], f, book, record::value_equality()));
        if let FlatHead::Constant(code) = target.head@[i] {
            assert(enc::encoded(book, record::value_equality(), f, x, code));
        }
    } else {
        let i = choose|i: int| 0 <= i < p.tests@.len() && match #[trigger] p.tests@[i] {
            FlatTest::Atom { field, term: FlatTerm::Constant(value), .. }
            | FlatTest::Gt { field, term: FlatTerm::Constant(value), .. } => field == f && value == x,
            _ => false,
        };
        assert(enc::test_encoded(p.tests@[i], target.tests@[i], book, record::value_equality()));
        match target.tests@[i] {
            FlatTest::Atom { term: FlatTerm::Constant(code), .. } | FlatTest::Gt { term: FlatTerm::Constant(code), .. } => {
                assert(enc::encoded(book, record::value_equality(), f, x, code));
            },
            _ => {},
        }
    }
}

spec fn names_value(c: Constants, k: FieldView, v: ValueView, j: int) -> bool {
    0 <= j < c.values@.len() && c.registry.fields()[c.values@[j].0.0 as int].0 == k && c.values@[j].1@ == v
}

proof fn lemma_value_index(c: Constants, k: FieldView, v: ValueView) -> (j: int)
    requires constants_wf(c), known_at(known_values(c), k).contains(v),
    ensures names_value(c,k,v,j),
{
    lemma_known_member(c,k,v);
    choose|j: int| 0 <= j < c.values@.len() && c.registry.fields()[(#[trigger] c.values@[j]).0.0 as int].0 == k
        && c.values@[j].1@ == v
}

proof fn lemma_known_frame(a: Constants, b: Constants)
    requires constants_wf(a), constants_wf(b), constants_frame(a,b),
    ensures known_le(known_values(a),known_values(b)),
{
    let ka = known_values(a); let kb = known_values(b);
    assert forall|k: FieldView| #[trigger] ka.contains_key(k) implies kb.contains_key(k) && ka[k].subset_of(kb[k]) by {
        lemma_registry_named(a.registry.fields(), k);
        let i = choose|i: int| 0 <= i < a.registry.fields().len() && (#[trigger] a.registry.fields()[i]).0 == k;
        assert(b.registry.fields()[i].0 == k);
        lemma_registry_named(b.registry.fields(), k);
        assert forall|v: ValueView| ka[k].contains(v) implies kb[k].contains(v) by {
            let j = lemma_value_index(a,k,v);
            assert(b.values@[j] == a.values@[j]);
            assert(b.registry.fields()[a.values@[j].0.0 as int].0 == k);
            lemma_known_member(b,k,v);
        }
    }
}

pub(crate) proof fn lemma_registry_growth(before: Constants, after: Constants, rule: Rule)
    requires constants_wf(before), constants_wf(after), constants_frame(before,after), before.values@ == after.values@,
        fl::registry_from(before.registry.fields(), after.registry.fields(), rule@),
    ensures known_le(known_values(before), known_values(after)),
        known_le(known_values(after), known_with(known_values(before),rule_known(rule@))),
{
    lemma_known_frame(before,after);
    let a = known_values(before); let b = known_values(after); let both = known_with(a,rule_known(rule@));
    assert forall|k: FieldView| #[trigger] b.contains_key(k) implies b[k].subset_of(both[k]) by {
        assert(both.contains_key(k));
        assert forall|v: ValueView| b[k].contains(v) implies both[k].contains(v) by {
            let j = lemma_value_index(after,k,v);
            let f = before.values@[j].0.0 as int;
            assert(0 <= f < before.registry.fields().len());
            assert(after.registry.fields()[f].0 == before.registry.fields()[f].0);
            lemma_known_member(before,k,v);
            assert(known_at(a,k).contains(v));
        }
    }
}

pub(crate) proof fn lemma_growth_bound(before: Constants, after: Constants, rule: Rule, flat: FlatRule<Value>)
    requires constants_wf(before), constants_wf(after), constants_frame(before,after),
        fl::registry_from(before.registry.fields(),after.registry.fields(),rule@), fl::flattened(rule,flat,after.registry.fields()),
        enc::grows_by(constant_book(before),constant_book(after),enc::source_constants(flat.source)),
    ensures known_le(known_values(before),known_values(after)),
        known_le(known_values(after),known_with(known_values(before),rule_known(rule@))),
{
    lemma_known_frame(before,after);
    fl::lemma_flattened_constants(rule,flat,after.registry.fields());
    let a = known_values(before); let b = known_values(after); let both = known_with(a,rule_known(rule@));
    let old_book = constant_book(before); let new_book = constant_book(after);
    assert forall|k: FieldView| #[trigger] b.contains_key(k) implies b[k].subset_of(both[k]) by {
        assert(both.contains_key(k));
        assert forall|v: ValueView| b[k].contains(v) implies both[k].contains(v) by {
            let j = lemma_value_index(after,k,v);
            let (f, x) = after.values@[j]; let n = f.0 as int;
            lemma_field_book(after,f,(j+1) as nat);
            let i = new_book[n].index_of((x,(j+1) as u64));
            assert(new_book[n][i] == (x,(j+1) as u64));
            if exists|h: int| 0 <= h < old_book[n].len() && (#[trigger] old_book[n][h]).0 == x {
                let h = choose|h: int| 0 <= h < old_book[n].len() && (#[trigger] old_book[n][h]).0 == x;
                lemma_field_entry_source(before.values@,f,h);
                let l = old_book[n][h].1 as int - 1;
                assert(before.values@[l] == (f,x));
                assert(after.registry.fields()[n].0 == before.registry.fields()[n].0);
                lemma_known_member(before,k,v);
                assert(known_at(a,k).contains(v));
            } else {
                assert(enc::source_constant(flat.source,f,x));
                assert(dsl::rule_constants(rule@).contains((k,v)));
                lemma_rule_member(rule@,k,v);
            }
        }
    }
}

/// A stored rule's constants are known: lowering interned each of its literals.
pub(crate) proof fn lemma_stored_known(c: Constants, rule: Rule, flat: FlatRule<Value>, target: FlatPair<u64>,
    k: FieldView, v: ValueView)
    requires constants_wf(c), fl::flattened(rule, flat, c.registry.fields()),
        enc::lowering(flat.source, target, constant_book(c), record::value_equality()),
        dsl::rule_constants(rule@).contains((k, v)),
    ensures known_values(c).contains_key(k) && known_values(c)[k].contains(v),
{
    let fields = c.registry.fields(); let book = constant_book(c);
    lemma_rule_literal(rule, flat, fields, k, v);
    let (f, x) = choose|f: Component, x: Value| represents_literal(flat.source, fields, k, v, f, x);
    lemma_lowered_literal(flat.source, target, book, f, x);
    let code = choose|code: u64| enc::encoded(book, record::value_equality(), f, x, code);
    lemma_encoded_code(c, f, x, code);
    let j = code as int - 1;
    assert(names_value(c, k, v, j));
    lemma_known_member(c, k, v);
}

pub(crate) proof fn lemma_rule_evidence(before: Constants, after: Constants, rule: Rule,
    flat: FlatRule<Value>, target: FlatPair<u64>)
    requires constants_wf(before), constants_wf(after), constants_frame(before,after),
        fl::registry_from(before.registry.fields(),after.registry.fields(),rule@), fl::flattened(rule,flat,after.registry.fields()),
        enc::lowering(flat.source,target,constant_book(after),record::value_equality()),
        enc::grows_by(constant_book(before),constant_book(after),enc::source_constants(flat.source)),
    ensures known_values(after) == known_with(known_values(before),rule_known(rule@)),
{
    lemma_growth_bound(before,after,rule,flat);
    let fields = after.registry.fields(); let book = constant_book(after);
    lemma_rule_names(rule,flat,fields);
    let a = known_values(before); let b = known_values(after); let own = rule_known(rule@); let both = known_with(a,own);
    assert(b.dom() =~= both.dom());
    assert forall|k: FieldView| #[trigger] both.contains_key(k) implies b[k] == both[k] by {
        assert forall|v: ValueView| both[k].contains(v) implies b[k].contains(v) by {
            if !known_at(a,k).contains(v) {
                lemma_rule_member(rule@,k,v);
                lemma_rule_literal(rule,flat,fields,k,v);
                let (f,x) = choose|f: Component, x: Value| represents_literal(flat.source,fields,k,v,f,x);
                lemma_lowered_literal(flat.source,target,book,f,x);
                let code = choose|code: u64| enc::encoded(book,record::value_equality(),f,x,code);
                lemma_encoded_code(after,f,x,code);
                let j = code as int - 1;
                assert(names_value(after,k,v,j));
                lemma_known_member(after,k,v);
            }
        }
        assert(b[k] =~= both[k]);
    }
    assert(b =~= both);
}
} // verus!
