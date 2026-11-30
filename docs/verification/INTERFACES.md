# Reviewer interface files

The six files below are the reviewer surface of the mechanization: the definitions a reader of the
paper checks against Sections 3–5, and the only places where the meaning of a theorem is fixed.
Every other file may import from them. Records, semantics and questions define the terms used
in the monitor, analyzer, `verify/paper.rs` and both `reviewer.rs` tests.

| Interface | File | Contents | Paper |
|---|---|---|---|
| Records | `crates/history-syntax/src/spec/records.rs` | `record_view`, `record_wf`, `record_ty`, `compatible`, `ty_le`, `lub_exists`, and the DSL views | `sec:events`, `sec:rules` |
| Semantics | `crates/junco-core/src/spec/semantics.rs` | scoping (`head_scoped`, `regex_scoped`), `head_matches`, `test_sem`, `lang`, `violated_by`, `rule_wf`, `head_tails_wf`; over events: `history_view`, `rule_views`, `rule_evaluation`, `rule_violated`, `policy_denies`, `policy_permits`, `least_violation` | `def:violates`, `def:policy-violates` |
| Analysis questions | `crates/junco-core/src/spec/questions.rs` | declared domains; `refines`, `covers`, `tails_included`; symbolic records, admissibility, instance existence, capacity, and shortestness | `def:policy-refinement`, `app:policy-reduction`, `thm:search` |
| Key laws | `crates/junco-core/src/spec/hypotheses.rs` | `eq_equivalence`, `hash_respects_eq`, `key_laws` | hash-table keys |
| Monitor specification | `crates/history-semantics/src/spec/monitor.rs` | `ValidatorView`, `check_frame`, `check_step`, `check_total`, `typed_frame`, `permits_result`, `rollback_step`, `trace_safe` | `thm:matcher` at the level of `Validator` |
| Analyzer specification | `crates/history-analysis/src/spec/analyzer.rs` | `AnalyzerView`, `known_with`, `tail_constants`, capacities, `rules_of`/`without_rule`, `uncovered`/`tail_fails`, `undeclared_capacity`, `counterexample_spec`, `covered_spec`, `removal_preserves_decisions`, `redundant_spec`, `at_least_as_strict_spec`, `tail_included_spec` | coverage, counterexamples, redundancy, tail inclusion, minimality |

## Conventions

- A monitor decides on concrete records. Analyzer predicates use their field-to-value maps.
  Numeric encodings appear only in the refinement proofs. Value equality distinguishes integers
  and strings; absence is not a value and cannot bind a variable.
- The `Exhausted` verdict is vacuous in every `*_spec`; when it is returned is stated in prose in the
  analyzer specification's header.
- Numeric and record value key laws are proved in `junco_core::verify::keys`. The hash containers
  are verified over hashconsius's `index::Buckets` (`history_store::keyed::KeyedMap`).
- `AnalyzerView::known` includes registered field names and their distinguished constants.
  A failing call can retain registrations without adding the rejected rule.
- `counterexample_spec` excludes fresh values at declared coordinates. Its instance guarantee
  requires `undeclared_capacity` only at undeclared coordinates; declared coordinates need no
  spare values. `theorem_counterexample_has_instance` and `theorem_declared_fresh_rejected`
  in `crates/history-analysis/tests/reviewer.rs` expose these two guarantees.
- Successful analyzer or validator registration guarantees `rule_wf`: fields and variables are
  scoped, constants are consistently typed, and the rule fits the field capacity.
- A monitor denial carries `Denial::index`, the zero-based source-order index of its first
  violated rule. `check_step` states `least_violation` at this exact index and gives its mode;
  `stmt_monitor_check`, `stmt_matcher` and the public executable clients expose the same clause.
- `stmt_search_correct` requires `trace_steps_ok`: complete successor cases for expanded
  trace nodes only. This is the premise `lemma_trace_query_ok` discharges for the executable;
  `stmt_thm_search` and `theorem_paper_index` use this same non-global search statement.
- `resource_error` (`crates/junco-core/src/spec/semantics.rs`) admits graph budget, graph-index
  overflow, allocation, arena, identifier, revision and configured-limit errors only. It
  classifies the error kind; it does not prove that a resource was exhausted. A monitor can also
  reject a duplicate, a conflicting type, or excess field capacity. `check_total` excludes all
  three for valid input at the registry acquisition. Analyzer rule IDs are owner-specific.

## Reading order for a reviewer

1. Records (`crates/history-syntax/src/spec/records.rs`): how fields, types and rule syntax are represented.
2. Semantics (`crates/junco-core/src/spec/semantics.rs`): `lang`, `rule_violated`, `least_violation`; check against `def:violates` and
   `def:policy-violates`.
3. Monitor specification (`crates/history-semantics/src/spec/monitor.rs`): `check_step` is Theorem `thm:matcher` for
   `Validator::check`, evaluated before eviction. `trace_safe` holds for the full trace until the first eviction.
4. Analysis questions (`crates/junco-core/src/spec/questions.rs`) and analyzer specification
   (`crates/history-analysis/src/spec/analyzer.rs`): the questions and what `Holds`/`Counterexample` promise; `counterexample_spec` and
   `minimal_in_case` are the per-case minimality notions over events.
5. `crates/history-semantics/src/verify/paper.rs` collects the theorems that instantiate
   the monitor and analyzer specifications with the implementation; `tests/reviewer.rs` in `history-semantics` and `history-analysis`
   are the end-to-end statements the CI verifies.
