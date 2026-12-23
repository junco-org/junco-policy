# Checking the proofs

Junco's runtime monitor and its policy analyzer are written in Rust and verified with Verus
against the denotational semantics of the paper. This guide says what is proved, under which
assumptions, what is trusted, where each result of the paper is mechanized, and how to re-run
the proofs. Paths are relative to the repository root.

## What is proved

The monitor statements use concrete `Record`s. The analyzer statements use their field-to-value
views. Six interface files define the terms used by the public proof clients:

| File | Defines |
|---|---|
| `crates/history-syntax/src/spec/records.rs` | record, value and rule views; field types, compatibility and least upper bounds |
| `crates/junco-core/src/spec/semantics.rs` | the paper's semantics: head matching, tests, tail languages, rule and policy violation |
| `crates/junco-core/src/spec/questions.rs` | the analysis questions (coverage, refinement, tail inclusion) and symbolic counterexamples |
| `crates/junco-core/src/spec/hypotheses.rs` | equality and hash laws for numeric and value keys |
| `crates/history-semantics/src/spec/monitor.rs` | what each monitor call does |
| `crates/history-analysis/src/spec/analyzer.rs` | what each analyzer query returns |

`docs/verification/INTERFACES.md` lists their definitions. The theorems below are restated as
Verus clients of these files in `crates/history-semantics/tests/reviewer.rs` (monitor) and
`crates/history-analysis/tests/reviewer.rs` (analyzer), which use public items only.

**Monitor.** For a policy $P$ (a sequence of rules), committed history $u$ and request $e$,
`Validator::check` returns one of:

- *grant*: no rule of $P$ is violated by $e$ after $u$. The history becomes $u[k..]\,e$,
  where $k=0$ without a memory limit;
- *denial*: the history stays $u$, and the denial carries the index and mode of the first rule
  of $P$ that $e$ violates after $u$;
- *an error*: the history stays $u$. A duplicate field, a declared field of the wrong type, or a
  missing declared field is reported at the first offending field (`input_valid` rules these
  out). The other possible errors are resource failures (`resource_error`).

The contract restricts the kind of error but does not prove that a resource was exhausted:
allocation failures come from trusted wrappers that may fail at any time, and each rule has a
fixed 100 KiB graph budget.
Until the first eviction, every state reached by `check` and `rollback` from a new validator
is trace safe (`theorem_trace_safe`): each committed event was permitted by every rule against
its preceding history. This does not hold for arbitrary suffixes: removing an edit can leave
a release whose prerequisite is no longer present in the retained records.
`Validator::permits` answers the same question without committing.
The type guarantees use the store's declared record type $T$. Every committed record inhabits
it ($\mathrm{type}(r) <: T$: all declared fields present with their types, extra fields
allowed), and every retained rule's field types are below $T$ (`lemma_validator_typed`).

**Analyzer.** `PolicyAnalyzer` holds rules over a declared record type (the store's, one to eight
typed fields) and optional finite domains for its fields. Every candidate and history record is
assumed to carry every declared field. Its four queries answer, for every such candidate and
history inside the declared domains:

| Query | Question |
|---|---|
| `tail_included(head, left, right)` | for every candidate matching `head`, is every history in `left` also in `right`? |
| `covered(rule, by)` | do the rules `by` deny every request that `rule` denies? |
| `redundant(rule, policy)` | does removing `rule` from `policy` change no decision? |
| `at_least_as_strict(p, q)` | does policy `p` deny every request that policy `q` denies? |

Each query terminates and returns `Holds`, a counterexample, `Exhausted`, or an error.

- `Holds` implies the property, with no further assumption.
- A counterexample contains named records that name every declared field
  (`theorem_counterexample_total`). A field holds a constant or a fresh identifier. Every
  admissible assignment to the fresh identifiers refutes the property. A field with a finite
  domain is never fresh. An instance exists when each field without a finite domain has enough
  distinct values of its type outside the known constants (`theorem_counterexample_has_instance`).
  Records of the declared type within the domains are inputs of every verdict
  (`theorem_typed_trace`).
- A counterexample has a shortest history: among all counterexamples for `tail_included`; among
  the counterexamples whose candidate agrees on equality to each known constant
  for the other queries; for `at_least_as_strict`, among those the same rule of `q` denies.
- The contracts make no claim about `Exhausted` (the implementation returns it when a search or
  compilation exceeds the graph budget). For owned identifiers, well-scoped rules with
  compatible types, and fields of the record type, errors are resource failures. Invalid rule
  IDs, conflicting constants, and undeclared fields have distinct input errors.

Rule vacuity (a rule that denies nothing, or denies every request its head matches) is decided
with `at_least_as_strict` (`theorem_vacuity_corollaries`). If `at_least_as_strict(p, q)` returns
`Holds`, a monitor for `q` permits every request inside the domains that a monitor for `p`
grants (`theorem_analyzer_to_monitor`).

**The paper's theorems.** `crates/history-semantics/src/verify/paper.rs` maps each result of
Sections 4 and 5 to its mechanized statement and proof, and `theorem_paper_index` proves them; the
analyzer's guarantees above are proved in `history-analysis`. The
executable code is verified against these statements: the derivative (`derivative_correct`) and
history fold (`residual_folds`) of the monitor, and the analyzer's search (`Search::run` ensures
`search_result`, which states Theorem `thm:search` for every answer other than `Exhausted`).

## Assumptions

- **Records.** No caller-supplied event laws. Missing fields satisfy neither equality nor
  inequality; a head variable requires a present value. A store admits one to eight distinct
  field names. Integer and string byte encodings are injective and never collide with absence.
- **Hashing.** The hash containers are verified code (`history_store::keyed::KeyedMap`) and
  `hash_respects_eq` is proved for every built-in key type, so no hashing law is assumed for them.
  The successor cache's trusted contract separately assumes that the derived hashing of its key
  type agrees with its equality.
- **Declared record type.** The analyzer assumes every candidate and history record carries
  every declared field; the store enforces it (`HistoryError::MissingField`). A finite domain
  further requires a value from the nonempty, single-type domain. The monitor does not check
  analyzer domain assumptions.
- **Capacity.** Analyzer constants have 32-bit IDs, starting at one.
- **Toolchain.** Verus, Z3 and Rust at the versions below.

## What is trusted

`TRUST.md`, generated by `scripts/trust-scan.sh`, lists trusted native boundaries and library
specifications at their current source locations. The latter can be checked against the real
implementations with `scripts/spec-check.sh`. The inventory lists the verified helper crates
`verus-bumpalo` and `hashconsius` separately. No algorithm of
the compiler, normalizer, derivative, matcher, evaluator or search is trusted. The root crate
(`src/`), which provides the lock and flow policies used in the evaluation, is not verified: it
calls the verified decision procedures and commits events itself.

## Differences from the paper

1. Records have named, optional fields. A flat numeric event uses the store's coordinates and
   reserves zero for absence. A source comparison against an absent field is false. The analyzer
   assumes, like the paper's tuples, that every declared field is present.
2. Rule variables are named and scoped rather than positional.
3. Value equality compares the concrete integer or string, including its type.
4. Policies are sequences, and the monitor reports the first violated rule in source order.
5. The analyzer covers `require` rules as well as `forbid` rules, through the complement of the
   tail.
6. Declared finite domains are supported in addition to infinite domains.
7. Every search may stop with `Exhausted` at its graph budget; the paper's search always answers.
8. Refinement is reduced rule by rule, splitting each rule's head on the other policy's constants
   (`stmt_refines_iff_covers`, `stmt_policy_reduction`), without appending the candidate event as
   Proposition `prop:policy` does.
9. The implementation splits a compared component into one case per undecided constant and one
   case different from all of them, a coarser partition than $\mathrm{Split}$; the theorems hold
   for every partition with the properties of `def:split`.
10. The implemented simulation applies a subset of the rules of Figure `fig:simulation`.
11. Lemmas `lem:succ` and `lem:uniform` are one statement over successor cases
    (`stmt_successor_cases`); the implementation's cases are proved correct by
    `lemma_emitted_steps`.
12. The normalizing constructors are verified directly against the language of the expression
    they build, rather than through the paper's similarity relation.

## How to run

| Component | Version |
|---|---|
| Verus | release `0.2026.10.04.426d8b0` (`verus-0.2026.10.04.426d8b0-x86-linux.zip`, sha256 `624018662868563a7bec0dd07be5e4dd0c3d61124b4b55105765884bf2d4d1a0`) |
| Z3 | `4.16.0` (`z3-4.16.0-x64-glibc-2.39.zip`, sha256 `7288c49a5bd6dbafd7b0b0d1f65956b91672da24b08f09242919af159be3418e`) |
| Rust | `1.98.1-x86_64-unknown-linux-gnu` with components `rustc-dev` and `llvm-tools` |
| vstd | `0.0.0-2026-10-04-0306`, pinned in `Cargo.lock` |
| Platform | Linux x86-64 |

The quickest route is the `Dockerfile`, which installs exactly these versions:

```sh
docker build -t junco .
docker run --rm junco                    # verify every configuration
docker run --rm junco cargo verus verify --locked -p history-analysis \
    --no-default-features --features runtime,std --test reviewer
```

Without Docker:

```sh
rustup toolchain install 1.98.1-x86_64-unknown-linux-gnu --profile minimal \
    --component rustc-dev --component llvm-tools --component rustfmt

# Download Verus and Z3, check their sha256, and verify every configuration.
scripts/verify-all.sh --download ~/junco-tools

# Or use an installed toolchain.
VERUS_DIST=/path/to/verus-x86-linux VERUS_Z3_PATH=/path/to/z3 scripts/verify-all.sh

# Print the commands without running them; pass arguments to Verus.
scripts/verify-all.sh --list
scripts/verify-all.sh -- --num-threads 8

# Tests, and the trusted-base inventory.
cargo test --locked --workspace --features junco-policy/test-util
scripts/trust-scan.sh > TRUST.md
```

Verus's memory use grows with the thread count; keep it near the number of cores when memory is
limited (with 16 threads on a 7 GB machine the verifier was killed with `SIGKILL`).

Expected results (each run also verifies the package's verified dependencies; the `--test` rows
count the client theorems only):

| Configuration (`cargo verus verify --locked ...`) | Verified, errors |
|---|---|
| `-p history-syntax --no-default-features` | 81, 0 |
| `-p history-syntax --features serde,std` | 81, 0 |
| `-p junco-core --no-default-features` | 266, 0 |
| `-p junco-core --features runtime,std,serde` | 354, 0 |
| `-p history-store --no-default-features --features runtime` | 365, 0 |
| `-p history-store --features runtime,std` | 365, 0 |
| `-p history-semantics --no-default-features --features runtime` | 1609, 0 |
| `-p history-semantics --features runtime,std,cache` | 1614, 0 |
| `-p history-semantics --features runtime,std,cache --test public_specs` | 19, 0 |
| `-p history-semantics --features runtime,std,cache --test reviewer` | 10, 0 |
| `-p history-analysis --no-default-features --features runtime` | 665, 0 |
| `-p history-analysis --no-default-features --features runtime,std` | 665, 0 |
| `-p history-analysis --no-default-features --features runtime,std --test reviewer` | 19, 0 |
