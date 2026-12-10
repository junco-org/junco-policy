# junco-policy

Access control like RBAC and ABAC, as used in Cedar and Rego, judges a request on its own. For an
agent that is not enough: whether an action is safe depends on the actions before it. An agent may
edit shared state only if no other agent is still working on it, and may send an email only if
nothing in it came from a document an attacker could have written.

Junco checks each proposed action against the committed history with temporal policies written in
the `.junco` language. The policy core is verified in [Verus](https://github.com/verus-lang/verus).

## Installation

The crates need Rust `1.98.1`, the toolchain the pinned Verus release is built against:

```sh
rustup toolchain install 1.98.1-x86_64-unknown-linux-gnu --profile minimal \
    --component rustc-dev --component llvm-tools --component rustfmt
export RUSTUP_TOOLCHAIN=1.98.1-x86_64-unknown-linux-gnu
```

The package is not on crates.io. Depend on it through git:

```toml
[dependencies]
junco-policy = { git = "https://github.com/junco-org/junco-policy" }
history-store = { git = "https://github.com/junco-org/junco-policy" }
history-semantics = { git = "https://github.com/junco-org/junco-policy" }
```

To build and test a checkout:

```sh
cargo build --locked --workspace
cargo test --locked --workspace --features junco-policy/test-util
```

The `Dockerfile` installs the same toolchain together with Verus and Z3 (Linux x86-64):

```sh
docker build -t junco .
docker run --rm junco                    # verify every configuration
docker run --rm junco cargo test --locked --workspace --features junco-policy/test-util
```

## Usage

A policy is a list of `forbid` and `require` rules over a record type. A rule has a head that
matches the proposed event and binds variables, and a tail: a regular expression over the
committed history, oldest event first. A `forbid` rule denies when the history is in the tail's
language; a `require` rule denies when it is not. `let` names a tail and lists the variables it
takes.

[`policies/lock.junco`](policies/lock.junco) implements ownership locks over
`LockEvent { principal, action, resource }`:

```text
// Ownership locks over LockEvent { principal, action, resource }.
// Each tail: a foreign setter on r that no later lock operation on r supersedes.
// `principal == p || principal != p` holds exactly when the event names a principal.

let owned_by_other(p, r) =
    any, [resource == r && action == edit && principal != p],
        !(any, [resource == r && (principal == p || principal != p)
                && (action == edit || action == release || action == remove)], any)

let stale_view(p, r) =
    any, [resource == r && action == edit && principal != p],
        !(any, [resource == r && (principal == p || principal != p)
                && ((action == edit || action == remove) || (action == read && principal == p))], any)

let read_by_other(p, r) =
    any, [resource == r && action == read && principal != p],
        !(any, [resource == r && (principal == p || principal != p)
                && (action == read || action == remove)], any)

// Owner rules first: the first violated rule supplies the diagnostic.
forbid (p, edit, r) => owned_by_other(p, r)
forbid (p, release, r) => owned_by_other(p, r)
forbid (p, remove, r) => owned_by_other(p, r)
forbid (p, edit, r) => stale_view(p, r)
forbid (p, remove, r) => stale_view(p, r)
forbid (p, edit, r) => read_by_other(p, r)
forbid (p, remove, r) => read_by_other(p, r)
```

`any` is every history, `[...]` one event that passes the test, `,` concatenation and `!`
complement. So `owned_by_other(p, r)` reads: somewhere in the history another principal edited
`r`, and no edit, release or remove of `r` came after it. `edit` takes ownership and `release`
gives it up. A principal's view of `r` goes stale when someone else edits it; its own `read`
refreshes the view. `remove` clears ownership, the reader claim and staleness.

`LockPolicy` compiles these seven rules once. `decide` does not append to the history: run the
operation on a grant, then record the event.

```rust
use std::sync::Arc;
use history_semantics::PolicyDecision;
use history_store::{History, Store};
use junco_policy::{Action, Junco, LockEvent, LockPolicy};

fn example() -> Result<(), Box<dyn std::error::Error>> {
    let store = Arc::new(Store::new(LockEvent::<String, String>::FIELDS)?);
    let mut history = History::new(store.clone())?;
    let policy = LockPolicy::new(store)?;
    let event = LockEvent {
        principal: "alice".to_owned(),
        action: Action::Edit,
        resource: "/srv/app.toml".to_owned(),
    }
    .into_record();
    if matches!(policy.decide(&history, &event)?, PolicyDecision::Grant) {
        history.push(event)?; // record only after the operation succeeds
    }
    Ok(())
}
```

For your own policies, derive `Junco` on a struct with one to eight named fields (and on fieldless
enums for its constants), parse the `.junco` text against it, and hand the rules to `RulePolicy`.
`JuncoParser` reports the first error as `line:column: message`.

```rust
let rules = JuncoParser::from_str::<LockEvent>(include_str!("policies/lock.junco"))?;
let policy = RulePolicy::new().rule(rules);
let denial = policy.decide(&history, &event); // None grants
```

The full grammar:

```text
policy := (let | rule)*
let    := "let" IDENT params? "=" regex
params := "(" IDENT ("," IDENT)* ")"
rule   := ("forbid" | "require") "(" hterm ("," hterm)* ")" "=>" regex
hterm  := "_" | IDENT | STRING | INT

regex  := inter ("||" inter)*        -- union
inter  := cat ("&&" cat)*            -- intersection
cat    := unary ("," unary)*         -- concatenation
unary  := "!" unary | post           -- complement
post   := prim "*"*                  -- Kleene star
prim   := "any" | "none" | "nil" | "[" test "]" | IDENT args? | "(" regex ")"
args   := "(" term ("," term)* ")"

test   := tand ("||" tand)*
tand   := tnot ("&&" tnot)*
tnot   := "!" tnot | tprim
tprim  := "true" | "false" | IDENT ("==" | "!=" | ">" | "<" | ">=" | "<=") term | "(" test ")"
term   := IDENT | STRING | INT
```

A definition's body may name only its parameters. Each parameter takes the field it is first
compared with and keeps it, and a call substitutes its arguments for the parameters. The
[`policies`](policies) directory also has a coding-agent policy (`coding.junco`) and two
information-flow policies (`flow.junco`, `flow_any.junco`). `integration/agentgateway` runs these
policies as an [agentgateway](https://agentgateway.dev) `mcpGuardrails` processor; build it with
`--features agentgateway`.

## Benchmarks

Junco checks a trace of 2<sup>16</sup> events in 10 ms.

![Fig. 7. Left: Junco ownership-policy decision latency by action and outcome for histories of 2^4–2^16 events. Right: latency of only denied decisions over the same history lengths for Junco, Dogwood, and VeriMon.](docs/junco-latency.png)

The left plot is the decision latency of the `lock.junco` policy above, by action and outcome, as
the committed trace grows from 2<sup>4</sup> to 2<sup>16</sup> events. The right plot shows only
denied decisions on a cold history. There Junco is 11× to 1100× faster than
[Dogwood](https://github.com/dogwood-policy/dogwood) and VeriMon, both run from their open-source
releases: 11× over Dogwood at 2<sup>10</sup> events and 1100× over VeriMon at 2<sup>13</sup>.

Policies are written by people, and a weak policy weakens everything it guards. The static
analyzer (`history_analysis::PolicyAnalyzer`) checks two properties, both as inclusions between
policies:

- an update from $P$ to $P'$ does not lower security, $P' \subseteq P$: the new policy allows
  no trace the old one denied;
- the policy accepts none of a set of counter-examples, $\{c_1, \ldots, c_n\} \cap P = \emptyset$.

On the 100 RegExLib inclusion problems of Stanford, Veanes and Bjørner (PLDI 2021), by per-case
median, all 100 finish within 46 ms. Inclusion fails in 90 of them and the analyzer returns a
counter-example in at most 45.5 ms; the 10 where inclusion holds finish in at most 6.79 ms.

To reproduce:

```sh
cargo bench --manifest-path fuzz/Cargo.toml --bench lock    # Fig. 7 left: lock_scaling, lock_cold
cargo bench --manifest-path fuzz/Cargo.toml --bench other   # Fig. 7 right, Junco and Dogwood: deny_cold
cargo bench --bench smt                                     # RegExLib inclusion
```

VeriMon is not vendored here. [`fuzz/benches/dogwood`](fuzz/benches/dogwood/README.md) and
[`benches/smt`](benches/smt/README.md) describe the workloads and timing boundaries. The
prompt-injection harness [`benches/multiagentdojo`](benches/multiagentdojo/README.md) holds the
MultiAgentDojo runs and their results.

## Formal verification

The top-level theorem is stated over public items only, in
[`crates/history-semantics/tests/reviewer.rs`](crates/history-semantics/tests/reviewer.rs). For a
validator holding rules `before.rules` and committed history `before.history`,
`Validator::check(request)` grants only when no rule is violated, and a denial names the first
violated rule in source order:

```rust
pub open spec fn stmt_monitor_check<M>(
    before: ValidatorView, tx: Transaction, request: Request<M>, result: Result<Decision<M>, HistoryError>,
) -> bool {
    match result {
        Ok(Decision::Grant(grant)) => grant.event == request.event
            && forall|i: int| 0 <= i < before.rules.len()
                ==> !rule_violated(#[trigger] before.rules[i], request.event, before.history),
        Ok(Decision::Denied(denial)) => denial.event == request.event && exists|i: int|
            0 <= i < before.rules.len()
            && rule_violated(#[trigger] before.rules[i], request.event, before.history)
            && denial.mode == before.rules[i].mode
            && i == denial.index as int
            && forall|j: int| 0 <= j < i ==> !rule_violated(#[trigger] before.rules[j], request.event, before.history),
        Err(e) => resource_error(e) || (input_error(e) && encode_result(tx, request.event, Err(e))),
    }
}

pub proof fn theorem_monitor_check<M>(
    before: ValidatorView, after: ValidatorView, tx: Transaction, request: Request<M>,
    result: Result<Decision<M>, HistoryError>,
)
    requires check_frame(before, after, request, result), check_step(before, tx, request, result),
    ensures stmt_monitor_check(before, tx, request, result),
```

`check_frame` and `check_step` are the contract of `Validator::check`
([`spec/monitor.rs`](crates/history-semantics/src/spec/monitor.rs)), so the theorem holds of every
call. A grant appends the request, a denial or error leaves the history as it was, and the only
errors are resource failures or the encoder's exact input conflict.

`rule_violated` is defined in
[`crates/junco-core/src/spec/semantics.rs`](crates/junco-core/src/spec/semantics.rs). A rule is
violated when its head matches the candidate and its mode disagrees with whether the committed
history is in the pair language of head and tail. With `rule_evaluation_view`, `violated_by` and
`history_view` unfolded, the definition reads:

```rust
rule_violated(rule, candidate, history) ==
    head_matches(rule.head, candidate@) && match rule.mode {
        RuleMode::Forbid => lang(rule.tail, rule.head, candidate@, history.map_values(|e: Record| e@)),
        RuleMode::Require => !lang(rule.tail, rule.head, candidate@, history.map_values(|e: Record| e@)),
    }
```

The pair language is `head_matches` together with `lang`, down to single field comparisons:

```rust
/// Only mentioned fields constrain the candidate; even a variable requires a present value.
pub open spec fn head_matches(head: HeadView, candidate: RecordView) -> bool {
    forall|i: int| 0 <= i < head.len() ==> candidate.contains_key((#[trigger] head[i]).0)
        && head_pattern_matches(head[i].1, candidate[head[i].0])
}

pub open spec fn head_pattern_matches(pattern: PatternView, actual: ValueView) -> bool {
    match pattern {
        PatternView::Constant(expected) => actual == expected,
        PatternView::Variable(_) => true,
    }
}

/// Whole-word language semantics of a tail, in oldest-to-newest event order (`sec:rules`).
pub open spec fn lang(
    regex: RegexView, head: HeadView, candidate: RecordView, word: Seq<RecordView>,
) -> bool
    decreases regex,
{
    match regex {
        RegexView::Empty => false,
        RegexView::All => true,
        RegexView::Epsilon => word.len() == 0,
        RegexView::Test(test) => word.len() == 1 && test_sem(test, head, candidate, word[0]),
        RegexView::Union(children) => exists|i: int| 0 <= i < children.len()
            && lang(children[i], head, candidate, word),
        RegexView::Intersect(children) => forall|i: int| 0 <= i < children.len() ==>
            lang(children[i], head, candidate, word),
        RegexView::Not(child) => !lang(*child, head, candidate, word),
        RegexView::Concat(children) => exists|parts: Seq<Seq<RecordView>>|
            parts.len() == children.len() && word == parts.flatten()
            && forall|i: int| 0 <= i < children.len() ==> lang(children[i], head, candidate, parts[i]),
        RegexView::Star(child) => exists|parts: Seq<Seq<RecordView>>|
            word == parts.flatten()
            && forall|i: int| 0 <= i < parts.len() ==> lang(*child, head, candidate, parts[i]),
    }
}

/// Boolean combinations of field tests over one history record.
pub open spec fn test_sem(
    test: TestView, head: HeadView, candidate: RecordView, event: RecordView,
) -> bool
    decreases test,
{
    match test {
        TestView::True => true,
        TestView::False => false,
        TestView::Atom { comparison, pattern } => atom_sem(comparison, pattern, head, candidate, event),
        TestView::And(children) => forall|i: int| 0 <= i < children.len() ==>
            test_sem(children[i], head, candidate, event),
        TestView::Or(children) => exists|i: int| 0 <= i < children.len()
            && test_sem(children[i], head, candidate, event),
        TestView::Not(child) => !test_sem(*child, head, candidate, event),
    }
}

/// Missing fields satisfy neither equality nor inequality.
pub open spec fn atom_sem(
    comparison: Comparison, atom: AtomView, head: HeadView,
    candidate: RecordView, event: RecordView,
) -> bool {
    event.contains_key(atom.field) && comparison_sem(comparison, event[atom.field],
        resolve_pattern(atom.pattern, head, atom.field, candidate))
}

/// Variable substitution is field-local and never yields an absent value.
pub open spec fn resolve_pattern(
    pattern: PatternView, head: HeadView, f: FieldView, candidate: RecordView,
) -> Option<ValueView> {
    match pattern {
        PatternView::Constant(value) => Some(value),
        PatternView::Variable(name) => if head_pattern(head, f) == Some(PatternView::Variable(name))
            && candidate.contains_key(f) { Some(candidate[f]) } else { None },
    }
}

/// Integer order on record values; any other pair is unordered.
pub open spec fn value_gt(a: ValueView, b: ValueView) -> bool {
    a matches ValueView::Int(x) && b matches ValueView::Int(y) && x > y
}

/// An atom comparison against a resolved operand; an unresolved operand is false.
pub open spec fn comparison_sem(comparison: Comparison, actual: ValueView, expected: Option<ValueView>) -> bool {
    match expected {
        None => false,
        Some(value) => match comparison {
            Comparison::Eq => actual == value,
            Comparison::Neq => actual != value,
            Comparison::Gt => value_gt(actual, value),
        },
    }
}
```

`All` accepts every history, including the empty one, so it is not a one-event wildcard.
`Test(true)` accepts exactly one event and so rejects the empty history. The candidate supplies
the head's bindings and is not part of the history being checked.

Underneath, the compiled rule works on numeric events, and `CompiledRule::accepts_history`
ensures its answer equals the numeric pair language
[`pair_lang`](crates/junco-core/src/verify/history_specs.rs):
`∃θ. head_match(head, request, θ) ∧ numeric_lang(src_test_holds(θ), tail, history)`. The head
fixes θ uniquely (`lemma_head_match_unique_subst`), and `rule_evaluation_pair_lang` connects this
numeric language to the record semantics above.

The same file proves `theorem_trace_safe`: until the first eviction, every event a validator has
committed was permitted by every rule against the history before it. The analyzer's guarantees
are stated the same way in
[`crates/history-analysis/tests/reviewer.rs`](crates/history-analysis/tests/reviewer.rs), and
`theorem_analyzer_to_monitor` connects the two: if `at_least_as_strict(p, q)` holds, a monitor
for `q` permits every request a monitor for `p` grants.

To re-run the proofs with `verus` and `cargo-verus` on `PATH` and `VERUS_Z3_PATH` set:

```sh
scripts/verify-all.sh                      # all thirteen configurations; --list prints them
scripts/verify-all.sh --download ~/junco-tools   # fetch the pinned Verus and Z3 first
cargo verus verify --locked -p history-semantics --features runtime,std,cache --test reviewer
```

[`VERIFY.md`](VERIFY.md) lists the assumptions, the six interface files, the expected
verification counts and where each result of the paper is mechanized. [`TRUST.md`](TRUST.md) is
the generated inventory of the trusted base. The root `junco-policy` crate (the parser and the
policy facades) calls the verified engine but is not itself verified.

## Dependencies

| Component | Version |
|---|---|
| Rust | `1.98.1` (edition 2024) |
| Verus | `0.2026.10.04.426d8b0` |
| Z3 | `4.16.0` |
| vstd | `0.0.0-2026-10-04-0306` |

The workspace crates, in dependency order:

| Crate | Role | External dependencies |
|---|---|---|
| `history-syntax` | records, values and the rule AST | `vstd`, `serde` (feature `serde`) |
| `junco-core` | shared IR, encoding, errors and the specification | `vstd`, `thiserror`, `smallvec`, `serde` (feature `serde`) |
| `history-store` | histories, interning, graph storage | `vstd`, `smallvec`, `parking_lot`, `lru`, `spin`, `verus-bumpalo`, `hashconsius` |
| `history-semantics` | compilation, evaluation, `Validator` | `vstd`, `thiserror`, `smallvec` |
| `history-analysis` | static analysis: `PolicyAnalyzer` | `vstd`, `smallvec` |
| `junco-derive` | `#[derive(Junco)]` | `proc-macro2`, `quote`, `syn` |
| `junco-policy` | `.junco` parser and policy facades | `chumsky` |

`verus-bumpalo` and `hashconsius` are verified crates pinned by git revision:
[bumpus](https://github.com/elefthei/bumpus) at `888a6983370524cf1686d82e5814dd17a2dd14e5` and
[hashconsius](https://github.com/elefthei/hashconsius) at
`d7c17483a46b42a9e179cbfa0fdae9b7e8043dbf`. `smallvec` is pinned to `=1.16.2`; the trusted
`std` and `smallvec` specifications are not proved, and `scripts/spec-check.sh` tests each
against the real implementation.

The `agentgateway` feature adds `tonic`, `tonic-prost`, `prost`, `prost-types`, `axum`, `tokio`,
`tokio-stream`, `serde_json`, `sqlparser` and `regex`, plus `tonic-prost-build` and `protox` at
build time. Benchmarks use `criterion`, `resharp`, `regex-syntax`, `rig-core` and `rig-reqwest`.
The AgentDojo harness needs Python with `agentdojo==0.1.34`; MultiAgentDojo uses its fork's
interpreter.
