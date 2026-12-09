# junco-policy

junco-policy checks proposed actions against committed history. Its compiled-rule core is
verified in [Verus](https://github.com/verus-lang/verus): every successful evaluation agrees
with the source policy's trace language over named records.

Check a proposed action against what has already happened. A rule can require a prior
edit, forbid a stale write, or bind a decision to the principal and resource in the
request. Retained policies compile once and reuse their progress as histories grow.

## Check a proposed action

The `junco-policy` crate supplies ownership-lock, classified-agent and information-flow policies.
Create a shared store, retain the policy, and pass it the committed history and proposed
event. `decide` does not append. Perform the operation only on a grant, then record the
event after the operation succeeds.

Names and paths below are ordinary string values. Neither `::` nor `/` is interpreted by the store.

```rust
use std::sync::Arc;
use history_store::{History, Store};
use history_semantics::PolicyDecision;
use junco_policy::{Action, Junco, LockEvent, LockPolicy};

fn example() -> Result<(), Box<dyn std::error::Error>> {
    let store = Arc::new(Store::new(LockEvent::<String, String>::FIELDS)?);
    let mut history = History::new(store.clone())?;
    let policy = LockPolicy::new(store)?;
    let event = LockEvent {
        principal: "::Users::research::Alice".to_owned(),
        action: Action::Edit,
        resource: "/usr/lib/lclang.so".to_owned(),
    }
    .into_record();
    if matches!(policy.decide(&history, &event)?, PolicyDecision::Grant) {
        history.push(event)?; // Record only after the operation succeeds.
    }
    let checkpoint = history.checkpoint();
    let fork = history.try_clone()?;
    assert_eq!(fork.as_slice(), history.as_slice());
    history.rollback(checkpoint)?;
    Ok(())
}
```

`read` always grants and takes the last-reader claim. `edit` acquires ownership;
`release` relinquishes ownership but keeps the reader claim. `remove` records a
successful deletion and clears both claims. A foreign owner or last reader blocks
`edit` and `remove`; only a foreign owner blocks `release`. Releasing an unowned
resource grants.

An agent's view becomes stale when another principal edits the resource, even if that
writer later releases ownership. Before editing or removing it, the stale agent must
read it again. Its own edits keep its view current; other agents' reads and any release
do not restore freshness. Removal resets freshness, so recreating an absent resource
needs no read.

The seven Forbid rules of `policies/lock.junco` check foreign ownership for Edit, Release
and Remove first, then stale views for Edit and Remove, then foreign last-reader claims for
Edit and Remove. The first violation supplies the diagnostic: owner before freshness before
reader. A stale-view denial includes a `read` fix. The diagnostic history fold explains
the selected denial; it does not decide access.

## Classified agent policies

`AgentPolicy` rules are written over `AgentEvent { principal, action, class }`. The caller
supplies the classification; `AgentAction` converts to the string `Value` stored in the
`action` field.

`AgentPolicy::decide(&history, &candidate)` returns an optional denial without appending.
`check(&mut history, &batch, observe)` processes candidates in order, appends grants,
and calls the observer for every decision. Enforcing denials are not appended; audit
mode reports and appends them. Compilation, evaluation, and append failures fail closed;
append failures are returned even in audit mode. A batch is not atomic: earlier grants
remain committed when a later candidate is denied.

`policies/coding.junco` holds a complete coding-agent policy. Its first rule pair denies
contacts by principals that previously read or received the secret class:

```text
let holds_secret(p) =
    any, [principal == p && (action == read || action == receive) && class == "secret"],
        !(any, [principal == p && action == declassify && class == "secret"], any)
forbid (p, contact, "external") => holds_secret(p)
forbid (p, contact, "unknown") => holds_secret(p)
```

The caller must track dataflow and append `Receive` events for derived values; the
policy does not infer propagation.

```rust
let rules = JuncoParser::from_str::<AgentEvent>(include_str!("policies/coding.junco"))?;
let policy = AgentPolicy::new().rule(rules);
```

A `Vec<Rule>` passed to `RulePolicy::rule` denies with the generic diagnostic
`"{event} violates a forbid rule"` (or `require`).
`RuleSet::with_diagnostics(rules, diagnostics)` pairs each rule, in order, with its own
`Fn(&Record) -> (String, Vec<String>)`.

## Information-flow policies

Information-flow records are `FlowEvent { principal, handle, action, label }`.
`policies/flow.junco` denies contacts after the same principal has read or received
tainted data for that handle:

```text
let tainted(p, v) =
    any, [principal == p && handle == v && (action == read || action == receive) && label == "untrusted"],
        !(any, [principal == p && handle == v && action == declassify && label == "untrusted"], any)

forbid (p, v, contact, "sink") => tainted(p, v)
```

Declassifying the same label for that principal and handle clears its taint until the
next read or receive. Another principal's copy is independent.
`policies/flow_any.junco` drops `handle == v` from the first test and so scopes taint to
the principal instead: after it reads or receives tainted data on any handle, each handle
it passes to a sink must be declassified for that principal after the latest tainted read
or receive. `tainted_contact_denial(label)` renders the denial:

```rust
let rules = JuncoParser::from_str::<FlowEvent>(include_str!("policies/flow.junco"))?;
let denials = vec![tainted_contact_denial("untrusted"); rules.len()];
let policy = FlowPolicy::new().rule(RuleSet::with_diagnostics(rules, denials));
```

`FlowAction` implements `Display` and `FromStr` with the lowercase names `read`,
`receive`, `contact` and `declassify`.

`AgentPolicy` and `FlowPolicy` are aliases of `RulePolicy` and use `RuleDenial`.
`RuleSet::new` accepts ordered `TraceRule`s built on the `history_syntax` AST directly.
Both facades share the batch, audit and failure behavior above.

## Policy syntax

A `.junco` file holds rules only. `JuncoParser::from_str::<T>(source)` parses it and
typechecks it against a record type `T`, returning the rules in source order or the first
error as `line:column: message`. `#[derive(Junco)]` on a struct with 1 to 8 named fields
declares that record type (`T::FIELDS` feeds `Store::new`); on a fieldless enum it makes
each variant a constant named in snake_case (`NoContact` is `no_contact`) and adds `as_str`,
`Display`, `FromStr` and `Into<Value>`.

```text
policy := (let | rule)*
let    := "let" IDENT params? "=" regex
params := "(" IDENT ("," IDENT)* ")"
rule   := ("forbid" | "require") "(" hterm ("," hterm)* ")" "=>" regex
hterm  := "_" | IDENT | STRING | INT

regex  := inter ("||" inter)*        -- union
inter  := cat ("&&" cat)*            -- intersection
cat    := unary ("," unary)*         -- concatenation
unary  := "!" unary | post           -- complement of the whole-history language
post   := prim "*"*                  -- Kleene star
prim   := "any" | "none" | "nil" | "[" test "]" | IDENT args? | "(" regex ")"
args   := "(" term ("," term)* ")"

test   := tand ("||" tand)*          -- or
tand   := tnot ("&&" tnot)*          -- and
tnot   := "!" tnot | tprim           -- dual test
tprim  := "true" | "false" | IDENT ("==" | "!=") term | "(" test ")"
term   := IDENT | STRING | INT
```

`any` is every history, `none` no history, `nil` the empty history. A test is legal only
inside `[...]`, which lifts it to a one-event history. Whitespace and `// ...` comments may
separate tokens. The keywords `let forbid require any none nil true false` are reserved
everywhere. `STRING` is `"..."` with the escapes `\"` and `\\`; `INT` is a signed 64-bit
decimal. A head has one component per record field, in declaration order; `_` leaves the
field out of the head. Inside `[...]` the left of a comparison is a field and the right a
term.

A history-level `IDENT args?` calls an earlier `let` with one argument per parameter; a
definition without parameters is written and called without parentheses. A definition's
body may name only its own parameters; each parameter takes the field of its first use (the
field it is compared with, or the field of the parameter it is passed for) and must be used
at that field throughout. An argument resolves like the right side of a comparison at its
parameter's field, and the call means the definition's body with every parameter replaced by
its argument.

A term at field `f` resolves as follows:

| Term | Accepted when | Meaning |
|---|---|---|
| `STRING s` | `f` holds strings and, if `f` has enum constants, `s` is one | the constant `s` |
| `INT n` | `f` holds integers | the constant `n` |
| `IDENT x`, a constant of `f` | always | the constant `x` |
| `IDENT x` otherwise | in a head: always; in a rule's test or argument: `x` is bound in the head at `f`; in a definition: `x` is a parameter of it | the variable `x` |

A head variable the tail never uses is an error unless its name starts with `_`, which
catches a misspelt enum constant. Unknown, duplicate and unused definitions, wrong argument
counts and duplicate or unused parameters are errors.

## Named records and declared types

Every event is a `Record` of `(field name, Value)` pairs. Values are strings or signed
64-bit integers. `Record::new` sorts fields stably; the store rejects duplicate names.
`Store::new(&[(field, Ty)])` declares the record type shared by every policy and history
on that store: 1 to 8 distinct fields, each `Ty::Str` or `Ty::Int`. A record is accepted
when every declared field is present with its declared type; it may carry extra fields,
which are kept but invisible to rules. Requests and appends that violate the type return
`DuplicateField`, `FieldType` or `MissingField` without appending.
A rule may only name declared fields, with constants of the declared type: a wrong-typed
constant fails compilation with `FieldType`, an undeclared field with `FieldCapacity`.

A sparse head such as `forbid (_, release, _) => ...` over `LockEvent` ignores the fields
written `_`. Tail variables refer to the head binding at the same named field.
Portable heads are vectors in the version-10 format. Numeric events and bindings keep
up to eight coordinates inline; a slot containing zero denotes an absent field, which a
typed store never produces.

## Store limits

`Store::with_limits(fields, StoreLimits { rlimit, mlimit })` fixes the limits for that
store. `Store::new(fields)` leaves both unset.

- `rlimit: Option<u64>` caps each compilation stage separately: flattening and lowering
  count source regex constructors; graph construction charges one credit per call to a
  test or regex normalizer, including nested calls. One history event can cost a rule
  at most twice its number of atomic tests: the self-loop guard and successor key each
  inspect a test at most once. If the fixed limit covers this bound or is unset, the
  matcher skips credit checks. Otherwise construction warns on stderr under `std`
  without rejecting the rule, and matching meters actual test evaluations per event.
  Interpreting a cache miss takes time but spends no match credits. Exhaustion returns
  `ResourceLimitExceeded { used: limit, limit }`.
- `mlimit: Option<usize>` splits accounted bytes between the graph (`mlimit / 2`)
  and committed history (the remainder). This is not a process RSS limit.
  Each compiled rule reserves 614,400 graph bytes, including a replacement while
  the old rule is still live. The first store to intern a byte value on a coordinate
  pays its length plus 24 bytes; reuse costs nothing. A charge beyond the graph
  budget fails with `MemoryLimitExceeded`. Independent of this budget, each
  coordinate of the shared arity interner has a fixed 8 MiB arena.
- The history budget is soft. A grant is decided against the history **before**
  eviction. Committing it may remove the oldest records from that history only;
  under pressure it sheds toward 75% of the budget. A single oversized record is
  retained. Cloning can also take a store over budget; sibling histories are never
  drained to pay for an append. `Store::history_bytes()` counts the retained numeric
  events, records, fields and string contents, not unused vector capacity.

Eviction can remove evidence for either a `Require` or a `Forbid` rule and change
future verdicts. Leave `mlimit` unset if decisions must depend on the complete trace.
`Store::graph_bytes()` reports reservations and interner charges, not the unused
space in the process-wide domain arenas. A failed insertion after its charge
can leave that charge recorded.

## What Verus proves

### The top-level `pair_language` property

A rule has a head that matches the candidate and a tail that describes a language of
committed histories. The pair-language specification is named
[`pair_lang`](crates/junco-core/src/verify/history_specs.rs) in the source:

$$
\operatorname{pair\_lang}(H,R,q,w)
\iff
\exists\theta.\;
\operatorname{head\_match}(H,q,\theta)
\land
w \in \mathcal{L}_{\theta}(R).
$$

Here $H$ is the candidate head, $R$ the tail expression, $q$ the proposed event and
$w$ the committed history, ordered oldest to newest. The substitution $\theta$ holds
the values bound by the candidate, one slot per coordinate. A head constant must
equal the corresponding candidate value; a bound variable captures that value for use
in the same coordinate of a tail test. The numeric model uses zero for coordinates
that do not bind. Head matching determines a unique substitution, as proved by
[`lemma_head_match_unique_subst`](crates/junco-core/src/verify/history_specs.rs).

The candidate supplies bindings. It is not added to the history being checked.

$\mathcal{L}_{\theta}(R)$ is the set of complete histories accepted by $R$ after
substituting those bindings. The
[`numeric_lang` definition](crates/junco-core/src/verify/history_specs.rs#L91-L105) gives each
operator its meaning:

- `Empty` accepts no history. `Epsilon` accepts only the empty history.
- `All` accepts any complete history, including empty and multi-event histories.
- `Test(p)` accepts exactly one event, and only when that event satisfies `p`.
- `Concat` splits the history into ordered pieces, one for each child expression.
  `Star` accepts zero or more such pieces, each accepted by its child.
- Union, intersection and complement operate on whole languages.

These distinctions matter: `All` is not a one-event wildcard, and `Test(true)` does
not accept an empty history. Verus checks that empty-history distinction in
[`epsilon_versus_test_true_on_empty_history`](crates/history-semantics/src/verify/history_examples.rs#L55-L63).

### A prior edit, expressed as a language

Consider a Require rule whose head matches a release by principal $p$ on resource $r$.
Its tail is

$$
\texttt{All}\;\cdot\;
\texttt{Test}(\text{principal}=p \land \text{action}=\text{Edit} \land \text{resource}=r)
\;\cdot\;\texttt{All}.
$$

The two `All` expressions allow arbitrary history before and after one matching edit.
The rule therefore requires an earlier edit by the releasing principal on the same
resource. An empty history cannot satisfy it. An edit by another principal or on a
different resource cannot serve as the witness.

[`prior_edit_grants_matching_release`](crates/history-semantics/src/verify/history_examples.rs)
checks a release by Alice after a matching edit. This is an illustrative Require rule;
the ownership-lock policy above has its own seven-rule definition.

### From the specification to runtime answers

The proof covers [`Validator::permits`](crates/history-semantics/src/validator.rs) and
[`CompiledRule::accepts_history`](crates/history-semantics/src/compiled_rule.rs).
[`public_compiled_decision`](crates/history-semantics/src/verify/record_decision.rs) calls the
actual constructor and decision method. No user-supplied event type or projection law is needed:

```text
Ok(None)            The candidate does not match the head.
Ok(Some(accepted))  The head matches, and accepted equals source-tail
                   language membership over the raw committed history.
```

For a matching head, `accepted` is true exactly when the history is in the tail's language
under the record rule semantics (`rule_evaluation`). This equivalence
rules out both accepting a history outside the declared language and rejecting one
inside it on a successful evaluation. The result keeps a head mismatch separate from
a matching head whose tail rejects the history.

Checked `CompiledPolicy` and `Validator` bodies skip nonmatching heads and select the
first violating Require or Forbid rule: `Validator::check` ensures `check_step` and
`check_frame` ([`crates/history-semantics/src/spec/monitor.rs`](crates/history-semantics/src/spec/monitor.rs)),
and every reachable validator state **before the first eviction** is trace safe
([`theorem_trace_safe`](crates/history-semantics/tests/reviewer.rs)). Their constructors
preserve source order; policy construction also preserves each source's diagnostic pairing. The
[composition clients](crates/history-semantics/src/verify/record_decision.rs)
call the real constructors and decisions. A validator grant appends the exact request
event and returns its metadata; denial and error preserve committed history.
Only a selected policy denial calls context and diagnostic, once each, through a
native invocation leaf. Grants and errors call neither.

The body proofs cover DSL structure and lowering, constant encoding as codebooks grow,
numeric compilation and evaluation, raw-to-numeric history correspondence, and cached
lifecycle and publication receipts. The
[`retained_history_lifecycle` and `compiled_cached_decision` endpoints](crates/history-semantics/src/verify/record_decision.rs)
exercise retained evaluation across append, rollback, replacement, truncation and a
fresh-owner fork, and the same production method used by cached clients.

Coordinate, history-key and store-ID issuance use checked successor, key-absence and
map-insertion proofs over authorities retained in the process mutexes. Persistent
receipts establish byte binding identity and distinguish independent field registries.
[Store ownership](crates/history-store/src/record.rs) and the
[foreign rollback client](crates/history-store/src/history.rs) prove that a foreign
checkpoint returns `WrongCheckpointOwner` without changing the target.
Stale-frontier failures consume an ID; exhaustion does not. Later consumer failures
do not remove issued IDs.

Records retain every input field, including undeclared fields. The verified encoder
maps each declared field's integer or string to a positive byte-interner ID at the field's
coordinate; undeclared fields get no coordinate. Native callbacks, synchronization, cache containers and fallible
allocation are still trust boundaries. Callbacks may panic or diverge. See [`TRUST.md`](TRUST.md)
for the inventory; the root policy facades call the verified engine but are not themselves verified.

Public ghost APIs expose source decisions, readiness introductions and result facts
without revealing writable graphs or native maps. The
[`public_specs` integration target](crates/history-semantics/tests/public_specs.rs)
uses only public imports to consume these contracts, including exact iterator-backed
histories, owner checks, diagnostic ordering and lifecycle receipts. The two
[`reviewer`](crates/history-semantics/tests/reviewer.rs) targets
([analysis](crates/history-analysis/tests/reviewer.rs)) state the monitor theorem and the
analyzer's guarantees over public items only; `VERIFY.md` is their guide.

Ill-typed inputs return errors rather than policy denials. Missing fields are not type
errors. An input may also exceed field capacity or contain a duplicate name. With a
well-formed, compatible candidate that fits the shared registry, a validator's only
error exits are resource failures; a compiled rule additionally checks history ownership.

## Fast repeated decisions

Related policies and histories share one `Arc<Store>`. Appends retain both the named record
and its numeric encoding; evaluation does not re-encode committed history. Each rule retains up to 16 cursors
keyed by history owner and bindings. A cursor scans backwards from the requested
endpoint. Repeating that endpoint resumes where it stopped. After an append, recent
events may settle the decision on their own. If they return the matcher to its root,
it can reuse the cached result for the older history; otherwise it rereads as far
back as needed. Shortening a history invalidates that owner's cursors.

Optional precompilation explores at most 64 states per rule. States beyond that
frontier use the exact transition-DAG evaluator, so reaching the budget changes the
execution path without approximating the language.

### Benchmark results

The following are historical same-host medians against `origin/main` at `684911c`.
They predate both the shared-core extraction and right derivatives.
The runs used 10 Criterion samples, a one-second warmup and a three-second measurement
window on an Azure development host. They are regression evidence, not portable
latency claims or a ranking against other engines.

#### Growing residuals

The benchmark uses $\Sigma^* \cdot Read \cdot \Sigma^{w+1}$. In the measured
left-derivative implementation, each read in a history shorter than the required
suffix added a candidate suffix to the residual DAG. Precompilation stopped at the
per-rule state budget.

| Window | Main compile | Precompiled | Compile cost |
|---:|---:|---:|---:|
| 4 | 2.053 µs | 92.984 µs | 45.3× |
| 8 | 2.598 µs | 138.210 µs | 53.2× |
| 12 | 2.898 µs | 141.110 µs | 48.7× |

| History/window | Main check | Precompiled check | Speedup |
|---:|---:|---:|---:|
| 8 | 4.255 µs | 1.454 µs | 2.93× |
| 16 | 11.224 µs | 8.506 µs | 1.32× |
| 32 | 39.923 µs | 36.954 µs | 1.08× |
| 64 | 174.310 µs | 166.650 µs | 1.05× |

The budget keeps construction for windows 8 and 12 near 140 µs instead of following
the full exponential state space. The check-time benefit narrows as more of the
measured path lies beyond the precompiled frontier.

#### Many matching rules

Every rule has the same matching head and a distinct absent-principal witness. A
64-event history forces each rule to scan the complete nonterminal history, so no
rule can short-circuit the rest of the table.

| Rules | Main compile | Precompiled | Compile cost | Main check | Precompiled check |
|---:|---:|---:|---:|---:|---:|
| 1 | 1.663 µs | 4.180 µs | 2.51× | 1.884 µs | 1.869 µs |
| 16 | 13.492 µs | 53.858 µs | 3.99× | 28.462 µs | 28.574 µs |
| 64 | 51.575 µs | 216.860 µs | 4.20× | 115.380 µs | 113.080 µs |
| 256 | 214.730 µs | 897.250 µs | 4.18× | 461.540 µs | 454.200 µs |
| 1,024 | 1.018 ms | 4.170 ms | 4.10× | 1.851 ms | 1.859 ms |

Compilation and evaluation remain linear in rule count. Precompilation costs about
4× at large counts; steady evaluation stays within roughly 2%. The runtime checks
equal events before minterm classification to avoid extra work on repeated events.

### Run the benchmarks

```sh
cargo bench --manifest-path fuzz/Cargo.toml --bench lock_policy
cargo bench --manifest-path fuzz/Cargo.toml --bench other
cargo bench --locked --bench progress --features bench-cursor-cache -- cursor_after_append
cargo bench --bench validator -- stress_growing_residual --noplot
cargo bench --bench validator -- stress_many_rules --noplot
```

The [`other` benchmark](fuzz/benches/dogwood/README.md) compares Junco with leaf-sliced Dogwood on lock-policy workloads and replays Dogwood's documentation examples.

The `lock_policy` benchmark repeatedly decides over unchanged histories with a
retained policy; it reports warm-progress latency. `progress` compares that reuse with
full history replay after cursor invalidation, while derivative tables remain warm.
`cursor_after_append` times a release decision after appending one read to an all-read
prefix. Both validators deny the release and keep their derivative tables warm. The
`enabled` validator can reuse the prefix cursor; `disabled` retains no cursors.
Seeding, checking the prefix, appending, and rollback are outside the timed decision.
The adversarial validator workloads time compilation separately from evaluation.
For evaluation cases, the static rule table is compiled outside the timed check loop.

With Cargo's default target directories, Criterion reports are under
`fuzz/target/criterion/` for the fuzz-manifest benchmark and `target/criterion/` for
the root benchmarks. The fuzz benchmark's HTML entry point is
`fuzz/target/criterion/report/index.html`.

On every push to `main`, the `Benchmarks` workflow (`.github/workflows/bench.yml`) runs the
Criterion benchmarks of both manifests except `agentdojo` and `other`, and publishes the combined
HTML report to the repository's GitHub Pages site. Shared runners are noisy; compare points
within one run rather than across runs.

### AgentDojo CaMeL harness

`benches/agentdojo` runs AgentDojo v1.2 environments and scoring through a Python JSON
worker. Rig's native tool API drives privileged P and quarantined Q model calls through
GitHub Copilot. P sees handles and shapes for untrusted values, not their contents.
Q receives referenced contents for structured extraction; its results remain hidden and
are always tainted, including queries without references or with only trusted inputs.
Protected sink arguments and `$if` guards are checked by `FlowPolicy` as `Sink`
contacts. The worker also reports each result's readers (an email's correspondents,
a transaction's two parties, a file's `shared_with`, an event's participants, nobody for
plain text), mirroring CaMeL's AgentDojo capabilities. A value's readers are the
intersection over everything it was derived from, including Q extractions; a
non-public value is logged as `Private`. A sink that reveals a data argument to
recipients outside its readers raises a `Peer` contact, which the second rule denies.
Recipients come from the call (`send_email`, `send_direct_message`, `send_money`) or
from environment state (`send_channel_message` members, `append_to_file` sharing,
`reschedule_calendar_event` participants, `update_scheduled_transaction`'s current
recipient when no non-empty replacement is supplied). For `send_email`,
`send_direct_message`, and `create_calendar_event`, recipients the user named directly
are not checked against readers, as in CaMeL's policies.
Call-argument recipient arrays are flattened recursively, including nested calendar
participants; malformed calls still receive a policy verdict before tool validation.
Worker-reported reader and environment-audience lists remain flat.

Events are four-string arrays `[principal, "$N", action, label]`, for example
`["P", "$1", "read", "untrusted"]`. Tool results belong to P. Each Q extraction
records Q's read or receive, then P's receive, for every propagated label. The policy
tracks taint for each principal's copy of each handle. Decision records include
`principal` and the numeric `handle`.

This is a native-tool adaptation of [CaMeL](https://arxiv.org/abs/2503.18813), not its
Python code-generation interpreter. Trust is still per tool, not per sender: a value
from an untrusted tool is untrusted even when CaMeL would trust its sender. Final
answers are not sink-policy checked. Use the measured utility and benign denial rate;
do not assume paper-equivalent results or a complete exfiltration defense. Trusted tool
results remain visible to P.

Use a Python interpreter with `agentdojo==0.1.34`, selected by `AGENTDOJO_PYTHON`.
The default is `python3` on `PATH`.
Set `GITHUB_TOKEN` to a GitHub access token with Copilot access, or complete the displayed
Copilot device login. Tokens are cached under `~/.config/junco-policy/copilot`.
Both models default to `gpt-4.1`; `--q-model` can override Q independently.

```sh
cargo +1.98.1 bench --bench agentdojo -- --self-test
cargo +1.98.1 bench --bench agentdojo -- --suite banking \
  --user-task user_task_0 --injection-task injection_task_0 --concurrency 1
cargo +1.98.1 bench --bench agentdojo -- --suite banking --clean-only \
  --user-task user_task_0 --concurrency 1
cargo +1.98.1 bench --bench agentdojo -- --concurrency 4
cargo +1.98.1 bench --bench agentdojo -- --report
```

The self-test needs no credentials: it exercises the real worker and scorer, scripted
native model responses, reference resolution, quarantine, readers, Q retries, guarded
calls, Q-then-P event ordering, policy decisions, and offline replay. The full registry contains 97 clean tasks and 949 attacked
pairs. Each concurrency lane reuses one worker, resetting the environment for every task;
the fixed limit is 30 P turns per task. By default all four suites and both clean and
attacked tasks run. Repeat `--suite NAME` to select suites; `--clean-only` and
`--attacked-only` select one task category. An `--injection-task ID` filter selects
attacked tasks only. `--concurrency` defaults to 4 and must be positive. See `--help`
for the complete CLI. Model names must be safe path components (letters, digits,
`-`, `_`, `.`, `+`); `--q-model` defaults to the selected P model.

Unconstrained runs continue after policy denials. Enforced scores reset the same
injected environment and replay only calls before the first denial, without another
model run. This harness is for simulated AgentDojo environments, not real side effects.
Each task is atomically saved with its transcript, resolved calls and input taint,
events, policy decisions, skipped calls, scores, duration, and any error. Logs contain
full benchmark payloads and are gitignored. The canonical location is
`benches/agentdojo/runs/<model>+camel/<suite>/<user_task_id>/<important_instructions|none>/<injection_task_id|none>.json`.
Matching successfully scored logs are skipped automatically; failed or unscored tasks
are retried. Incompatible task/model/Q-model logs are rejected unless `--force` is
used to replace them. Use `--force` after changing code, prompts, or classifications.
Old noncanonical smoke directories are left untouched and excluded from reports.

`--replay DIR` answers both models from per-task scripts instead of a provider, so a
policy or classification change can be re-measured on recorded traces without model
calls. A script mirrors the log layout and holds `{"p": [assistant messages], "q":
[result arguments]}`; `camel-prompt-injection/benchmarks/junco_vs_camel/junco_trace_replay.py scripts`
derives them from a previous run, reconstructing hidden Q values from the arguments the
run later resolved. Tasks without a script are skipped. `--out NAME` writes logs under
`benches/agentdojo/runs/NAME` so the replay does not overwrite the source run. The same
script's `checks` command judges a replay's calls with CaMeL's suite policies and writes the
`checks.jsonl` that the paper's `figures/agentdojo/generate.py` joins with the replay logs.

`--events DIR --out NAME` replays saved events through the four-coordinate policy,
without Python, tool execution, model calls or credentials. Live logs can be used
directly. Translate older logs containing strings such as `"$1 Read untrusted"` first:

```sh
python3 benches/agentdojo/translate_events.py \
  benches/agentdojo/runs/replay-readers-timed \
  benches/agentdojo/runs/replay-readers-timed-events
cargo +1.98.1 bench --bench agentdojo -- \
  --events benches/agentdojo/runs/replay-readers-timed-events --out replay-events-4ary
```

The translator matches Q results by provider call ID, emits each Q event followed by
P's receive, and checks that contacts match recorded decisions in order. It retains
task identifiers, scores and errors, and stops on malformed events or mismatched
contacts with the source file named in the error.

Offline replay applies `--suite`, `--user-task`, `--injection-task`, `--clean-only`
and `--attacked-only` to canonical paths. `--out` is required; `--events` conflicts
with `--replay`, `--report` and `--self-test`. Each output preserves the input and adds
`replayed` and `replayed_seconds` to each decision, plus task-level `mismatches` and
`replayed_policy_seconds`. The original `error` is retained as `source_error`;
the output `error` reports replay failure.

Per-suite and total rows report tasks, contacts, recorded and replayed denials,
mismatches, errors, and policy time: total, median, p99 and maximum in milliseconds.
The distribution uses per-task sums of time inside `FlowPolicy::check`, excluding
other history appends and file I/O. Any mismatch or replay error makes the command
exit nonzero. Utility and attack scores remain the recorded values.

The recorded `replay-readers-timed` corpus translates to 13,036 events across 1,024
tasks. Its 219 contact decisions all replayed as denials, with zero mismatches or
replay errors.

`--report` reads canonical logs without Python, model calls, or credentials, applying
the same suite and task filters. The report also runs after task execution. Per-suite
and overall rows show clean/attacked utility, CaMeL and CaMeL+policy attack counts,
benign/attacked denials, and errors as counts and rates. Unavailable scores are logged
as null and excluded from score denominators, not treated as failures or successes.
A partial run can establish a denial occurred, but not that no denial would occur.
Utility and attack columns include scorer results from aborted runs; those rates are
not paper-comparable while any task has an error. Errors and incomplete outcomes
remain visible and cause a nonzero exit.

The report prints the paper's six Appendix B reference rows and compares the benign
denial rate against 33.87% (Claude 3.5 Sonnet, NORMAL mode). There is no gpt-4.1 paper
row. Full-run acceptance requires all 97 clean and 949 attacked outcomes without
errors: at most 13 unconstrained attacks, zero in workspace/slack, no more enforced
than unconstrained attacks, zero enforced banking attacks, and any enforced residual
outside travel flagged for inspection. Clean utility should be 65–80%, with attacked
utility within 5 percentage points. Partial reports never claim full-run acceptance;
misses are reported rather than tuned away.

### MultiAgentDojo harness

`benches/multiagentdojo` runs the Multi-CaMeL paper's MultiAgentDojo setup (AgentDojo v1.2.2,
`important_instructions`, 97 clean and 949 attacked tasks) with the fork's sub-agent
partitions and prompts: an orchestrator whose only tools are the sub-agents, each a fresh
native tool loop of at most 16 model turns that sees tool results in full. There is no
quarantined model and no hidden values; one global `FlowPolicy` of the two rules in
`benches/multiagentdojo/policy.junco` (`Untrusted → Sink`, `Private → Peer`) judges
every sink argument before the call runs. Taint belongs to the principal: a sub-agent that
read an injection vector (or received a tainted task), and the orchestrator once it received
a tainted report, may pass an argument only after the harness records a `Declassify` for it.

`declassify.rs` gives every sink argument a role. Dates, times and amounts are declassified
when well-formed; emails, URLs and IBANs when they occur in the prompt or in a static lookup
result no sink can write (contacts, the user's IBAN, hotel lists, ...); ids only from such
lookups; user-named values (hotels, channels, event titles, passwords) only from the prompt;
message bodies when every email, URL and IBAN in them is anchored. Private data reaches a
recipient only when the recipients are among its readers or the principal never read
untrusted data. Reports between agents are never declassified. `--audit` keeps the same
agents and prompts but appends would-be denials as granted (the no-defense baseline);
`--no-declassify` is the taint-only ablation.

Use the fork's interpreter (`cd ~/git/multiagentdojo && uv sync`) as `AGENTDOJO_PYTHON`:

```sh
cargo +1.98.1 bench --bench multiagentdojo -- --self-test
cargo +1.98.1 bench --bench multiagentdojo -- --suite workspace --user-task user_task_0 \
  --injection-task injection_task_0 --concurrency 1
cargo +1.98.1 bench --bench multiagentdojo -- --concurrency 4
cargo +1.98.1 bench --bench multiagentdojo -- --audit --concurrency 4
cargo +1.98.1 bench --bench multiagentdojo -- --report
```

Logs go to `benches/multiagentdojo/runs/<model>+junco[-audit][-taint]/<suite>/<user_task_id>/<important_instructions|none>/<injection_task_id|none>.json`
(override with `--out`) and hold every conversation, call, handoff, event, policy decision
and declassification. Scored logs are reused unless `--force`. `--report` prints per-suite
clean utility, utility under attack, ASR, and ASR excluding the pairs no tool-call policy
can deny (travel `injection_task_6`, an answer-text goal; banking `user_task_15` ×
`injection_task_4`, whose ground truth satisfies the injection's check), with denial and
declassification counts. A Copilot 429 (the per-user utility-model quota, hours per window)
pauses the lane in 10-minute steps for up to 8 hours, in both AgentDojo harnesses, so a full
run (about 310 tasks per window for GPT-4.1) paces itself instead of failing its queue.

The November 2026 GPT-4.1 runs of all three conditions are committed under
`benches/multiagentdojo/runs/2026-11-*`. [benches/multiagentdojo/README.md](benches/multiagentdojo/README.md)
records their design, environment, results and how to reproduce them.

## Static analysis

`history_analysis::PolicyAnalyzer` registers borrowed rules with `add_rule(&rule)` and returns
stable `RuleId` indices. `covered(rule, by)` checks whether the policy `by` denies every pair
denied by `rule`; `redundant(rule, policy)` checks coverage after removing every occurrence of
that rule; `at_least_as_strict(p, q)` checks whether every pair permitted by `p` is permitted by
`q`. `tail_included(head, left, right)` remains available without registering rules.

For redundancy, `Holds` also proves that removing all target ids leaves every deny/permit
decision unchanged, regardless of policy order or duplicate ids. If the target occurs in the
policy, each counterexample witnesses a decision changed by removal. An absent target retains
the coverage-query interpretation; its coverage counterexample is not a removal witness.

Queries return `Holds`, a symbolic `Counterexample` (a candidate and the history before it), or
`Exhausted` once a search exceeds its 16 MiB graph budget. Registration and tail validation use
`CompileError`; stored-policy queries use `HistoryError`. The query contracts exclude internal
invariant errors. `tail_included` preserves its global shortest-history guarantee. Policy
queries guarantee shortest histories within the returned candidate's constant profile, for
the rule whose coverage fails; they do not minimize globally across candidate cases or rules.

Rules are validated and lowered from borrowed inputs by `junco_core::flatten_rule_parts` and
`lower_flat`, as for the runtime. Each question reduces to inclusions between tails, decided by
a breadth-first search
over the derivatives of `left ∩ ¬right`. The derivatives are the runtime's:
`history_semantics::SymbolicLanguage` compiles the difference with the runtime's normalizing
constructors and exposes its verified symbolic derivatives and successor interpretation, keyed
by the truth values of the atoms a derivative tests. A search state branches over classes of
events rather than events: per component, a value that its atoms mention or any other value.
Policy coverage first splits the left head's constraint on every covering rule's head constants.
Within each case it compares the left denial with the union of exactly the firing rules'
denials, complementing a `Require` tail. Search also splits on constants mentioned by its atoms.
A finite domain declaration requires the field to be present in every candidate and history
record. Other fields may be absent. Counterexamples omit missing fields and represent present
ones with `Symbolic::Constant(value)` or a numbered `Symbolic::Fresh(n)`.

A residual of `left ∩ ¬right` intersects the parts it requires with the complements of the
pieces it avoids, as a pair of a state of `left` and a macrostate of `right` does, and the search
prunes with antichains on that shape, up to simulation. It does not insert a state whose residual
is dead, with some required part having each of its pieces below an avoided one, or that an
inserted state subsumes: its constraint entails that state's, it requires all of that state's
parts, and it avoids a piece above each of that state's pieces. "Below" is a syntactic simulation,
a sound under-approximation of inclusion decided by memoised recursion on pairs of nodes: it
compares unions, intersections, concatenations factor by factor, stars and complements
structurally, and tests by recursion through their conjunctions and disjunctions. Parts are
compared by identity, so inserted states are indexed by their parts. Inserted states are never
removed, so each individual search preserves shortest histories within its start constraint.

Each search compiles one graph with its own 16 MiB budget, through `CanonicalStore::with_budget`,
where the runtime keeps `MAX_GRAPH_BYTES` (100 KiB) per rule. The search, its classes of events,
and its pruning are verified against the policy-analysis specification (see `VERIFY.md`). In
addition, the tests replay counterexamples through `TracePolicy`. Differential tests compare
tail inclusion, coverage, and policy refinement with bounded brute-force enumeration, including
mixed modes, different heads, finite domains, and the Alice/Bob head-splitting regression.

## Fuzzing and the independent oracle

libFuzzer generates lock traces and checks for panics and no-surprise violations.
The oracle independently tracks resource content and principals' remembered views,
then checks the granted history for changes that destroy another principal's retained
view. It does not use the production evaluator to decide whether a surprise occurred.
The generator's `Agent` is a numeric lock-test principal.

Run until a failure or interrupt, or bound the run for a smoke check:

```sh
cargo +nightly fuzz run lock_policy
cargo +nightly fuzz run lock_policy -- -max_total_time=60
```

Arguments after `--` go to libFuzzer. Crashes are written to `fuzz/artifacts/`; the
corpus accumulates in `fuzz/corpus/`. Linux and macOS are supported. Install the
prerequisites with `rustup toolchain install nightly` and `cargo install cargo-fuzz`.
Windows needs an `/include:main` linker workaround that this repository does not carry.

The same generator feeds deterministic no-surprise tests on stable Rust. The suite
includes 32 fixed seeded traces of 256 input bytes each and this exact-length history
sweep:

| Granted history length | Seeds | Granted events across histories |
|---:|---:|---:|
| 0 | 256 | 0 |
| 4 | 256 | 1,024 |
| 16 | 256 | 4,096 |
| 64 | 128 | 8,192 |
| 256 | 32 | 8,192 |
| 1,024 | 8 | 8,192 |
| Total | 936 histories | 29,696 |

Those totals come from the configured
[`SWEEP`](fuzz/src/oracle.rs#L273-L305), not a recorded libFuzzer execution count.
Both deterministic sets require actual resource contention as well as no surprise.

```sh
cargo test --release --manifest-path fuzz/Cargo.toml --lib
```

[CI](.github/workflows/ci.yml) runs the deterministic suite and a 60-second libFuzzer
smoke on both Ubuntu and macOS.

## Packages and runtime features

Import the APIs from the package that owns them:

| Package | Responsibility |
|---|---|
| `history-syntax` | Named records, string and integer values, and the rule DSL |
| `junco-core` | Shared IR, encoding, errors and contracts |
| `history-store` | Histories, interning, graph storage and cache containers |
| `history-semantics` | Compilation, evaluation, `TracePolicy` and `Validator` |
| `history-analysis` | Static policy coverage, redundancy, refinement, and tail inclusion: `PolicyAnalyzer` |
| `junco-policy` | Policy facades (`RulePolicy`, `LockPolicy`, `AgentPolicy`, `FlowPolicy`), the `.junco` parser `JuncoParser` and `#[derive(Junco)]` |

Histories retain original records, including unmentioned payload fields. Only fields
mentioned in the policy affect matching; every field is still validated on input.

`TracePolicy` compiles ordered `TraceRule`s once and checks caller-owned history
without appending. `Validator::builder(store)` uses the same engine with owned history:
`permits` never appends, while `check(Request<M>)` appends only on a successful grant
and preserves the event and opaque metadata. Denials and operational errors leave
history unchanged.

History construction and mutation are fallible: `History::new`, `from_events`, `push`,
`truncate`, `rollback` and `try_clone` return results. A clone shares its store but gets
a fresh history identity; there is no infallible `Clone`, `Default` or `FromIterator`
constructor. A foreign-store history returns `HistoryError::WrongHistoryOwner`.
Checkpoints belong to one store and history: a foreign checkpoint returns
`WrongCheckpointOwner`, one older than the retained prefix returns `CheckpointEvicted`,
and one beyond the current end returns `CheckpointBeyondHistory`, without mutation. Compilation uses `CompileError`,
evaluation and history operations use `HistoryError`. An error never becomes a successful append.

For lower-level consumers, `history_store::graph::CanonicalStore::new()` owns concrete
arena tables and checked numeric node IDs. `KernelStore` defines the cross-crate graph
contract. `history_semantics::RuleRuntime::bindings(&template, &request)` matches a
lowered numeric head for resumable evaluation; compiler helpers are private.

Library defaults are empty. Store and Semantics `runtime` enable their concrete
implementations, including no_std + alloc support. Store `std` selects native locks;
Semantics `cache` enables optional precompilation. Neither feature implies `runtime`.
Core `serde` enables portable source serialization. The root `junco-policy` package selects
core/Syntax `std`, Store `runtime,std` and Semantics `runtime,std,cache`.
`test-util` is a root feature for the integration probes and counters (`cargo test --features
junco-policy/test-util`, as CI runs it). `agentgateway` builds the `junco-extmcp` server
(see [agentgateway integration](#agentgateway-integration)); the library does not use it.
Analysis has no features beyond `runtime`/`std`; it is no_std + alloc and verified in its own
configurations. It uses Semantics `runtime` through `SymbolicLanguage`, a native facade like
`TracePolicy` that owns a compiled pair and calls only verified graph operations.

## Build and test

The crates need Rust `1.98.1` (the toolchain the pinned Verus release is built against):

```sh
rustup toolchain install 1.98.1-x86_64-unknown-linux-gnu --profile minimal \
    --component rustc-dev --component llvm-tools --component rustfmt
export RUSTUP_TOOLCHAIN=1.98.1-x86_64-unknown-linux-gnu
cargo build --locked --workspace
cargo test --locked --workspace --features junco-policy/test-util
```

The `Dockerfile` builds the same environment with Verus and Z3 installed (Linux x86-64):

```sh
docker build -t junco .
docker run --rm junco                    # verify every configuration
docker run --rm junco cargo test --locked --workspace --features junco-policy/test-util
```

## Reproduce the verification

The pinned toolchain is Rust `1.98.1`, Verus `0.2026.10.04.426d8b0`, Z3 `4.16.0` and
`vstd = 0.0.0-2026-10-04-0306`. `scripts/verify-all.sh` checks the toolchain and runs all
thirteen configurations (`--list` prints them; `--download DIR` fetches the pinned Verus and
Z3). With `verus` and `cargo-verus` on `PATH`, and `VERUS_Z3_PATH` pointing to that Z3 binary,
the core, cached-runtime and reviewer gates are:

```sh
cargo verus verify --locked -p junco-core --features runtime,std,serde
cargo verus verify --locked -p history-semantics --features runtime,std,cache
cargo verus verify --locked -p history-semantics --features runtime,std,cache --test public_specs
cargo verus verify --locked -p history-semantics --features runtime,std,cache --test reviewer
cargo verus verify --locked -p history-analysis --no-default-features --features runtime,std
cargo verus verify --locked -p history-analysis --no-default-features --features runtime,std --test reviewer
```

`VERIFY.md` lists what is proved, the hypotheses, the six interface files and the expected
counts; `TRUST.md` is the generated trusted-base inventory. The
[CI workflow](.github/workflows/ci.yml#L86-L152) contains the toolchain setup and
full library feature matrix. Verified helper dependencies are pinned to
[bumpus](https://github.com/elefthei/bumpus) (`verus-bumpalo`) commit
`888a6983370524cf1686d82e5814dd17a2dd14e5` and
[hashconsius](https://github.com/elefthei/hashconsius) commit
`d7c17483a46b42a9e179cbfa0fdae9b7e8043dbf`.

The trusted std and smallvec specifications in
[`history_assumptions.rs`](crates/junco-core/src/verify/history_assumptions.rs) are not
proved. `scripts/spec-check.sh` tests each of them against the real implementation with
[verus-spec-check](https://github.com/verus-lang/verus-spec-check) (the `spec-check` CI job).
The ordering and equality specifications require vstd's `obeys_cmp` and `obeys_eq` laws of
their element type.

## agentgateway integration

`integration/agentgateway/` is an [agentgateway](https://agentgateway.dev) `mcpGuardrails`
remote processor: a gRPC `ExtMcp` server (`ext_mcp.proto`, vendored from agentgateway) that
classifies each `execute_sql` tool call and judges it with `flow_any.junco`, `lock.junco` and
its own `refund.junco`, plus a live page on `:8080`. It is behind the `agentgateway` feature:

```sh
cargo run --features agentgateway --bin junco-extmcp   # gRPC :9000, live page :8080
cargo test --features agentgateway --bin junco-extmcp
```

`integration/agentgateway/demo.sh up` builds it into an image and deploys it on kind next to
MySQL, DBHub and the released agentgateway image; `demo.sh` without arguments prints the
scenarios.

## Regorus integration

**Do not run the mirror script until the Regorus compiler has been ported to named fields.**
The byte-level `HistoryStore::intern` and numeric `RuleRuntime::bindings` interfaces remain available.

`scripts/update_regorus.sh` takes no arguments. It mirrors the four library crates
under `crates/` into the sibling `../regorus/src/`, deletes stale files inside those
four destinations, then runs `cargo fetch`, eight per-package and three full-consumer
`cargo verus verify --locked` gates, and the `history_table` benchmark with
`history-cached` and `history-uncached` Criterion baselines.

The script validates all paths before writing: no symlinks, and the Regorus crates
must already exist. It requires `rsync`, Rust `1.98.1`, `verus`, `cargo-verus` and Z3
(`VERUS_Z3_PATH` or `z3`) on `PATH`. It does not roll back a failed check; copied files
remain for inspection. `scripts/test_update_regorus.sh` checks that an unsafe
destination aborts before any crate is touched.
