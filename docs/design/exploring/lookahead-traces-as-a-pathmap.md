# Lookahead traces as a PathMap

**Status:** implemented integration report, re-derived 2026-08-04; revised 2026-12-09 for the
bounded-lookahead ruling

**MeTTaIL baseline:** `51d84ae3`

**F1r3node baseline:** `d68d8b9c`
**Normative proposal:** F1r3fly Improvement Process Submission `2026-01-08-Lookahead.md`

This report replaces the earlier proposal preserved under this filename. That proposal described a
flat set of digest lists, copied trace vectors, list-backed EPathMaps, a missing EPathMap matcher
arm, and unavailable `last`/lowering operations. All of those implementation premises are now
obsolete. This page records the current process-trace, search, and PathMap delivery architecture.

---

## 1. Notation

| Symbol or term | Meaning |
|---|---|
| **FIPS** | F1r3fly Improvement Process Submissions; here, the lookahead proposal |
| **BFS** | breadth-first search |
| **COMM** | one committed communication between matching RSpace data and continuation |
| **PDA** | pushdown automaton with explicit heap stacks |
| **EPM1** | EPathMap format, version 1; F1r3node's canonical trie snapshot |
| **EPathMap** | homogeneous `Empty | Set(PathMap<()>) | Map(PathMap<Par>)` Rholang path trie |
| **trace** | the complete root-to-leaf process/configuration sequence for one branch |
| **step** | one rewrite transition — one COMM of the source program, or one guest rewrite — and the configuration that exists after it; the COMMs that a lowering adds to realize one transition are administrative and are not steps |
| **leaf** | a quiescent, truncated, or aborted branch result |
| $`E(S)`$ | the enabled rendezvous set in store configuration $`S`$ |
| $`D`$ | maximum explored step depth |
| $`E`$, $`L`$ | the explored edge count and delivered leaf count |

---

## 2. Required semantic shape

For `x!(P)[n]`, the proposal requires every result to retain the trace, not merely a digest that
names it. A served request in the surface form — a v2, v3 or v4 request — puts **one datum** on `x`.
The datum carries two set-mode EPathMap values, the names `success` and `failure`:

```text
process-trace ::= [input, saturated-initial, (proof-marker?, state)..., last]
success-entry ::= process-trace
failure-entry ::= process-prefix ++ [[code, message]]
```

| Name | Members |
|---|---|
| `success` | the trace of every branch that finished before step $`n`$, and the trace of every branch that still runs at step $`n`$ |
| `failure` | the trace of every branch that aborted, followed by the two-element error list that the proposal requires |

A **step** is one rewrite transition: one COMM of the source program, or one guest rewrite.
Administrative reduction is saturated to quiescence between steps and is not a step, and the COMMs
that a lowering adds to realize one transition are administrative and are not steps. A host COMM adds
its successor configuration to the trace; a guest rewrite adds its public proof marker and then its
successor. ⚠ A registered (in-Rho) guest runs its evaluator network as host processes in the
sandbox, and the explorer counts each COMM of that network as one step. A failure entry ends with
the configuration before the aborted step and does not pretend that the failed step fired.

The bound has two boundary cases:

- `[0]` fires no step and gives the single trace `[P, S]`, where `S` is `P` after administrative
  reduction. `trace.nth(0)` is exactly the submitted `P`.
- `[*]` has no step bound, so the last node of every `success` trace is a quiescent configuration.

**The last node is the continuation.** The last node of a `success` trace is the reified
configuration that its branch reached. A program continues the branch when it runs that process, or
when it sends it again as `x!(state)[k]`. In the EveryTrace mode, `[k]` from the last node of each
`success` trace `t` of `[n]`, with each continued trace `u` spliced as `t ++ u[2..]`, gives the
traces of `[n + k]`, and each failure of `[n]` passes through unchanged. This is
`LookaheadBoundedTraces.continuation_law` in
[`formal/rocq/runtime_grammar/theories/LookaheadBoundedTraces.v`](../../../formal/rocq/runtime_grammar/theories/LookaheadBoundedTraces.v).
Its re-rooting hypothesis, `saturate (view f) = inl f`, holds for a reified state with two
differences:

1. A body that runs `new` after the cut mints other unforgeable names, because a `Par` cannot carry
   the `Blake2b512Random` state of a datum or of a continuation.
2. The data of one channel, and the continuations of one channel, can appear in another order,
   because `reify` orders them by their `Produce` and `Consume` hashes and those hashes cover the
   random state.

A continued trace is therefore a trace of the branch up to the names minted after the cut and up to
the order of parallel components.

The search classifies each branch three ways, and that classification stays internal:

| Collection | Branch condition | Terminal information | Published on |
|---|---|---|---|
| `success` | $`E(S) = \varnothing`$ | reified quiescent configuration | the v1 bare API reply, `^spec-success`, `^spec-delivery` |
| `truncated` | the bound ended and $`E(S) \ne \varnothing`$ | `(handle, frontier)` after the trace | `^spec-truncated` as `[trace, handle, frontier]`, `^spec-delivery` |
| `failure` | reduction or resource refusal | stable error code and bounded message | the reply on `x`, `^spec-failure`, `^spec-delivery` |

`handle` is a 32-byte digest that names the host-retained `ResumableBranch`. It is only the exact
internal resume, which also keeps the random state; it never replaces a process node. `frontier` is
$`|E(S)|`$ at the cut. The reply has no third collection: a running branch is a `success` member.
The versioned channel `^spec-truncated-v2` is retired, and no channel replaces it. A running branch
reaches a versioned reply only as a `success` member (owner ruling Q2-FIPS).

![Figure 1 — current trace path from shared in-memory history to set-mode EPathMap](figures/lookahead-trace-shape.svg)

*Figure 1. Every delivered member is a complete process path. `PathMap<()>` owns set membership,
canonical order, deduplication, prefix compression, and EPM1 serialization. Source:
[lookahead-trace-shape.puml](figures/lookahead-trace-shape.puml).*

---

## 3. Persistent and stack-safe in-memory traces

`rholang-runtime/src/speculation.rs:572-759` defines `ReductionTrace` as:

- an `Arc<[Par]>` root containing the input and saturated initial configuration;
- an optional `Arc<TraceLink>` tail;
- a step count;
- a rolling content digest.

Each `TraceLink` points to its parent and owns the structured rendezvous name plus the reified
post-COMM configuration. Extending a branch allocates one link and increments at most one shared
reference count, so extension is $`\Theta(1)`$ in trace depth. Sibling branches share their prefix.

`processes()` and `rendezvous_names()` materialize root-to-leaf order iteratively. `Drop` repeatedly
unwraps the unique suffix and stops at the first shared prefix, avoiding recursive `Arc` teardown.
`Clone` is an `Arc` clone rather than a copy of every ancestor.

![Figure 2 — ReductionTrace shares branch prefixes and uses iterative materialization and teardown](figures/lookahead-trace-representation.svg)

*Figure 2. The implemented persistent trace changes per-edge copying into constant-time extension;
materialization occurs once for each delivered leaf. Source:
[lookahead-trace-representation.puml](figures/lookahead-trace-representation.puml).*

**Algorithm 1 (Extend and materialize a persistent trace).** Store each result behind one immutable
parent link, then fill the final output from leaf to root without recursion.

```pseudocode
EXTEND(trace, rendezvous, result)
    digest <- hash(trace.digest, canonical_protobuf(result))
    tail <- Arc(TraceLink(parent = trace.tail, rendezvous, result))
    return ReductionTrace(trace.root, tail, trace.steps + 1, digest)

MATERIALIZE(trace)
    output <- fixed array of trace.root.length + trace.steps
    copy root processes into the prefix of output
    cursor <- trace.tail
    index <- output.length
    while cursor exists
        index <- index - 1
        output[index] <- clone(cursor.result)
        cursor <- cursor.parent
    return output
```

The output construction costs $`\Theta(d)`$ at a leaf of depth $`d`$, which is unavoidable because
the published path contains those $`d`$ nodes. Across a search, trace-structure work is
$`\Theta(E)`$ and final materialization is $`\Theta(L \cdot D)`$ in the worst case. Native-stack
use remains constant in $`D`$.

---

## 4. Search-state resource behavior

`rholang-runtime/src/speculation/search.rs:880-1272` runs a level-stratified search with three
selectable semantics:

| Mode | State-space interpretation |
|---|---|
| `IndependenceReduced` | graph search plus sleep-set partial-order reduction |
| `DistinctConfigurations` | graph search; merge equal configurations |
| `EveryTrace` | tree search; retain every choice sequence |

The visited key is a 32-byte content digest rather than a retained vector of formatted map entries.
A singleton conflict class moves its `HotStoreState` into the sandbox and needs no full-state clone.
A branching node retains one parent snapshot; later siblings clone only while another sibling still
needs that parent, and the final sibling consumes it by move.

The remaining heap slope is semantic state, not recursive-stack growth:

- the frontier must retain one store state per live branch;
- a true conflict class needs enough parent copies to evaluate its alternative firings;
- delivered PathMap keys must contain the complete process paths requested by the interface.

Those allocations can exhaust a memory budget for an enormous state space, but they cannot cause a
native stack overflow. No `RUST_MIN_STACK`, `stacker`, or traversal-depth cap is part of the search.
A persistent `HotStoreState` could reduce branch-copy cost further, but it is a separate RSpace data
model decision rather than an EPathMap correction.

### 4.1 Metering is the termination bound

The sandbox is funded from the host deploy's remaining budget. One budget unit corresponds to one
committed COMM, independent of the diagnostic `Cost.value` supplied to `reserve_comm`. Charging
back $`k`$ speculative COMMs therefore requires $`k`$ calls to the host's ordinary reserve point.

Unbounded lookahead owns no private node cap or traversal-depth cap. It terminates by exhausting a
finite host budget or by reaching quiescence, using the same accounting authority as ordinary node
execution.

---

## 5. Trie-native delivery

`rholang-runtime/src/speculation/delivery.rs` builds four set-mode EPathMaps from one
exploration. The reply on `x` uses two of them: the `success` name, which holds the finished and
the running traces, and `failure`. The legacy aggregate on `^spec-delivery` publishes the internal
classification `[success, truncated, failure]`, in which `success` holds only the quiescent traces
and each `truncated` entry is a running trace followed by its `(handle, frontier)` tuple.
`EPathMap::from_set_iter` encodes each completed trace entry directly into `PathMap<()>`; the
target retains neither a `Vec<Par>` member list nor a redundant value copy.

The four temporary vectors inside `deliver` — the quiescent, running, truncated, and failure
entries — provide failure-atomic construction: every success and truncated leaf is reified and
checked before any result is returned. The running entry and the truncated entry of one branch share
its reified trace nodes. The vectors are input staging for new tries, not a projection of an
existing EPathMap, and disappear after construction. The completed collections retain only PathMap
topology and metadata.

Set mode is important here:

- output branch order is not observable;
- duplicate process paths collapse by canonical key;
- common process prefixes share trie topology;
- both ground and non-ground `Par` paths are total through the canonical codec's escape arm;
- protobuf and bincode serialize the same EPM1 trie image.

Producer-side configuration canonicalization is still required. PathMap preserves the bytes of a
member; it cannot decide that two differently ordered process representations mean the same store.
`reify` and `resting_on` therefore sort store-owned collections by content-derived keys before
creating a process path.

![Figure 3 — deterministic delivery into the two reply PathMaps and the internal classification](figures/lookahead-groundness-and-ordering.svg)

*Figure 3. Reification canonicalizes each path member, and PathMap canonicalizes the unordered
collection of members. The reply datum on `x` holds the `success` set of finished and running
traces and the `failure` set. The internal classification holds the quiescent `success` set and the
`truncated` set, and shares the `failure` set. Both canonicalization stages are required for
scheduler-invariant output. Source:
[lookahead-groundness-and-ordering.puml](figures/lookahead-groundness-and-ordering.puml).*

The subject of a later request can hold PathMaps and zippers. For example, a process can send a
delivered `success` set as data. The last node of a trace keeps such data, and a later request
can continue from that node. The occurrence scan, `rholang-runtime/src/speculation/occurrences.rs`,
reads each PathMap of such a subject where it is. It moves a read zipper over the trie in trie
order, charges the length of each key, and decodes one key at a time. It does not copy the trie
into a list. A key or a zipper cursor that the canonical codec does not accept refuses the whole
scan. The integration plan defines the paths and the classes that the scan reports, in
[Occurrence paths and classes](../plans/installed-gslt-lookahead-integration.md#occurrence-paths-and-classes).

A state that a program sends again can hold an installed FLT in a PathMap key, a map value or a
zipper cursor. A version 1 request refuses such a subject. A version 2 request needs one claim
for each such FLT, at its child path. The claim keeps the FLT inert: it stays data, and no
provider reduces it. Its owner must be live, and publication checks the owner again. The
[refusal matrix](../plans/installed-gslt-lookahead-integration.md#refusal-matrix) gives the
result of each class.

### 5.1 Cost-authority boundary for reification

A waiting continuation persists its receive patterns and an **aggregate cost authority**: the
funding evidence associated with the whole continuation. It does not persist the individual cost
signature for each receive bind. The aggregate cannot be inverted to reconstruct those signatures.
Emitting the reconstructed receive with absent signatures would therefore change the meaning of a
possibly signed receive.

The current reifier uses the following failure-atomic rule:

```text
for each retained waiting continuation:
    reject an empty channel group, mismatched channel/pattern counts, or a system continuation
    if aggregate cost authority is present:
        return UnreifiableCostAuthority before constructing any receive bind
    otherwise reconstruct the ordinary unsigned receive binds
publish the result collections only if every required reification succeeded
```

This is deliberately conservative: an ordinary receive can also carry aggregate funding authority,
so presence of authority is **not** a test for whether a bind was signed. Such a receive is refused
for speculative publication until its individual signatures can be preserved. The ordinary runtime
execution path is unaffected. A future lossless carrier must be versioned with the continuation's
stored bytes and event identity; silently adding an optional field or inferring signatures from the
aggregate would not preserve historical replay.

The safety property is: whenever a retained configuration is published, none of its waiting
continuations had aggregate authority that the reifier discarded. The
[Rocq model](../../../formal/rocq/rho_bridge/theories/SpeculativeCostAuthority.v) proves this for a
whole continuation roster, and `reify_tests` checks ordinary success, typed refusal, publication
error propagation, and generated rosters. The proof models this fail-closed boundary, not the future
lossless storage format or the Rust implementation's byte equivalence.

---

## 6. Query and matching accessibility

The integration gaps named in the superseded proposal are closed at F1r3node baseline `d68d8b9c`:

| Former gap | Current disposition |
|---|---|
| MeTTaIL `lower_pathmap` | iterative lowering constructs set/map `EPathMap` directly |
| zipper/pathmap method routing | routed against native `EPathmapBody` and `EZipperBody` carriers |
| `last` | reducer method is present and shares `nth`'s failure behavior |
| `EPathmapBody` spatial matching | explicit set/map PDA arm, including retry and remainder behavior |
| list-backed wire format | replaced by homogeneous EPM1 trie serialization |

Programs can therefore use exact membership, prefix queries, zipper navigation, algebra, and
spatial matching without flattening a trace collection. Exact method names and refusal behavior are
pinned in `rholang-runtime/tests/rho_rholang_conformance.rs` and the target reducer suites.

---

## 7. Determinism and verification

The following distinctions are load-bearing:

1. A trace digest is order-sensitive and names one process path.
2. A content fingerprint is insensitive to store enumeration order and identifies a configuration.
3. An EPathMap is an unordered set of complete canonical paths.
4. A reified state continues its branch up to the names minted after the cut and up to the order
   of parallel components. The host-side handle keeps the exact state, its randomness included.

The current verification surface includes:

- `formal/rocq/runtime_grammar/theories/LookaheadBoundedTraces.v` for the zero bound, the
  `success` and `failure` members of a bound, composition, the continuation law, and the unbounded
  form; `formal/rocq/runtime_grammar/property-maps/LookaheadBoundedTraces.json` maps each law to
  the Rust tests that carry it;
- `rholang-runtime/src/speculation/search/continuation_tests.rs` for the generated continuation,
  re-rooting, resume-bridge, and metering properties;
- `rholang-runtime/src/speculation/server.rs` unit cells for the zero bound, the finished and running
  members of a bound, and the EveryTrace mode of versioned requests;
- the F1r3node public-route tests `public_lookahead_continues_a_returned_state` and
  `public_zero_bound_returns_the_subject_trace` in `node/src/rust/api/repl_grpc_service.rs`;
- `rholang-runtime/tests/x8_publication_is_scheduler_invariant.rs` for scheduler-width invariance;
- `rholang-runtime/tests/s2_speculative_branching.rs` for three-outcome branching and PathMap
  delivery;
- `rholang-runtime/tests/rho_rholang_conformance.rs` for lowering and native method parity;
- `rholang-runtime/src/speculation/delivery.rs` unit cells for construction-order independence,
  trace-terminal integrity, and set-mode EPathMap output;
- F1r3node's PathMap, protobuf, bincode, matcher, and stack-safety suites for the target carrier.

The occurrence scan, which reads the PathMaps of a later subject (section 5), has its own
verification surface. `formal/rocq/runtime_grammar/theories/LookaheadOccurrencePaths.v` proves
the laws of the occurrence paths, the order of the roster, the occurrence classes, and the
refusal of malformed keys and cursors.
`formal/rocq/runtime_grammar/property-maps/LookaheadOccurrencePaths.json` maps each theorem to
the Rust tests that carry it. The unit cells and generated properties of
`rholang-runtime/src/speculation/occurrences.rs` check PathMap keys and values, zipper cursors
and malformed input. They also check the occurrence classes and deep keys on a small stack.

Admission by class has its own tests. The unit cells and generated properties of
`rholang-runtime/src/speculation/server.rs` check these results:

- The version 1 refusal of a subject with an occurrence.
- The inert result of a complete set of version 2 claims, and the refusal of a partial set.
- The refusal of a claim on a Latent or Pattern occurrence.
- The owner checks at admission and at publication.

`formal/rocq/runtime_grammar/property-maps/LookaheadOccurrenceAdmission.json` maps them to the
theorems of `LookaheadOccurrencePaths.v` that they reuse. The F1r3node public-route tests in
`node/src/rust/api/repl_grpc_service/prepared_route_tests/lookahead_roster.rs` send these
subjects through the node.

The two cross-repository living reports remain authoritative for changing evidence:

- `f1r3node-rust-mettail/docs/design/stack-safety/stack-safety-report-2026-07-29.md`;
- `f1r3node-rust-mettail/docs/consensus/consensus-change-register.md`.

This report must be updated if a change moves any of the following: delivered entry shape, trace
mode, canonicalization order, PathMap mode, EPM1 bytes, host charging, or resumable-handle identity.
It must also be updated if a change moves the child numbering of the occurrence scan.

---

## 8. Residual engineering questions

These are not missing EPathMap integration:

- Settled by owner ruling Q2-FIPS (2026-12-09): the reply has no third public collection. Running
  branches are `success` members, and the last node of each trace is its continuation.
- The public route and every v2, v3 and v4 request explore in the EveryTrace mode, and installed guests
  always do. IndependenceReduced, the engine default, remains only for v1 bare API requests without
  an installed guest — host processes and registered in-Rho guests — and the continuation law does
  not hold there.
- Version 2 admits a claimed `Data` occurrence as inert, and version 4 admits a `Data` occurrence
  under the one grant of its language. Both refuse a Latent or Pattern occurrence. The provider
  accepts one closed root binding, or several top-level slots, each under its own handle. Each
  interleaving of the slot steps is a separate trace. Latent activation (record 14840) remains.
- Settled by owner decision D11 (2026-12-09): the scan does not visit `cost_signed_terms` or
  `cost_stacks`, so an FLT in a cost-signed body is not in the roster. These fields carry the
  `CostSig` and `CostStack` syntax of the old base, which the replacement of the base drops.
- whether RSpace eventually adopts a persistent `HotStoreState` representation;
- whether result construction should replace its three failure-atomic staging vectors with a
  transactional trie builder after profiling shows a material benefit.

None permits replacing PathMap with a list, set, ordinary hash map, or pair vector. Any future
optimization must preserve the set-mode EPathMap value and the deterministic process-path bytes.

---

## 9. References

- [PathMap integration contract](SPEC-pathmap-trie-transfer.md) — current homogeneous carrier,
  canonical codec, serialization, and stack-safe traversal rules.
- [Rholang language reference](../../languages/rholang.md) — generated syntax and lowering boundary.
- The lookahead FIPS, `approved/2026-01-08-Lookahead/2026-01-08-Lookahead.md` in the sibling FIPS
  repository. It is outside this repository. (no DOI registered)
- F1r3node source and living reports in sibling checkout
  `/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-mettail`, baseline `d68d8b9c`. (no DOI registered)
