# Installed GSLT lookahead in F1R3Lang

Status: partial implementation. The direct-root route and the route with one or more top-level FLTs beside host processes run through the public F1R3Lang evaluation path. The full contract below is not yet complete. A version 2 claim or a version 4 grant keeps a `Latent` occurrence inert, and a grant with `Match` keeps a `Pattern` occurrence inert. The occurrence scan finds the nested and transported occurrences, also in PathMap keys and values and in zipper cursors. It gives each one a path and a class. A version 2 claim or a version 4 grant keeps a `Data` occurrence inert (see [Refusal matrix](#refusal-matrix) and [Multi-slot lookahead and version 4 grants](#multi-slot-lookahead-and-version-4-grants)). The sandbox has the construct and pattern services, and it fires them as administrative reduction (see [Sandbox services and the administrative closure](#sandbox-services-and-the-administrative-closure)). A host step that puts an installed FLT in process position activates it. The provider admits it as a slot under its grant (see [Activation and dynamic slots](#activation-and-dynamic-slots)).

## Outcome and existing machinery

An ordinary Rholang application must be able to install a Theory/Module, construct an FLT with its syntax, and evaluate a send carrying that FLT with the existing lookahead suffixes, `x!(P)[n]` and `x!(P)[*]`. The result must retain every authorized execution trace, including successful, failed, and truncated branches, and be consumable through the approved PathMap interface.

Reuse the [lookahead request server](../../../rholang-runtime/src/speculation/server.rs), [breadth-first explorer](../../../rholang-runtime/src/speculation/search.rs), [service](../../../rholang-runtime/src/speculation/service.rs), and [delivery layer](../../../rholang-runtime/src/speculation/delivery.rs). The Rholang grammar and lowering already emit their request channels ([grammar](../../../languages/src/rholang.rs), [lowering](../../../rholang-runtime/src/rholang_ast.rs)). The current prototype registers a fixed, macro-generated Lambda guest with an in-Rholang prelude and seed. A dynamically installed GSLT instead has a checked semantic image and the [semantic transition kernel](../../../dovetail-runtime/src/semantic_transition_kernel.rs); it does not automatically have that prelude. Treating its reflected term as an inert, completed process would be an incorrect result, not a supported fallback.

**Activation rule.** A reflected installed root becomes active when the host evaluator puts it in process position. Activation is part of the host step that runs the body, and it is not a step of its own. The COMMs of a trampoline (the construct request and its reply) are administrative reduction of that step. One lookahead step is one rewrite transition, which can need many COMMs (owner answer OQ10). A `new` body runs at once, so an FLT in it is active at bound zero. A receive body runs when its COMM fires, so an FLT in it stays latent until then. Ordinary evaluation still drops an active FLT, as the reducer does today: an FLT reduces only in lookahead (owner ruling of 2026-12-10). The rule is that of section 3.3 of design report 27, and record 14846 builds it ([Activation and dynamic slots](#activation-and-dynamic-slots)).

That rule applies to an FLT that the request makes a slot: the subject root, or one top-level expression of the root. An FLT that the subject holds as data, for example a PathMap key, a map value or a zipper cursor element, is a value. Under the owner ruling of 2026-12-10 ("lookahead only"), an FLT reduces only in lookahead and through the explicit semantic endpoints. In lookahead, a claimed `Data` occurrence stays inert until a host body evaluates it. That activation is the work of batches L1 and L2 of record 14840. The [refusal matrix](#refusal-matrix) gives the result for each position.

The isolated F1R3Lang node composition now installs the lookahead definitions beside the language, FLT, theorem, and semantic services and binds them to the evaluation host budget (`node/src/rust/runtime/f1r3lang.rs`). The public evaluation test exercises the reply-channel success and failure PathMaps, including proof-distinct and mixed host/guest traces. This evidence is for the tested public evaluation route, not yet a claim that every production route and adversarial boundary is verified.

![The F1R3Lang request server feeds both RSpace communications and checked one-step guest rewrites into the existing breadth-first explorer; the explorer returns complete trace-indexed PathMaps or a typed refusal.](figures/installed-gslt-lookahead-flow.svg)

The diagram source is [PlantUML](figures/installed-gslt-lookahead-flow.puml).

## Verified slice and current boundary

The versioned internal request has three checked installed-guest forms. Version 2 binds a complete root FLT (including the explicitly admitted native text, integer, and Boolean forms) or a received root with an exact owner path. Version 3 binds each closed top-level FLT with one claim at a typed expression coordinate, `["expr", index]`. Ordinary Rholang sends, receives, and expressions remain host siblings. The coordinate identifies the expression itself, not a fingerprint search result. The complete source scanner rejects another guest hidden in a host child, an unclaimed or duplicate top-level guest, or a locator that names the wrong expression. Version 4 gives its authority as grants. Each grant is a language handle, and a claim is optional. A grant also covers the `Data` FLTs of its language ([Multi-slot lookahead and version 4 grants](#multi-slot-lookahead-and-version-4-grants)). Each form resolves an opaque installed handle, checks `Reduce` for each slot, retains the exact owner and semantic image, and revalidates authority before publication. A constructor tag alone never grants authority.

The provider splits the admitted top-level expressions before host saturation, then uses the existing breadth-first explorer for both host `COMM` edges and checked guest one-step rewrite edges. It rebuilds each public composite configuration from the host RSpace snapshot and the retained guest slot; it does not reparse theory source or run whole guest normalization as one edge. The root public trace begins with the submitted process and its saturated configuration. Each guest rewrite contributes a complete proof marker followed by its successor configuration; a host `COMM` contributes its successor configuration. Thus a host `COMM` independent of a guest proof can occur at every boundary of that proof path, and no equal-target rewrite proof is coalesced. The public Regex test derives the number of mixed schedules from the guest-only trace lengths and checks their queryable PathMap entries.

This is deliberately a restricted, fail-closed slice. The occurrence scan reports nested and transported FLTs with their paths and classes, also inside PathMaps and zippers (see [Occurrence paths and classes](#occurrence-paths-and-classes)). Version 1 refuses them, and version 2 needs a claim for each of them. Version 4 needs exactly one grant for the language of each `Data` FLT. A claim or a grant keeps a `Data` or a `Latent` occurrence inert. A grant with `Match` keeps a `Pattern` occurrence inert (see [Refusal matrix](#refusal-matrix)). The provider accepts one closed root binding, closed top-level bindings in expression order, or grants with no slot. Active guest children below the root, cross-owner morphisms, and provider-aware resumption of an installed guest are not inferred from tags or silently downgraded to host-only search. The current host-only resume API explicitly refuses a retained installed guest. These cases remain acceptance work under the broader contract below.

### Resource settlement across refusals

The sandbox and the live deploy have distinct budgets. The service returns a `LookaheadAttempt` containing the sandbox's consumed COMM count even when a provider refuses after earlier host COMMs. Its response or refusal is private until the public request handler calls `settle` against the live deploy budget. Settlement invokes the existing host charge operation once per consumed COMM before either outcome can be published. It does not treat a failed exploration as free work.

| Exploration outcome | Host can pay the full receipt | Public behavior |
|---|---|---|
| Response | Yes | Publish the complete response. |
| Refusal | Yes | Publish only the typed request error. |
| Either | No | Report the unaffordable charged prefix and withhold the response. |

The bounded [Rocq settlement model](../../../formal/rocq/runtime_grammar/theories/InstalledLookaheadEveryTrace.v) specifies the count-level law: an error and a response with the same consumed count owe the same charge; publication requires complete settlement. It abstracts the live budget as the number of `reserve_comm` calls affordable at the fixed speculation weight. The production correspondence must be checked against the actual charge loop and public request route; the model alone does not prove that correspondence.

Evidence: the feature-enabled public-node test `actual_regex_application_uses_shared_provider_public_route` passed after the settlement change with the inline Regex GSLT and application fixture. The checked-guest search suite passed 6/6, including a provider refusal after a host COMM and a 128-case generated settlement property; the service wire-shape suite passed 5/5 and the public service ABI suite passed 6/6. The typed-locator, exact split/rejoin, and charge-settlement theorems in [InstalledLookaheadEveryTrace.v](../../../formal/rocq/runtime_grammar/theories/InstalledLookaheadEveryTrace.v) compile under a 4 GB memory limit. Extracting all other applicable modeled invariants into production properties remains a verification gate. These checks establish a restricted slice, not the full multi-guest, resource, replay, or cross-language correspondence.

## Semantic model

The speculative configuration consists of one sandbox RSpace snapshot, its active reflected guest occurrences, the installed-language authority bound to those occurrences, and a finite budget. Guest occurrences are identified structurally in the snapshot; they are not reparsed from source or copied into an unrelated state store.

An active occurrence is a slot. The provider reduces it, and its owner must grant `Reduce`. An occurrence that the subject holds as data is inert. No provider reduces it, and its owner must be live. Publication checks the owner of each slot and of each inert occurrence again. The [refusal matrix](#refusal-matrix) gives the result of each occurrence.

At each configuration, the existing explorer enumerates a disjoint union of enabled host rendezvous occurrences and checked guest rewrite occurrences. Each guest occurrence records its exact owner, location, rule, premise proof, and transition receipt. Equal target terms reached by different rules remain different edges in the FIPS-conformant every-trace mode. The present normalizer's equal-target grouping is useful for normal-form sets, but it is not a permissible substitute for the uncoalesced step roster.

One bounded lookahead step is one selected host COMM or one selected guest semantic transition. Administrative saturation and structural reflection consume their own metered work but do not silently add a trace edge. At bound zero, a configuration with enabled edges is truncated; a configuration with no enabled edges is successful. Unbounded search remains bounded by finite host funding, with exhaustion reported as failure or undetermined evidence, never as a fabricated normal form. The explorer retains its breadth-first frontier, deterministic edge names, resumable truncation handles, and separate success/failure/truncation outcomes.

Mixed host/guest edges are considered conflicting unless an existing checked independence proof permits commuting them. No top-k filter, equal-target coalescing, or selected-normal-form shortcut may discard a trace before its evidence is evaluated. The public FIPS route uses the every-trace mode. Any independence-reduced mode remains an explicit, separately documented optimization with its distinct trace contract.

### Refusal matrix

The refusal matrix gives the result of each installed occurrence of a lookahead subject. The owner decided it on 2026-12-09 with the answers OQ7 and OQ9 to OQ14. Record 9364 holds the decided text. Section 5.6 of design report 27 derives it, in `docs/work-logs/f1r3lang-m1-takeover-20261209-27-latent-flt-activation-design.md` of the node repository. The owner answer OQ19 of 2026-12-10 sets the row of an activation without `Reduce`.

| Term | Meaning |
|---|---|
| class | `TopLevel`, `Latent`, `Pattern` or `Data`. The innermost field that holds the occurrence sets the class ([Occurrence paths and classes](#occurrence-paths-and-classes)). |
| claim | An entry `[path, handle, category, context]` of a version 2 request. It names one occurrence by its child path and gives its owner handle. |
| grant | A language handle of a version 4 request (batch S1). It gives authority to an occurrence that no claim names. |
| slot | An occurrence that the installed provider reduces in the sandbox. Its owner must grant `Reduce`. |
| inert | An occurrence that stays a value. No provider reduces it. Its owner must be live. The owner needs no right. |
| activation | The point at which a host body evaluates an FLT, so that the FLT becomes a slot (batches L1 and L2 of record 14840). |
| live envelope | The `^live-slot-v1` form of a fill that keeps running (batch F1). |

| Case | Decided result | Current behavior |
|---|---|---|
| Top-level root | Slot (v2, v3, v4). | A v2 root claim admits one slot. Version 3 admits one slot for each claim, and version 4 one slot for each top-level FLT. |
| Data root | Inert under a grant. It activates under that grant when a body evaluates it. | As decided. A v2 claim or a v4 grant admits the occurrence as inert, and the pre-scan reports it when a body evaluates it (batch L2). |
| Two different grant handles for one fingerprint (v4) | A top-level FLT of that fingerprint needs a claim. A Data FLT of that fingerprint is refused (OQ1). | As decided. |
| Latent root that the scan finds in a body | Inert under a v2 claim or a v4 grant. A v2 claim on a Latent occurrence is accepted as inert. | As decided (batch L3). The owner of the v2 claim also joins the activation grants of the request. |
| Latent installed FLT (trampoline) | Activates when its body runs. | As decided. The administrative closure runs the trampoline (batch L1). The pre-scan of the confined reply reports the root with its request (batch L2). |
| Activation without exactly one grant | Abort. | As decided: the host edge is one failure leaf. A construct request must name the grant that the root selects. An explorer with no provider aborts on every activation. |
| Activation under a grant without `Reduce` | Inert (OQ19). | As decided: the root adds no slot, and the branch continues. |
| Activation that holds a name, or a construct error | Abort. | As decided: the admission refuses a root with a name other than an installed tag, and a construct error fails the step. |
| Activation through `EMethod`, `Match`, `If`, `Bundle` or a cost-signed term | Abort (OQ12). | As decided: the pre-scan refuses such a term when it reaches an installed tag after substitution. |
| Live envelope before F1 | Abort. | No live envelope exists before batch F1: a fill that holds a name fails the construction, which aborts the step. |
| Pattern root | Never a slot or a claim (OQ14). It is inert under a grant with the `Match` right after the L1 sandbox test passes, and refused otherwise. | As decided (batch L3). The grant must be the one grant of its language. A v2 request has grants only from its claims on Latent occurrences. |
| v1 subject that activates a root | Abort. | Version 1 refuses a subject with any occurrence before a sandbox exists. A host-only exploration refuses each activation, also that of a trampoline. |

The matrix has no slot-limit row, because the owner removed the slot limit (OQ13).

**Admission rule.** Let $`R`$ be the occurrences of the roster at child paths, and let $`\ell(o)`$ be the child path of an occurrence $`o`$. A version 2 request refuses a roster with a root slot, because only a version 3 claim names a root slot. Let $`C`$ be the claims of the request. The claim paths must be strictly ordered, and no claim path may be a prefix of another. A claim $`c \in C`$ has the path $`p(c)`$ and the owner handle $`h(c)`$. Let $`\kappa(p)`$ be the class of the roster occurrence at the path $`p`$, or $`\bot`$ when no roster occurrence has that path. A claim on such a path names a native literal root, which has no tag for the scan to find. Admission first requires that the claims cover the roster:

```math
\{\, \ell(o) \mid o \in R,\ \kappa(o) \neq \mathsf{Pattern} \,\} \subseteq \{\, p(c) \mid c \in C \,\}
```

Then it gives each claim one result:

```math
\mathit{admit}(c) =
\begin{cases}
\mathsf{inert} & \text{if } \kappa(p(c)) \in \{\mathsf{Data}, \mathsf{Latent}\} \text{ and } h(c) \text{ is live} \\
\mathsf{slot} & \text{if } \kappa(p(c)) \in \{\mathsf{TopLevel}, \bot\} \text{ and } \mathsf{Reduce} \in \mathit{rights}(h(c)) \\
\mathsf{refuse} & \text{otherwise}
\end{cases}
```

Let $`G`$ be the owners of the claims on `Latent` occurrences, the activation grants of the request (batch L3). A `Pattern` occurrence $`o`$ has no claim. It is inert when exactly one handle $`g \in G`$ has its fingerprint $`\mathit{fp}(o)`$ and $`\mathsf{Match} \in \mathit{rights}(g)`$. Otherwise the claims do not cover the roster, and the request is refused.

Each accepted claim also needs a term with the fingerprint of the owner, or a supported native literal, at its path. The owner must bind the declared category, and the checked decode of the term must succeed. One refused claim refuses the whole request before a sandbox exists. At each produce commit, publication checks the owners in one registry snapshot. The owner of a slot must still grant `Reduce`, and the owner of an inert occurrence must still be live.

A version 2 root claim overlaps every other path, so a version 2 request has one root slot, or only inert claims and native-literal claims. A native-literal claim below the root reaches the provider, and the provider refuses it, because the provider accepts only a root slot or top-level slots.

![Admission scans the subject, refuses a version 1 subject with an occurrence, and checks that the version 2 claims cover the roster. A claim on a Pattern occurrence is refused. A claim on a Data or Latent occurrence keeps it inert with a live owner, and a root claim is a slot with Reduce. A Pattern occurrence is inert under one activation grant with Match. Publication checks every owner again.](figures/installed-occurrence-admission.svg)

The diagram source is [PlantUML](figures/installed-occurrence-admission.puml). Blue is structure, green is an accepted claim, violet is the publication check, red is a refusal, and gray is a request without claims.

### Sandbox services and the administrative closure

Batch L1 of record 14840 (record 14845) gives the lookahead sandbox two installed-language services: FLT construction and FLT pattern preparation. `language_sandbox_definitions` in [language_install.rs](../../../rholang-runtime/src/language_install.rs) holds them. The sandbox gets them beside the request definitions when the request has a live language runtime. The sandbox matcher resolves the prepared FLT patterns of that runtime, as the matcher of an ordinary run does.

A *latent FLT* is an installed FLT with a run-time selector in a body. The lowering makes it a *trampoline*: `new ret in { construct!(req) | for (r <- ret) { body' } }`, with `*r` at the site of the FLT. A receive with an installed FLT pattern has a second trampoline on the pattern band. Without the services, the request of a trampoline stays pending, so the rest of the body never runs.

**Rule (owner answer OQ10 (a), verbatim).** "Option 1, each lookead step corresponds to a rewrite transition, not a COMM event. Multiple COMMs might be required for a single rewrite transition." The construct COMM, the pattern COMM and the reply COMM of a trampoline are administrative reduction. They are never trace steps, and the bound `[0]` includes them.

**The administrative closure.** The sandbox runs `administrative_closure` after `saturate` and after each `fire`. Report 27 calls this closure settle. It reads $`E(S)`$, the enabled rendezvous of the state $`S`$, in its deterministic order. It fires the first eligible rendezvous with no trace step, and it repeats until no rendezvous is eligible. Two kinds of rendezvous are eligible:

1. **A service rendezvous.** Its one channel is the construct or the pattern channel, and its continuation is the installed system process. No program continuation waits on that channel. The closure decodes the request and records its reply name, its handle and its category.
2. **A confined reply.** Its one channel is a reply name that the closure recorded. The channel has one datum and one linear continuation with one bind. The name is one private name, and it occurs nowhere else in the store.

A request that does not decode stays a host COMM. A reply that fails the confinement check also stays a host COMM. A program receive on the construct channel makes the service rendezvous ineligible, so both rendezvous stay host COMMs.

**Why confinement makes eager firing sound.** No other process holds a confined name, so no other COMM can use it. Only a private name can be confined, because a program can compute a public name at run time. The store search reads every datum, channel, join, continuation pattern and continuation body. An unreadable term counts as an occurrence.

Let $`\rightarrow_a`$ be one administrative COMM, and let $`S \xrightarrow{\ell} S'`$ be one visible step with the label $`\ell`$. An *interleaved run* mixes the two kinds of steps. An *eager run* fires every administrative step before each visible step. Theorem 13 of the activation model, `confined_admin_closure_preserves_traces` in [LookaheadLatentActivation.v](../../../formal/rocq/runtime_grammar/theories/LookaheadLatentActivation.v), states that both kinds of runs give the same visible traces $`L`$. In the model, $`\mathit{settle}`$ is the closure:

```math
\mathit{interleaved}(S, L, S') \Rightarrow \mathit{eager}(\mathit{settle}(S), L, \mathit{settle}(S'))
\qquad
\mathit{eager}(\mathit{settle}(S), L, S') \Rightarrow \mathit{interleaved}(S, L, S')
```

The theorem has four hypotheses. The closure reaches its result by administrative steps, and the result has no administrative step. Administrative steps commute, and an administrative step never disables a visible step. The run-time confinement check discharges the last hypothesis.

**Metering.** The closure fires through the checked commit of `fire`. The sandbox budget meters each closure COMM as a COMM (DR-131), and the closure adds no metering seam.

**Sandboxes that are not standalone.** `fire` refuses outside a standalone CostV2 sandbox, and the closure fires through `fire`. So in a legacy or consensus request, a trampoline that the closure must fire makes saturation fail. The exploration then gives one failure with an empty trace, where the trampoline stalled before. This fails closed (coordinator decision of 2026-12-10).

**Relation to the τ classes.** The step display already treats some COMMs as machinery. `RuntimeTauClass` in [language.rs](../../../runtime/src/language.rs) names the drive, subst, AC and float families of compiled guests. `TauChannelClassifier` in [step.rs](../../../rholang-runtime/src/step.rs) finds them by their reserved channel names, and the display hides these τ COMMs by default. The administrative closure has the same intent for the trampoline COMMs of installed languages, and it adds no τ class. It decides by the construct and pattern band channels and by confinement. It also fires these COMMs eagerly, so they are never steps of a lookahead trace. A τ COMM stays a step that only the display hides.

**Excluded services.** The install and theorem services change shared state, so they stay out of the sandbox. The parse and semantic services also stay out in M1. An explicit call to one of these services stays pending, as it did before batch L1.

![The administrative closure reads the enabled rendezvous of the sandbox state in order. It fires each service rendezvous and each confined reply with no trace step, and it stops when no rendezvous is eligible. Host COMMs stay enabled.](figures/installed-lookahead-administrative-closure.svg)

The diagram source is [PlantUML](figures/installed-lookahead-administrative-closure.puml). Blue is a sandbox step, green is an administrative COMM, and violet is the settled state.

The tests are in [administrative_closure_tests.rs](../../../rholang-runtime/src/speculation/administrative_closure_tests.rs), and `t9_a_closed_trampoline_reaches_the_ordinary_configuration` of [s1_speculative_sandbox.rs](../../../rholang-runtime/tests/s1_speculative_sandbox.rs) compares the whole closed configuration with the ordinary reducer:

| Test | Result |
|---|---|
| `latent_flt_body_runs_like_ordinary_evaluation` | The body of a latent FLT runs in the sandbox as in ordinary evaluation. |
| `construct_and_reply_are_not_trace_steps` | The trace has the host COMM only, and the budget meters both closure COMMs. |
| `unconfined_reply_stays_a_host_step` | A reply name that another process holds gives a host COMM. |
| `foreign_receive_on_construct_channel_blocks_settle` | A program receive on the construct channel blocks the closure. |
| `install_service_is_absent_in_sandbox` | The sandbox has the construct and pattern services only. |
| `installed_pattern_receive_matches_in_sandbox` | A receive with an installed FLT pattern matches as in ordinary evaluation (owner answer OQ14 (a)). |
| `settle_order_does_not_change_the_state` | Each firing order of the eligible rendezvous gives the same state. |

### Activation and dynamic slots

Record 14846 (batch L2 of design report 27, sections 5.2 to 5.6) captures the roots that a host step puts in process position. It admits each one as a slot. The model is [LookaheadLatentActivation.v](../../../formal/rocq/runtime_grammar/theories/LookaheadLatentActivation.v) (M0e, revision r3), and its [property map](../../../formal/rocq/runtime_grammar/property-maps/LookaheadLatentActivation.json) links each theorem to its test.

**The pre-scan.** [`administrative_roots`](../../../rholang-runtime/src/speculation/activation.rs) runs before the reducer drops a root. It reads the injected program in `saturate_activating`. It reads each fired body and its environment in `dispatch`, also the body of each confined reply. It walks only the administrative region:

1. A top-level expression that is an installed root is an activation with origin `Direct`.
2. A top-level variable reads its value through the public N substitution (`substitute_no_sort`), and the walk continues in that value as a process. A root there has origin `Value`. When the body is the confined reply of a recorded request, the origin is `Construct` with the handle and category of that request.
3. The body of a `new` is walked under `env.shift(bind_count)`, as the N substitution walks it, so the new names stay opaque.

The walk skips sends, whose data stay data, and receives, whose bodies stay latent. A method, a match, a conditional, a bundle or a cost-signed term evaluates its operands. R cannot place a root that such a term reaches. When such a term reaches an installed tag after substitution, the step aborts (owner answer OQ12 (a)). The pre-scan is therefore sound, and it is complete for the programs of the R lowering except a method result that holds a root.

**Admission.** The explorer passes the activations to `CheckedGuestProvider::initial` and `after_host_comm`, and `resume` passes none. [`admit_activation`](../../../rholang-runtime/src/speculation/installed_provider.rs) takes each root in order:

1. Select the one grant whose fingerprint the root has (`GrantSet::select`). A construct request must name that grant.
2. Check that the grant is live. Without `Reduce` the root stays inert, adds no slot, and the branch continues (owner answer OQ19).
3. Refuse a root that holds a `GPrivate`, `GDeployId`, `GDeployerId` or `GSysAuthToken` other than an installed tag (ruling 9290).
4. Re-admit the root with `checked_input` under its category. A construct request gives its root category. Else the v2 claim of the grant gives its category, else the root constructor does (owner answer OQ1).
5. Charge the retained bytes of its key to the codec budget of its language, and append its slot.

A refusal at the subject refuses the request. A refusal after a host COMM makes that host edge one failure leaf, and the search goes on (owner answer OQ3).

**Dynamic slots.** Let $`S`$ be the slots before a host step and $`a_1, \dots, a_m`$ its activations. The slots after the step are

```math
S' = S \mathbin{+\!\!+} [\, \mathit{slot}(a_i) \mid 1 \le i \le m,\ \mathit{admit}(a_i) = \mathsf{slot} \,]
```

so the slots of the request bindings come first, in locator order, and each activated slot follows in activation order. The published composite appends the slot expressions to `reify(host)` without sorting, so this order is the canonical order. It reads no term, which the model hypotheses `canonical_insert_keeps_order` and `canonical_order_ignores_terms` need. A reified host holds no top-level expression, so slot $`i`$ has the locator $`(\texttt{"expr"}, h + i)`$ with $`h = 0`$. Slots are a multiset: each run of a body is a new instance, and a persistent receive gives one slot for each firing. No slot limit exists beyond phlogiston and the byte limits of the reply (owner answer OQ13).

**Owner records.** `GuestSlotState::binding_index` names an owner record. Let $`k`$ be the number of request bindings. Index $`i < k`$ names request binding $`i`$, and index $`i \ge k`$ names admitted activation $`i - k`$. Each record holds the handle of its grant, the installed language and the category of its root. Thus `checked_input` and the rewrite roster treat an activated slot as a bound one. The installed provider forces EveryTrace, and an activation adds no sleep set.

**Budgets.** The closure COMMs are metered as COMMs. The pre-scan adds no budget: it reads each node of the administrative region once, and the reducer evaluates and charges that region right after it. Admission uses the `ReflectedCodecBudget` of the language of the grant. No new metering seam exists (decisions D11 and D12).

![One host step with activation: the COMM fires, the pre-scan reads the body, the reducer runs it, the closure settles the trampolines and pre-scans each confined reply, and the provider admits each root under its grant, keeps it inert without Reduce, or refuses the edge.](figures/installed-lookahead-activation.svg)

The diagram source is [PlantUML](figures/installed-lookahead-activation.puml). Blue is a host step, green is the administrative closure, violet is the admission, gray is an inert root, and red is a refusal.

The tests are in [activation_tests.rs](../../../rholang-runtime/src/speculation/activation_tests.rs), and five public tests run in the node (`prepared_route_tests::latent_activation`).

| Test | Result |
|---|---|
| `receive_body_flt_activates_one_slot` | A receive body activates its FLT when the receive fires, with no extra trace step. |
| `persistent_receive_activates_a_slot_per_firing` | Each firing of a persistent receive adds one slot, also for equal terms. |
| `new_body_flt_is_active_at_zero_bound` | An FLT in a `new` body is a slot of the saturated root. |
| `hole_takes_the_value_bound_at_activation` | Each instance fills its hole with the value that its receive bound. |
| `data_flt_evaluated_by_a_body_activates_under_grant` | A data root is inert under its grant until a body evaluates it. |
| `nested_trampolines_activate_each_root_once` | Two trampolines settled in one step give two slots. |
| `activation_without_grant_aborts` | No grant, or a grant of another language, makes the host edge one failure leaf. |
| `name_fill_aborts_at_activation` | A name fill fails the construction, and a root with a name fails admission. |
| `method_reached_root_aborts` | A method that can return a root aborts the step. |
| `activated_slot_steps_under_its_grant` | The activated slot reduces under its grant at `["expr", 0]`. |
| `host_projection_equals_host_only_exploration` | Without slots and guest steps, each run is a prefix of the ordinary run, and one run has all of it. |
| `prescan_matches_reference_evaluator` | The pre-scan agrees with a reference evaluator of the activation rule. |
| `reroot_roundtrip_with_activated_slots` | Re-rooting the view of a reached configuration gives that configuration, and no step forges an inert fingerprint. |
| `canonical_slot_order_is_stable` | A host step appends slots, and a guest step changes its own slot in place. |

### Multi-slot lookahead and version 4 grants

One lookahead subject can hold $`k \geq 1`$ top-level FLTs beside host processes. Each FLT is a slot under its own language handle. Records 14836 and 14837 (batch S1) give this behavior. The Rocq model [LookaheadMultiSlot.v](../../../formal/rocq/runtime_grammar/theories/LookaheadMultiSlot.v) (M0b) specifies it, and the property map [LookaheadMultiSlot.json](../../../formal/rocq/runtime_grammar/property-maps/LookaheadMultiSlot.json) names the Rust tests of each law.

| Term | Meaning |
|---|---|
| slot $`i`$ | The top-level FLT at position $`i`$ among the top-level FLTs of the subject, counted in expression order from zero. |
| configuration | A pair $`(H, \vec t)`$ of a host RSpace state $`H`$ and the slot terms $`\vec t = [t_0, \ldots, t_{k-1}]`$. |
| $`\mathit{view}(H, \vec t)`$ | The public configuration: $`\mathit{reify}(H)`$ with the slot expressions appended in slot order. |
| $`h`$ | The number of expressions of $`\mathit{reify}(H)`$. A reified host holds no expression, so $`h = 0`$ in practice. |
| locator | The locator of slot $`i`$ is $`\mathtt{expr}(h + i)`$. |
| grant | A language handle of a version 4 request. Equal handles count as one grant. |
| $`G`$ | The set of distinct grants of a request. |
| $`\mathit{fp}(x)`$ | The language fingerprint of a handle or of an FLT. |

**Envelope.** A version 4 request sends this datum on `^spec-all-v4` or `^spec-n-v4`:

```text
envelope ::= [4, subject, grants, claims]
grants   ::= [handle, ...]
claims   ::= [claim, ...]            (may be empty)
claim    ::= [["expr", index], handle, category, 0]
```

The handle of a claim must be one of the grants. The claim indexes must increase strictly, and each claim must name a top-level FLT. A nonzero context is refused.

**Grant selection.** A fingerprint selects a grant only when exactly one grant has that fingerprint (model `select_grant`):

```math
\mathit{select}(G, f) =
\begin{cases}
g & \text{if } \{\, g' \in G \mid \mathit{fp}(g') = f \,\} = \{ g \} \\
\bot & \text{otherwise}
\end{cases}
```

**Admission.** Let $`r_0, \ldots, r_{k-1}`$ be the top-level FLTs at the expression indexes $`e_0 < \cdots < e_{k-1}`$. Slot $`i`$ gets one handle (model `root_grant`):

```math
g_i =
\begin{cases}
\mathit{handle}(c) & \text{if the claim } c \text{ names } e_i \text{, } \mathit{handle}(c) \in G \text{ and } \mathit{fp}(\mathit{handle}(c)) = \mathit{fp}(r_i) \\
\mathit{select}(G, \mathit{fp}(r_i)) & \text{if no claim names } e_i
\end{cases}
```

Admission then applies these rules:

1. Each slot needs $`g_i \neq \bot`$ and $`\mathsf{Reduce} \in \mathit{rights}(g_i)`$.
2. A claimed slot has the category of its claim, and the checked decode must accept its term at that category.
3. An unclaimed slot has the category of its root constructor (owner answer OQ1). A root label that names no constructor, or a constructor of two syntax sorts, refuses the request.
4. Each `Data` FLT $`d`$ needs $`\mathit{select}(G, \mathit{fp}(d)) \neq \bot`$, and that grant must be live.
5. Each `Latent` FLT $`l`$ needs $`\mathit{select}(G, \mathit{fp}(l)) \neq \bot`$, and it stays inert (batch L3).
6. A `Pattern` FLT $`q`$ is never a slot or a claim. It needs $`\mathit{select}(G, \mathit{fp}(q)) = g \neq \bot`$ with $`\mathsf{Match} \in \mathit{rights}(g)`$, and it stays inert (owner answer OQ14 (a)).

One refusal refuses the whole request before a sandbox exists. The node then puts one report on `^spec-err` and no datum on the reply channel. Thus two different handles for one fingerprint need claims for the slots of that fingerprint, and they refuse a `Data` FLT of that fingerprint.

**Exploration.** At each configuration, the siblings are every host COMM and every guest edge of every slot (model `roster_is_union`). A guest edge of slot $`i`$ is one proof $`\pi`$ of the kernel roster of $`t_i`$ under $`g_i`$ (model `slot_dispatch_under_own_handle`):

```math
(H, [t_0, \ldots, t_i, \ldots, t_{k-1}]) \xrightarrow{\ \mathtt{expr}(h+i),\ g_i,\ \pi\ } (H, [t_0, \ldots, t_i', \ldots, t_{k-1}])
```

The edge changes slot $`i`$ only, and it keeps the host state (model `guest_step_frame`). A host COMM changes $`H`$ and keeps every slot (model `host_step_preserves_slots`). The roster lists each proof once (model `roster_lists_each_proof_once`). EveryTrace keeps each interleaving as a separate trace and uses no sleep set (model `every_trace_multi`). `x!(P)[0]` returns $`[P, S]`$, where $`S`$ is the public configuration after host saturation and slot admission. Each slot operation uses one budget from the limits of its own language.

![A version 4 request resolves its grants, scans the classes of its FLTs, gives each top-level FLT a slot under one grant, and refuses a Data or Latent FLT without exactly one grant and a Pattern FLT without one grant with Match. The search then fires host COMMs and the guest edges of each slot, and each guest edge changes its own slot only.](figures/installed-multi-slot-lookahead.svg)

The diagram source is [PlantUML](figures/installed-multi-slot-lookahead.puml). Blue is the request, and orange is a scan. Green is an accepted slot or an inert FLT, violet is the search and the publication check, and red is a refusal.

**Publication.** At each produce commit, the guard checks each slot handle for `Reduce` and each grant handle for liveness, in one registry snapshot. A grant that only a `Data` FLT uses is also checked.

**Lowering.** A payload that is one direct FLT still lowers to the version 2 root form. Direct FLTs beside host processes lower to `[4, ⟦P⟧, grants, []]`. The distinct selectors of the payload are the grants, and the lowering writes no claim. Rholang substitution sorts the expressions of a `Par` (`ParSortMatcher`). Thus an expression index that the lowering computes can name a different FLT in the subject that the server receives. Each FLT therefore selects its grant by its fingerprint and its category by its root constructor. A subject with two different handles of one language needs a hand-written version 4 request with claims. This rule is a deviation from section 3.2 of design report 25 (`docs/work-logs/f1r3lang-m1-takeover-20261209-25-multi-slot-holes-pathmap-design.md` in the node repository), which made each placeholder a claim. The coordinator accepted it on 2026-12-10, because of the sort order of substitution.

**Theory sorts.** Admission needs the theory sort of each slot category. A theory gets theory sorts as `language/3` or `language/4`. A theory without a projection declares an `oslf` section or a named rewrite block for that, the route of the schema in [schema.rs](../../../mettail-elab/src/schema.rs) (owner ruling of 2026-12-10). A theory with only plain `Equations` and `Rewrites` stays `language/2`, and its rules stay structural. Such a theory has no theory sorts, so lookahead cannot admit its FLTs.

**Limit.** The class scan does not enter an installed root. Thus admission accepts a granted `Data` root that holds an FLT of another language. The provider check of the host values enters the granted root and refuses the foreign FLT inside it. Such a request fails closed in the provider, not at admission.

**Version 3.** Version 3 keeps its envelope `[3, subject, claims]`. It needs exactly one claim for each top-level FLT, in strictly increasing index order. It has no grant, so it refuses an installed root in a host child.

**Continuation.** The continuation law, $`[n]`$ then $`[k]`$ equals $`[n + k]`$, holds up to the renaming of sandbox names (models `reroot_roundtrip` and `continuation_law_multi`). A re-sent state needs no claim when each slot fingerprint has exactly one grant. Otherwise it needs the claims of the state. The renaming of sandbox names is a Rust fact, and the tests of batch C1 check it.

### Grants for latent FLTs

Batch L3 of record 14840 (record 14847) gives the authority of a latent FLT. Owner answer OQ11 (a) keeps grants explicit: a request names each handle that it grants, and a tag never grants authority.

**The grant rule.** The lowering walks the whole payload $`P`$ of `x!(P)[n]` and `x!(P)[*]`, nested receive and `new` bodies included. A run-time selector of a latent FLT that a binder outside $`P`$ binds becomes a version 4 grant. A selector that a binder of $`P`$ binds gets no grant. Its activation aborts unless the caller supplies the handle with `using` (record 14839) or with a raw version 4 request.

The lowering finds the binder of a selector with de Bruijn indexes. Let $`w_s`$ be the number of binders in scope at the lookahead site, and let $`w`$ be that number at the latent FLT. The payload adds the $`w - w_s`$ innermost binders, which have the indexes below $`w - w_s`$. So a selector with the index $`i`$ is bound outside the payload exactly when this holds:

```math
i \geq w - w_s
```

The grant is the selector, lowered in the environment of the site. A binder of the payload that shadows an outer binder gives the selector an index below $`w - w_s`$, so that selector gets no grant. The lowering keeps each grant once, in the order of first use.

**Request forms.** A payload with top-level FLTs gives a version 4 request. Its grants are the selectors of these FLTs (batch S1), then the latent grants. A payload with latent grants only gives a version 4 request with grants, no claim and no slot. Every other payload gives the version 2 request with no claim, as before.

**Admission.** A version 2 claim on a `Latent` occurrence keeps the occurrence inert, and its owner joins the activation grants of the request. A version 4 grant keeps a `Latent` root inert when it is the one grant of the language of the root. A `Pattern` root is never a slot or a claim. It is inert when exactly one grant has its language and that grant gives `Match` (owner answer OQ14 (a)). A version 2 request has grants only from its claims on `Latent` occurrences.

**Grant set.** Admission normalizes the grants once into one grant set (`GrantSet` in [server.rs](../../../rholang-runtime/src/speculation/server.rs)). The set is sorted by the fingerprint of the language of each grant, and it holds no two equal handles. So the index of a grant does not depend on the order of the request, and it stays stable across a continuation. Admission, the pattern check of the provider and the publication of a configuration select a grant only through `GrantSet::select`, the rule `select_grant` of the model.

**Routing.** A request with a grant and no slot runs through the installed provider. With no slot, the whole subject is the host program, and the provider checks each published configuration as for a composite state. The refusal matrix row "Activation without exactly one grant" holds the authority rule of an activation. Batch L2 builds activation.

The tests are `lowering_grants_latent_selector`, `inner_selector_gets_no_grant` and `v2_latent_claim_is_inert` in [server.rs](../../../rholang-runtime/src/speculation/server.rs), and `grant_only_request_uses_provider` in [service.rs](../../../rholang-runtime/src/speculation/service.rs). The node test `public_lookahead_keeps_a_claimed_latent_flt_inert` sends a claimed latent FLT through the public route.

### Occurrence paths and classes

The occurrence scan finds the installed FLTs of a subject before admission. It is `scan_installed_occurrences` in [occurrences.rs](../../../rholang-runtime/src/speculation/occurrences.rs). The Rocq model [LookaheadOccurrencePaths.v](../../../formal/rocq/runtime_grammar/theories/LookaheadOccurrencePaths.v) (M0a) specifies the scan. The property map [LookaheadOccurrencePaths.json](../../../formal/rocq/runtime_grammar/property-maps/LookaheadOccurrencePaths.json) maps 33 of its results to the Rust tests that carry them. These are its 20 theorems, its 5 corollaries and 8 of its lemmas.

| Term | Meaning |
|---|---|
| installed root | An exact list `Par` whose head is a reflected tag with an installed fingerprint: `mettail-grammar-core-v1:` and 64 lowercase hexadecimal digits. |
| child path | A list of child indices $`p = [i_1, \ldots, i_k]`$. The index $`i_j`$ counts the children of the term at depth $`j - 1`$, from zero. The subject has the empty path $`[\,]`$. |
| visited position | A position that the scan reaches. The scan does not go into an installed root, so the positions inside a reported root are not visited. |
| maximal root | An installed root at a visited position. |
| root slot | A reflected list expression of a composite root `Par`. Its locator is `["expr", i]`, the locator of a version 3 claim. |
| synthesized child | The one-expression `Par` that holds a reflected list of a composite `Par` below the root. No node of the subject is this `Par`. |
| roster | The root slots in index order, then the maximal roots in path order. |
| occurrence class | `TopLevel`, `Latent`, `Pattern` or `Data`. The innermost field that holds the occurrence sets the class. |

**Child order.** The scan numbers the children of a `Par` in this order. A missing optional field uses no index. Unforgeable names, `cost_signed_terms` and `cost_stacks` give no child.

| Order | Field | Children |
|---|---|---|
| 1 | sends | The channel, then each datum. |
| 2 | receives | For each bind, the patterns and then the source. Then the body and the condition. |
| 3 | news | The body, then the injections in key order. |
| 4 | expressions | The operands of an operator. The target and then the pattern of a `matches` expression. The target and then the arguments of a method. The items of a list, a tuple or a set. The key and then the value of each map pair. The entries of a PathMap. The entries and then the cursor elements of a zipper. One synthesized child for each reflected list of a composite `Par`. |
| 5 | matches | The target, then the pattern, the body and the guard of each case. |
| 6 | bundles | The body. |
| 7 | connectives | The operands. |
| 8 | conditionals | The condition, then the two branches. |

An exact list is a `Par` that is one list expression and nothing else. An exact list gives its items, also when the head of the list is a reflected tag. Thus a lookup through an installed root keeps the paths of the earlier scanner. At the subject root, a reflected list of a composite `Par` gives no child. The roster records its root slot instead.

**PathMaps and zippers.** A PathMap gives its entries in trie order, the lexicographic order of the encoded keys. Each entry gives its decoded key, and in map mode its value after the key. A zipper gives the entries of its PathMap, then one child for each element of its cursor. The scan reads each trie through a read zipper and decodes one key at a time. It charges the key length to the request budget before it decodes the key. It does not copy the trie into a list. The decoded keys and cursor elements stay in an arena that the caller owns, so the roster refers to them without a copy.

The scan decodes the elements of a cursor in four steps:

1. Read the cursor kind with `CursorKind::from_wire`. An unknown kind refuses the scan.
2. Make sure that a Bare cursor has exactly one segment.
3. Make sure that each segment is exactly one complete codec segment (`segment_extent`).
4. Decode $`\mathit{concat}(\mathit{segments}) \mathbin{+\!\!+} [\mathtt{0x00}]`$, the key of the list of the cursor elements, and take its elements.

The scan charges the bytes of step 4 to the request budget before step 3. Step 4 gives the elements of the cursor and not the entry that the cursor addresses. A Bare cursor that names $`q`$ gives the one element $`q`$.

![The occurrence scan visits the children of each level in order. It decodes each PathMap key when it reaches the key, and each cursor once. It reports each installed root with its path and class. A malformed key, a malformed cursor or an exhausted budget refuses the whole scan.](figures/installed-occurrence-scan.svg)

The diagram source is [PlantUML](figures/installed-occurrence-scan.puml). Blue is structure, orange is a decode, violet is a synthesized child, green is output, red is a refusal, and gray is a budget charge.

**Example.** The subject below sends a map PathMap $`M`$ and a zipper $`Z`$ on the channel `"c"`. $`A`$, $`B`$, $`K`$ and $`L`$ are installed roots. The keys `"a"` and `"b"` come in trie order, and each value follows its key. The zipper gives its one entry $`K`$, then its cursor element $`L`$. The roster holds the paths $`[1, 1] <_{\mathrm{lex}} [1, 3] <_{\mathrm{lex}} [2, 0] <_{\mathrm{lex}} [2, 1]`$, each with class `Data`.

![The child paths of a send that carries a map PathMap and a zipper. The decoded keys are at [1, 0] and [1, 2], and the values A and B are at [1, 1] and [1, 3]. The key K is at [2, 0], and the cursor element L is at [2, 1].](figures/installed-occurrence-paths-example.svg)

The diagram source is [PlantUML](figures/installed-occurrence-paths-example.puml).

**Classes.** The innermost field that holds an occurrence sets its class:

| Class | Fields |
|---|---|
| `TopLevel` | The subject root, or a root slot. |
| `Latent` | A receive body or condition, a `new` body, a match case body or guard, a branch of a conditional. |
| `Pattern` | A receive pattern, a match case pattern, a connective operand, the pattern of an `EMatches` expression. |
| `Data` | Every other field: channels, data, operands, items, map keys and values, PathMap keys and values, cursor elements, `new` injections, bundle bodies, the condition of a conditional, the target of a match. |

A synthesized child keeps the class of its parent. The class does not depend on admission (ruling OQ7).

**Laws.** The locator $`\ell(o)`$ of an occurrence $`o`$ is a root slot $`\mathtt{expr}(i)`$ or a child path. Let $`p_1, \ldots, p_n`$ be the child paths of the roster in order. Let $`<_{\mathrm{lex}}`$ be the lexicographic order on index lists, and let $`p \sqsubseteq q`$ mean that $`p`$ is a prefix of $`q`$. Let $`s`$ be the subject, and let $`\mathit{lookup}`$ be `term_at_path`. For each occurrence $`o`$ of the roster, M0a proves these laws:

```math
\begin{aligned}
&\text{strict order:} && p_1 <_{\mathrm{lex}} p_2 <_{\mathrm{lex}} \cdots <_{\mathrm{lex}} p_n \\
&\text{no prefix:} && i \neq j \implies p_i \not\sqsubseteq p_j \\
&\text{class:} && \mathit{class}(o) = \mathsf{TopLevel} \iff \ell(o) = [\,] \lor \exists i.\ \ell(o) = \mathtt{expr}(i) \\
&\text{lookup:} && \ell(o) = p \implies \mathit{lookup}(s, p) = \mathit{term}(o)
\end{aligned}
```

The model alone does not prove that the Rust code keeps these laws. The Rust tests check that, and the property map names them. The scan also checks the order and prefix laws with a debug assertion on each roster.

A lookup uses the root rule at the first level only. It expands each level completely before it selects an index, so a malformed input anywhere in a visited level refuses the lookup.

**Occurrence terms.** Each reported occurrence holds an `OccurrenceTerm` and not a copy of a `Par`. The term is a borrowed `Par` of the subject or of the arena. For a synthesized child, the term is the borrowed reflected list expression with its items. No node of the subject is the `Par` of a synthesized child, so the scan does not build it. A lookup with `term_at_path` gives a `Cow<Par>`. It borrows a node of the subject or of the arena. It builds the one-expression `Par` of a synthesized child only when the path selects that child. It charges that copy to the request budget before it makes the copy.

**Refusals.** The scan refuses as a whole, and returns no partial roster, when the request budget runs out or when it visits one of these inputs:

- a key that does not decode
- an unknown cursor kind
- a Bare cursor without exactly one segment
- a segment that is not one complete segment
- cursor segments that do not decode as one path

A subject whose keys and cursors the runtime encoder wrote scans with no codec error. The model bounds the scan with structural fuel and proves that enough fuel gives a stable result. The runtime uses the existing `ReflectedCodecBudget` of the request instead.

**Admission by class.** Admission uses the roster as follows:

- Version 1 refuses a subject with any occurrence.
- Version 2 needs exactly one claim for each reported path, and it refuses a root slot. The class of the occurrence at the path selects the result of the claim, as the [refusal matrix](#refusal-matrix) gives. A `Data` or `Latent` claim keeps its occurrence inert, a root claim makes a slot, and a `Pattern` claim is refused. A `Pattern` occurrence needs no claim: exactly one activation grant with `Match` must have its language. A claim can also name a native literal root, which has no tag for the scan to find. Such a claim is a slot claim.
- Version 3 names each root slot with one claim, in strictly increasing index order. It refuses an installed root hidden in a host child, also in a PathMap or a zipper.
- Version 4 makes each root slot a slot under one grant. It admits a `Data` or a `Latent` root under the one grant of its language. It admits a `Pattern` root under that grant when the grant gives `Match` ([Multi-slot lookahead and version 4 grants](#multi-slot-lookahead-and-version-4-grants)).
- The clone preflight of a version 3 guest walks the guest items with the same walk. It enters each nested installed root as guest syntax: an exact list and a composite `Par` with a reflected list alike. A tag inside a guest is not an owner claim. Admission then checks the guest term with its installed owner (`admit_binding`).
- Under version 1 and version 2, a host-only subject with PathMaps or zippers has an empty roster and passes.
- The provider accepts one closed root binding, closed top-level bindings in expression order, or grants with no slot. Admission keeps each inert occurrence out of the slot list, so an inert occurrence never reaches the provider as a slot.

The scan does not visit `cost_signed_terms` or `cost_stacks`, so an FLT in a cost-signed body is not in the roster. These fields carry the `CostSig` and `CostStack` syntax of the old base. The replacement of the base drops that syntax, so the scan does not cover it. This follows owner decision D11 of 2026-12-09 and rule 12 of the takeover plan.

The provider checks each host value of a composite state with the same walk before reification. That check refuses a hidden installed root. It enters a root of a granted language as host data in a datum, a channel, a guard or a body. Under version 4, a granted language is a language that exactly one grant has. Under version 2, it is the language of a `Data` or `Latent` claim. In a pattern, it enters only a root of a language whose one grant gives `Match`. It also counts the levels of decoded keys and cursor elements toward its depth limit of 64 (`COMPOSITE_REIFICATION_DEPTH`). This count is conservative, because protobuf writes a PathMap trie as bytes. The limit is older than the scan, and the scan itself adds no depth limit. The limit is a current difference from [section 6 of the PathMap trie contract](../exploring/SPEC-pathmap-trie-transfer.md#6-stack-safe-traversal-contract), which forbids traversal-depth caps.

## Authority and effects

A constructor-head fingerprint identifies a language; it does not grant permission. The versioned internal lookahead request must carry or resolve an opaque installed-language handle for each active FLT, including native-literal roots that have no constructor head. Direct lexical FLTs derive that binding from their existing selector during checked construction. Received or composite FLTs require an explicit, authorized binding; absent, ambiguous, mismatched, forged, revoked, or cross-language ownership refuses before execution or publication.

Resolve handles through the existing installed-language table. Check `Reduce` for each guest transition and `Observe` for requested observations; require `Construct`, `ReflectAst`, or bridge rights only for operations that actually use them. An inert occurrence makes no transition, so its owner needs no right, only a live entry in the table. Recheck the live authority and revocation epoch at publication. The speculative sandbox receives admitted immutable images and pure transition primitives, not authority to install modules, publish to the host RSpace, call external services, or commit effects. Host phlogiston, kernel logical work, conversion work, and delivery work must all be accounted for on success and refusal. Unsupported effects fail closed.

Process holes use the existing typed structural fill and pattern machinery. For a composite term, each active child dispatches under its own handle; cross-owner substitution or projection requires the declared checked morphism. Neither the Rholang parser nor the guest parser re-enters source text after the FLT has been prepared.

## Reduction, observation, and lookahead

These are distinct interfaces over one authored theory:

- `Reduce` denotes the authorized one-step GSLT transition relation and its receipts. A bounded-normalization request repeatedly uses that same relation.
- `Observe` denotes an authorized, admitted context or projection over a state or complete relation result. It does not introduce another rewrite relation.
- Lookahead explores the possible transitions and publishes their trace-indexed states and observations. It must not invoke whole normalization as one opaque host COMM, because that erases `[n]` depth and nondeterministic branches.

Consequently, the standard Theory/Module `Terms`, `Equations`, and `Rewrites` remain the authoritative language definition. Mandatory duplicate `Actions`/`Observations` DDL tables are not justified. The current named `SemanticOperation::Reduce(name)` and `Observe(name)` selectors are an action-centric implementation seam; replace the mandatory path with a checked relation/query selection over the authored rewrites and caller-specified observation policy. Named actions or observations may remain optional interfaces when a theory genuinely declares a specialized operation. The OSLF `Reduce` and `Observe` rights and judgments themselves remain necessary.

## Ordered implementation gates

1. **Formal contract before core edits.** Extend the existing semantic-normalization and lookahead trace models with complete, canonically ordered one-step occurrences; owner/sort preservation; zero-step, truncation, and exhaustion laws; no partial publication; and a refinement from mixed edges to the existing Rholang-only explorer. Include a counterexample with two distinct rules producing the same term.
2. **Checked step roster.** Lift the semantic kernel's existing rewrite matcher and executor into a resource-checked public one-step API returning all individual successor occurrences, receipts, consumed work, and complete no-successor evidence. Keep the existing whole-normalization API; test their relation rather than reimplementing either algorithm.
3. **Handle-bound guest context.** Preserve installed selectors/handles across FLT construction and the internal lookahead request ABI. Validate native-literal roots, composite children, typed holes, and morphisms through the existing language table. A tag is never treated as a capability. The occurrence scan gives the complete roster of each subject, also inside PathMaps and zippers, and each admission rule starts from that roster. The class of each occurrence selects the result of its claim ([Refusal matrix](#refusal-matrix)).
4. **Explorer transition seam.** Extend the existing sandbox/explorer to enumerate and fire both RSpace and guest edges from exact snapshots. Preserve the existing BFS, deterministic replay, trace delivery, cancellation, and bounded funding. Do not wrap whole guest normalization in a single system-process call.
5. **FIPS public wire and bound.** Deliver success and failure PathMaps on the reply channel. Under owner ruling Q2-FIPS (2026-12-09), `success` holds every branch that finished before the bound and every branch still running at it, and the last state of each trace is the continuation of that trace; there is no third public collection. Verify the same-RSpace name constraint. The approved bound is an unsigned 64-bit integer. The source lowerer and shared scalar codec support the complete range. Preserve canonical encoding and checked resource refusal at the unsigned boundaries. Keep bare-result convenience on a distinct opt-in API if needed; it cannot silently replace the approved wire.
6. **Public node composition.** Install the engine definitions with the same language runtime in F1R3Lang, validate the combined system processes, and bind the engine to the actual evaluation runtime budget immediately after runtime construction. Mirror the setup in the public-route test factory. Scope any consensus/replay claim to routes actually verified.
7. **Acceptance and documentation.** Exercise `[0]`, `[1]`, and `[*]` through the public node with an inline Regex theory and FLTs: deterministic and two-branch rewrites; equal-target/different-proof traces; literal roots; typed and nested holes; mixed host/guest processes; received FLTs; no-match, exhaustion, revocation, forged handles/tags, and cross-language refusal. Query the returned PathMaps. Differentially compare one-step traces with the existing whole normalizer and the macro prototype on their common subset. Run deep-term stack-safety, deterministic replay, and budget/property tests. Update the two FIPS and user-facing contract only after verified behavior matches the examples.

The critical path is gates 1, 2 and 3, then 4, then 6 and 7. The public wire work in gate 5 can proceed independently after gate 1. Parser and semantic-image build optimizations do not block these gates.

## Acceptance boundary

The integration is not complete merely because the lookahead syntax parses, the static Lambda prototype runs, or a single installed Regex term normalizes. Completion requires a public F1R3Lang evaluation that installs the Regex theory from source, explores every authorized branch of an FLT with the approved lookahead suffix, returns queryable PathMaps and full receipts, and passes the authority, resource, ambiguity, and replay tests above. Until then, reports must distinguish the existing prototype from dynamic-GSLT lookahead.
