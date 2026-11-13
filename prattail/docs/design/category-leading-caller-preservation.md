# Preserving callers in category-leading WPDA rules

The weighted pushdown automaton (WPDA) uses a grammar rule's first category-valued operand to choose a prefix transition. That operand can be requested at a category-entry seed or inside another rule's live continuation. These are different stack situations even when the same token and production are selected.

![The caller-preserving category-leading path](category-leading-caller-preservation.svg)

Let `CE(C)` mean a category-entry frame for category `C`, `R(r,1)` the real continuation of rule `r` after its first operand, `K` any live caller frame, and `S` the remaining stack. A category entry is itself a live Pratt continuation: after one leading rule closes, it may need to recognize a lower-precedence infix operator. The original replacement route discarded it:

```math
\mathrm{CE}(C)\cdot S
\longrightarrow
\mathrm{CE}(A)\cdot R(r,1)\cdot S.
```

At every present caller, including `CE(C)`, replacement would discard `K`. The preserving route uses two existing push operations:

```math
K\cdot S
\xrightarrow{\;w_r\;}
R(r,1)\cdot K\cdot S
\xrightarrow{\;1\;}
\mathrm{CE}(A)\cdot R(r,1)\cdot K\cdot S.
```

Here `A` is the source category, `w_r` is the authored rule weight, and `1` is the semiring identity. Neither transition consumes a token. The child's Pratt floor is the floor admitted by the original dispatch policy: generated grammars retain their existing zero-floor behavior, while installed grammars retain the checked explicit floor. The existing `RuleAt(1)` continuation resumes the rule after its child returns; the preserved `CE(C)` can then continue the Pratt loop. A fabricated `RuleAt(0)` cannot stage this call: the walker treats that slot as a receiver-scope reset.

The transition is a small continuation protocol. In the pseudocode, `top` is the current graph-structured-stack (GSS) frame, `r` is the selected production, and `floor` has already passed the existing admission check:

```text
leading_entry(top, r, source, floor, position):
    if top is absent:
        replace top with RuleAt(r, 1) and push CategoryEntry(source)
    else:
        fork-push RuleAt(r, 1) with authored weight of r
        enter EnterLeadingChild(source, floor)
        push CategoryEntry(source) with unit weight
    dispatch Prefix(source, floor, position)
```

The implementation is deliberately a shared transition, not a Regex-specific recognizer. `prefix::leading_category_branch_with_weight` preserves any present frame. Generated singleton/fork emission, owned singleton/fork routing, and both lexical-alternative branches call it. If a root/recovery call has no top frame, it retains the prior direct action shape; that fallback is not treated as a live caller. The preserving branch uses the walker's weighted `ForkActionKind::Push`, whose canonical-GLL path carries the rule factor into the shared packed parse forest. `prefix::enter_leading_child` then issues the unit-weight `WpdaStepAction::Push`. The walker gives the intermediate state an identity containing source category and floor; recovery rebases no embedded position because the state contains none. Both steps use the existing iterative GSS/SPPF descent and resource checks.

The local Rocq model, [`LeadingCategoryContinuation.v`](../../../formal/rocq/prattail_wpda_runtime/theories/LeadingCategoryContinuation.v), proves stack restoration for arbitrary callers, the category-entry continuation counterexample to the old route, receiver and boundary behavior, unchanged position, ordered single occurrence of the authored weight, and preservation of each enumerated predecessor. The existing [`OwnedExplicitPrattLevels.v`](../../../formal/rocq/runtime_grammar/theories/OwnedExplicitPrattLevels.v) proves the installed binding-power representation and admission law; this transition consumes its checked floor rather than deriving a second precedence rule. The caller-preservation lemmas are kernel-checked but do not by themselves verify Rust, first-parent GSS summaries, SPPF packing, recovery replay, or resource exhaustion. Exact-family generated/owned parity and installed-parser tests are separate executable obligations; accepting one parse alone is insufficient.

The ranked Regex witnesses are `a|aa`, whose intended tree is `PAlt(a, PConcat(a,a))`, and `aa|a`, whose intended tree is `PAlt(PConcat(a,a),a)`. The old `ReplaceAndPush` at the right operand of `PAlt` overwrote a `Return`; at the root of `aa|a` it overwrote the category entry before the trailing `|` could be considered. The same transition family must also retain `a|ab` and all previously valid generated readings, including their weights. A result cap or successful best parse is not evidence of that property.


## Consumer routing and checks

Tasks #12015 and #12016 retain the existing generated and owned routing.
No production change is required for these tasks.
A live category-entry frame remains a caller.
Only an absent frame permits replacement.

| Consumer | Existing route | Floor policy |
|---|---|---|
| Generated singleton | `emit_unified_arm` calls `singleton_leading_category_with_floor` | Zero |
| Generated fork | `emit_unified_arm` calls `push_leading_category_with_floor` | Zero |
| Generated lexical dispatch | `forks.rs` passes the actual top to `lexical_fork::prefix` | Zero |
| Shared lexical primary and secondary | `leading_category_branch_with_weight` retains each distinct rule/source pair | Caller-supplied floor |
| Owned ordinary singleton and fork | `prefix_route` and `push_ordinary_prefix_branch` call the shared helpers | `leading_floor` |
| Owned structural overlap and holes | Existing structural routes call `push_leading_category_with_floor` | `leading_floor` |
| Both child-entry states | `enter_leading_child` pushes the category goal | Admitted child floor |

The compatibility wrappers supply zero floor and an absent top.
The existing wrapper properties retain that contract.

The generated property checks actual emitter output for arbitrary category and rule identifiers.
It checks singleton and fork arguments, including the actual top and zero floor.
The lexical property runs the shared implementation with primary-only, secondary-only, mixed, duplicate, and refused rule rows.
It checks all nine frame kinds and the absent-frame case.
Distinct rules remain distinct, even when they share a source category.
Repeated rule/source pairs produce one call.
The call has one authored weight and no lexical alternative stamp.
A sole primary reading permits normal dispatch.
A sole secondary reading remains an explicit branch.

The integration property uses the existing native fixture captured by `language!`.
It derives the owned engine from that exact captured grammar and its original occurrence roster.
It compares complete generated and owned step actions for the common zero-floor profile.
It also checks the selected continuation, child category, saved floor, unchanged position, and unit second push.
The owned precedence profile uses source powers 10, 20, and 30.
Its checks cover caller floors below, at, and above the actual concatenation entry.
An above-entry refusal removes concatenation while retaining unrelated alternatives.
Generated and owned profiles with different floor policies are not compared for equality.

The native fixture supplies complete fork profiles.
Singleton coverage combines emitter checks with the existing shared transition properties.
Raw frame-kind inputs test the step boundary.
They do not establish that every marker configuration is reachable.
The existing walker properties supply reachable caller-restoration evidence.
Primary-only token controls exercise ordinary dispatch without executing semantic actions at different source coordinates.
The complete lexical-session tests remain separate integration controls.
Existing structural-hole tests retain the installed template-route coverage.

The [generated map](../../../formal/rocq/prattail_wpda_runtime/property-maps/GeneratedLeadingRoutes.json) and
[owned map](../../../formal/rocq/prattail_wpda_runtime/property-maps/OwnedLeadingRoutes.json) retain separate task evidence.
Both reuse the complete leading-call invariant map and its passing walker results.
The [batch evidence](../../../formal/rocq/prattail_wpda_runtime/evidence/20261113-leading-routes-r1) retains commands, source hashes, and results.
Run `scripts/verify-leading-route-batch.py --stage build`, then use `--stage tests` in the same resource scope.
The scope requires 6 GiB memory, zero swap, one Cargo job, and disk-backed temporary storage.

The routing batch passed nine scoped checks, including three properties with 128 cases each.
The complete owned-engine integration harness passed seven tests in 16.975 seconds.
The test runner retains the shared build executables and their hashes.
It runs each harness from its package directory without another Cargo build.
That route-test increment did not change production code.

## Complete regression families

Task #8539 uses source-derived families to check the complete parser results.
Agreement between two engines remains an additional check.

The native fixture admits variables.
Lexical selection retains the longest match for each token kind.
A two-letter identifier survives beside the first one-letter scalar.
A shorter identifier prefix does not survive.
The exact semantic key combines a direct variable and its transparent projection into one class.

The native inputs `a|aa` and `a|ab` each have ten expected classes.
The native input `aa|a` has six expected classes.
Let `V` denote a variable and `L` denote a literal projection.
The classes include whole identifiers and the operator nestings admitted by the existing Pratt policy.
For `aa|a`, concatenation opens its second operand at floor zero.
The admitted alternation operator consumes the suffix before concatenation returns.
Thus `Alt(Concat(L(a), V(a)), V(a))` and its three literal variants are excluded.

The [reviewed constructor table](../../../formal/rocq/prattail_wpda_runtime/evidence/20261113-leading-gate-r1/oracle-correction-review.txt) records the exact six classes and the source policy.
The existing [return law](../../../formal/rocq/prattail_wpda_runtime/theories/LexicalInfixReturn.v) proves that an admitted primary operator prevents this early return.
Projection counts zero through three have multiplicities 1, 3, 4, and 2 for the ten-class inputs.
For `aa|a`, those multiplicities are 1, 2, 2, and 1.
The expected weights use the existing semiring multiplication and the declared projection cost.

Complete extraction multiplies semantic-child factors before local packing factors.
The nullable and cyclic checks retain this order, including full provenance coordinates.
The repaired-child check also retains leading-carrier then repair-marker order on the structural spine.
The existing `kbest_ambiguous_intermediate_spine_fragment_entries` check establishes the relevant extraction order.
The local leading-call proof establishes factor insertion and does not establish complete extraction order.

The ranked primary DDL fixture admits no variables.
Its declared precedence permits one tree per input.
Alternation contains concatenation in each tree.
The assertions check the complete value, syntax, weight, nested spans, and constructor arities.

Eight collection-opener inputs also have independent complete constructor families.
These checks reject extra constructors as well as missing constructors.

The [regression map](../../../formal/rocq/prattail_wpda_runtime/property-maps/LeadingCallRegressionGate.json) connects each requirement to its passing executable checks.
The [complete result](../../../formal/rocq/prattail_wpda_runtime/evidence/20261113-leading-gate-r1/result.json) retains the four batch results and their exact report hashes.

The DDL retry requests a 12 GiB memory cap after the recorded 6 GiB and 8 GiB builds exhausted their cgroup limits.
Other regression shards retain the 6 GiB cap.
All shards use zero swap and one Cargo job.
The runner checks the live cgroup limit against `--memory-gib` and retains the policy in each attempt receipt.

The DDL batch also compiles the existing Rholang grouped-send controls for the opener tasks.
These controls use the same Rholang features and require no walker-trace feature.
Cargo also builds the languages library harness because both packages select `--lib`.
The executable manifest records that harness without selecting unrelated tests from it.


## Recovery marker weights

A recovery marker records an insert, substitution, skip, swap, or sequence operation.
The parser stores its weight in a packing that reaches result extraction.
Previously, an empty prefix passed the marker through the ordinary binary fold.
That fold returns its first child directly, so it did not store the repair factor.
The retained leading-call test exposed a weight of `0.375` where the complete factors require `0.875`.

The repair changes only marker attachment in `try_cgll_pure_reseed_repair`.
An empty prefix uses the existing `try_cgll_pure_weight_carrier` helper.
A nonempty prefix retains the existing binary fold.
Both paths retain the same marker and its payload.
The wrapper uses the existing reserved slot namespace and fallible forest admission.

| Prefix | Marker weight | Attachment |
|---|---|---|
| Empty | Unit with empty rank | Original marker |
| Empty | Nonunit | Existing unary weighted wrapper |
| Nonempty | Any | Existing binary prefix-and-marker packing |

Weighted flattening visits each packing before its children.
The binary attachment therefore contributes the repair factor before the prefix factors.
The model retains that order without assuming commutative multiplication.
For collection-close recovery, the marker weight remains unit.
The existing pop receives the repair weight exactly once, including a unit-weight pop request.

[RecoveryMarkerAttachment.v](../../../formal/rocq/prattail_wpda_runtime/theories/RecoveryMarkerAttachment.v) checks these local branches before the Rust change.
Its factor words track nonunit factor occurrences.
The model does not establish new algebraic laws for weight provenance metadata.
Its refusal law preserves the attachment error and prevents descriptor resumption.
It makes no rollback claim for diagnostic logs or admitted forest nodes.
Existing extraction and forest proofs retain their original scope.

The [property map](../../../formal/rocq/prattail_wpda_runtime/property-maps/RecoveryMarkerAttachment.json) assigns every local theorem to an implementation property.
The properties vary weight provenance, marker text, prefix presence, and unit weights.
They exercise all five non-pop repair families and actual collection-close recovery.
Forest limits separately refuse marker, wrapper, and packing allocation before the exact-capacity success case.
The original full-family assertion retains its independent expected weight.
All recovery properties and the corrected collection control passed in the 74-check focused batch.


## Recovery event references

The parser stores each recovery event in its existing round log.
The reserved marker serial is the log length immediately before that event is appended.
The marker therefore identifies the complete event within the current parse.
Later appends preserve that association, including multiple repairs at the same source position.
Reset clears the round log and its parse-local associations.

Root diagnostics use the existing marker traversal and retrieve each event by serial.
They retain action kind, source position, cost bits, token kind, text, and alternative index.
This preserves custom token kinds and swap or composite events without decoding an incomplete marker payload.
Events retain the existing stable source-position sort.
The change does not alter forest traversal, deduplication, or election policy.

The early input-coverage fence tests marker presence only.
Event reconstruction occurs inside the existing atomic realization boundary.
A malformed serial or missing event records `ReconstructionFailure::MissingLeafValue` at that marker.
The decoder returns no event prefix, and the public boundary returns `RealizationFailed` instead of provisional terms.
The existing total-failure path still drains attempted events into failure diagnostics.

[RecoveryEventIndex.v](../../../formal/rocq/prattail_wpda_runtime/theories/RecoveryEventIndex.v) establishes exact lookup, append stability, distinct consecutive serials, and reset behavior.
The proof compiler and independent kernel checker passed before the Rust change.
The [property map](../../../formal/rocq/prattail_wpda_runtime/property-maps/RecoveryEventIndex.json) connects all four laws to implementation checks.
Existing `RealizationFailureBoundary` laws supply first-failure retention and atomic publication.
No new publication mechanism is required.

Properties vary event fields and token kinds across all five non-pop repair families.
Repeated same-position repairs test serial uniqueness and preservation of earlier events.
Malformed-reference controls exercise public full resolution and the binarized prefix path, with valid controls for both.
The earlier `Accepted`-state prefix helper remains outside this diagnostic change and its test claims.

The completed gate records 1,159 passing checks across 173 selections.
The shared classifier repair also retains structural identifier routes through same-category rules.
The [identifier property map](../../../formal/rocq/prattail_wpda_runtime/property-maps/StructuralIdentifierRoutes.json) records the checked model and implementation properties.

| Batch | Passing checks | Selections |
|---|---:|---:|
| Focused caller, recovery, classifier, and owned parity checks | 87 | 32 |
| Other generated languages and integration hosts | 637 | 122 |
| Dovetail hosts | 49 | 9 |
| Primary DDL, generated Rholang, and runtime controls | 386 | 10 |

The [complete result](../../../formal/rocq/prattail_wpda_runtime/evidence/20261113-leading-gate-r1/result.json) links every batch result and records matching implementation source hashes.
The DDL batch includes the existing full installed Regex metadata check needed by task #12013.
This parser gate does not claim public-node execution or completion of the separate Regex operations.
Final campaign completion audits remain separate.
