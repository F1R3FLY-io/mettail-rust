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
The production regions of the edited Rust files remain unchanged.
