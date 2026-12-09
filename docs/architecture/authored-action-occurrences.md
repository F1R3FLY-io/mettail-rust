# Authored action occurrences

An action occurrence identifies one input at the selected action branch. A category name cannot identify repeated inputs with the same category.

The observation interface runs the existing binder, collection, atomic, and infix classifiers in their original order. It moves the selected descriptor into the observer.
The interface does not run a second classifier. Existing shape callers use the same worker and discard the added observations.

`AuthoredActionContext` keeps the original source rule separate from the normalized rule. The selected payload also retains the production index and source roster index.
These roles can hold the same handle when normalization leaves the rule unchanged.
The reader borrows the synthesis store. Existing context admission checks that its original prefix equals the installed source store.
Thus, original parameter and type handles remain available through the original rule. Normalized handles do not replace those handles.

The full `BinderShape` retains `parameter_actions` and `action_args`. Nested action paths preserve each Optional ancestor.
For example, repeated parameters can have paths `[0, 0]` and `[0, 1]`. The shared category of those parameters does not merge their paths.
Captures retain their original action kind. The observer does not assign captures a semantic argument ordinal.

Other branches retain the coordinates that their existing worker selects:

| Branch | Declaration coordinate | Syntax coordinate | Action coordinate |
| --- | --- | --- | --- |
| Collection | Singleton parameter 0 | Selected separator position 1 or 2 | 0 |
| Atomic projection | Parameter 0 | 0 | 0 |
| Atomic prefix | Parameter 0 | 1 | 0 |
| Legacy literal or variable | No typed parameter | Legacy item 0 | 0 |
| Keyword or nullary literal run | None | Existing terminal sequence | No reduction inputs |
| Binary infix | Parameters 0 and 1 | Positions 0 and 2 | Inputs 0 and 1 |
| Classic mixfix | Existing parameter index | Existing even syntax position | Existing operand index |
| Postfix mixfix parameter | Existing declaration cursor | Existing syntax cursor | Existing action cursor |
| Postfix mixfix token capture | None | Existing syntax cursor | Existing action cursor |

A token capture advances the syntax and action cursors. It does not advance the declaration cursor.
An Ident parameter retains its declaration coordinate and descriptor capture kind. A separator retains its parameter coordinate and descriptor repetition kind.
Incomplete candidates discard their temporary coordinates before classifier fallthrough. The observer receives only a complete selected candidate.

## Admission and publication

Call `try_observe_authored_actions_admitted` with the existing admitted grammar token. The validating entry remains available for callers without that token.

The admission callback runs before reader construction, context validation, classification, or storage allocation. The callback must prepay the complete finite operation.
That payment includes source comparisons, classifier work, and retained output storage. Coordinate capacity includes both selected candidates and failed candidates.
The payment also includes abandoned candidate work and all required string copies.
The later observer callback controls output retention and can report cancellation. It does not pay for coordinate vectors that already exist.

The worker stops at the first observer error. It returns no partial output collection. This behavior does not roll back external callback side effects.
The interface does not promise recovery from physical allocation failure. Existing shape callers disable coordinate retention and allocate no added coordinate vectors.

The following sequence describes the existing worker with the added observations:

1. Admit the complete operation domain.
2. Validate the existing source context once.
3. Run the original classifier chain for each row.
4. Retain coordinates inside the selected candidate.
5. Invoke the observer once for that candidate.
6. Return the complete collection after all observers succeed.

## Proof and behavior checks

[`AuthoredActionOccurrenceRetention.v`](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredActionOccurrenceRetention.v) proves the local retention connection.
Its 12 declarations passed compilation, independent kernel checking, and closed-assumption checks before Rust changes.
The [receipt](../../formal/rocq/prattail_wpda_runtime/evidence/20261120-action-occurrences-r1/proof-before-rust.json) records exact source and object hashes.

The model proves descriptor preservation, exact supplied-coordinate lookup, separate source identities, capture cursor behavior, and refusal without output.
Source correspondence requires the Rust hooks to retain the indices from the existing successful branches. The model does not reprove those classifiers.

The implementation reuses `RewriteActionOccurrenceSelection` for named occurrence and Optional path laws. Its retained November 12 receipt matches the unchanged source.
It also reuses `OwnedActionAdapter` for exact input-position projection and the original reduction composition.
The retained source and object manifest matches that module. Historical task 8514, note 14699, records its checks before implementation.
The later inline-capture receipt alone does not establish a new kernel check for `OwnedActionAdapter`.

The [property map](../../formal/rocq/prattail_wpda_runtime/property-maps/AuthoredActionOccurrences.json) connects the laws to the behavior checks.
Generated cases cover repeated parameters, reordered inputs, Optional ancestry, and captures. Generated cases also cover fixed coordinates, source identities, missing declarations, admission refusal, and cancellation.
These checks do not establish the reduction-to-field association. Task 14547 consumes these observations with the existing source selector and argument laws.

The action provider retains its current implementation and support boundary. A retained descriptor does not add support for an unsupported parser action.

## Installed argument association

The [installed argument plan](../../rholang-runtime/src/installed_flt/argument_plan.rs) connects these observations to semantic constructor arguments.
The plan borrows the prepared parser descriptors from the same immutable installed language.
It uses the original production and authored rule to select the original parameter context.
The existing observer checks the source prefix before it invokes the plan builder.
A normalized rule cannot replace the original typed rule.

The connection preserves five separate coordinates:

| Coordinate | Meaning | Source |
| --- | --- | --- |
| Physical output position | Position of a field in the reflected constructor | `ReductionPlan.fields` |
| Action input index | Input selected by that field | `FieldSource::Input` |
| Action path | Complete path through nested action components | Shared action selector |
| Source field slot | Original parameter occurrence or auxiliary capture | Shared field layout |
| Semantic ordinal | Position of the declared semantic argument | Original parameter identity |

The expected sort comes only from `signature.domain[ordinal]`.
An equal physical category does not establish an equal nominal type.
The type check includes each Function domain, codomain, and multiple flag.
Refined types retain their original handles while the comparison checks their base types.

For example, declare parameters `x` and `y`, then write syntax occurrences `y, x, x`.
Suppose the reduction emits `Input(2), Input(0), Input(1)`.
The mapping is:

| Output position | Input index | Source slot | Semantic ordinal |
| --- | --- | --- | --- |
| 0 | 2 | 2 | 0 |
| 1 | 0 | 0 | 1 |
| 2 | 1 | 1 | 0 |

The existing constructor traversal checks physical children in their declared sorts.
Assembly puts each child at its semantic ordinal.
Both occurrences of `x` must produce the same semantic class.
A disagreement returns an error before a semantic input is published.

Readback uses the same checked ordinals to select semantic children in physical field order.
It restores repeated fields and assembles the original physical width.
The existing traversal keeps one borrowed child cursor at a time.
The [inverse law](../../formal/rocq/rewrite_extension/theories/InstalledArgumentInverse.v) proves this gather operation under the existing argument-association premises.
Its [property map](../../formal/rocq/rewrite_extension/property-maps/InstalledArgumentInverse.json) connects the law to complete-value round-trip checks.

The shared selector preserves Optional paths and separate binder and body components.
The shared shape check compares selected components with the original field layout.
Token and guest captures retain their source kinds without receiving semantic ordinals.
Text, empty-sequence, and unit reduction fields retain their distinct tags and coordinates.

Every typed alternative must have the same complete usable mapping and physical output width.
Equal alternatives retain their separate production, rule, and roster witnesses.
A source-less alternative keeps the existing positional meaning only when the typed mapping equals the complete positional signature.
That alternative retains its actual reduction fields and any available source handles.
A failed typed association never retries the positional path.
Semantic-only constructors retain their original index entries.

Complete ordinary values use the existing constructor, child traversal, and assembly operations.
Plans retain metadata for captures, scopes, and nested carriers whose conversion is not yet available at this boundary.
Such a constructor returns the existing unsupported-carrier error before publication.
Other supported constructors remain usable.
The conversion does not alter the source store or the input `Par`.

The source model distinguishes canonical `Multi` list types from explicit macro `MultiBinder` markers.
Canonical `Multi` checks a list domain.
A `MultiBinder` marker unwraps only in the domain of an explicitly multiple Function.
Both forms retain their original type handles in the shared syntax reader.
Grammar ABI 8 preserves this distinction and refuses earlier ABI payloads through the existing admission check.
The [source-type property map](../../formal/rocq/prattail_wpda_runtime/property-maps/AuthoredMultiTypeProjection.json) records the local laws and reused nominal checks.
Guard-body parameters require the canonical guard sort name and the exact source and image Opaque ABI values.

## Argument plan admission and checks

The installed language retains its argument plans.
The first operation that needs the plans builds them, and each operation borrows the retained plans.
An operation pays the binding index schedule and no part of the plan construction.
The charges and the cancellation polls of an operation are therefore equal for the first use and for each later use.
Backend preparation admits the observation tariff once, at installation, so the one construction has no limit of its own.
A resource refusal of the construction is not retained, and the next use builds again.
Before 2026-12-09 each operation built the plans and paid the whole tariff from its own budget.
The full Regex grammar then needed 23,566,262 logical bytes in each operation against a default allowance of 16,777,216 bytes.

A direct plan construction uses the existing `ReflectedCodecBudget` for cumulative work and logical payload reservations.
The prepared descriptor records retain the original observation tariff.
Each flat action occurrence adds 13 logical bytes for its input, source tag, and two source coordinates.
The selector reserves 32 logical bytes per temporary slot.
These fixed widths do not depend on Rust pointer size or allocator capacity.
Existing parser preparation charges remain unchanged.

Reads, copies, vector reservations, and positional insertion work consume the allowance before their operation.
Cancellation, exhausted allowances, malformed source evidence, and conflicting alternatives return no partial binding index.
Successful temporary reservations are not refunded.

The [join model](../../formal/rocq/rewrite_extension/theories/InstalledArgumentJoin.v) checks the finite source, occurrence, field, and semantic-ordinal connection.
Its 18 laws passed before the runtime implementation.
The [proof receipt](../../formal/rocq/rewrite_extension/evidence/20261120-installed-argument-join-r1/proof-before-rust.json) binds those checks to the model hash.
The model reuses existing field association, source authority, and complete-alternative laws.
It does not prove allocation behavior or complete carrier conversion.

The [invariant map](../../formal/rocq/rewrite_extension/property-maps/InstalledArgumentJoin.json) names the corresponding implementation properties.
The [installed tests](../../rholang-runtime/src/installed_flt/argument_plan_tests.rs) exercise coordinates, source changes, metadata, alternatives, and refusal limits.
The existing source-less and semantic-only controls run in the same test group.

Run the shared installed boundary checks from the repository root:

```sh
cargo test -p rholang-runtime --lib installed_flt:: -- --test-threads=1
```

The [validation index](../design/audits/task-14547-installed-argument-plan/index.json) records 71 passing focused tests and the three local proof receipts.
It retains the earlier failures and the specific reruns that resolved them.
