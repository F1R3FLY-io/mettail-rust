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
