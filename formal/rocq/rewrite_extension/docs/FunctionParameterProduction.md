# Function-parameter construction

Task #13976 connects ordinary function parameters to the existing parser construction actions.
Task #13975 supplies their physical carrier emission.
A physical category identifies the generated Rust term carrier.
The complete source type separately identifies the semantic function type.

For example, a field with type `[Name -> Proc]` uses an existing `Proc` parse and term action.
Its semantic type remains `Name -> Proc`.
An authored `^x.body` parameter retains its binder and Scope construction.

## Source and construction

| Source | Parser observation | Existing construction |
| --- | --- | --- |
| Ordinary function | Selected category child | Term action |
| Nested function | Terminal result category child | Term action |
| Supported flat function collection | Collection of selected category children | Collection drain |
| Optional function | Existing Optional group around its category child | Optional term action |
| Authored abstraction with a function body | Original binder and selected body category | Scope action |
| Refined function or collection | Original refinement and transparent value observation | Same term or collection action |

The AST type helper follows Arrow codomains and Refined bases.
It retains the original type handle and refuses structural containers as unnamed function carriers.
The macro carrier validator still checks each nested function against the actual generated higher-order pair roster.
The parser reader does not grant missing pairs or create categories.

The shared context converter emits each ordinary function occurrence as a nonterminal.
It does not add a binder or binding entry for that occurrence.
The existing Optional frame traversal preserves declaration order and occurrence charging.
Admission failure still discards the private output buffer.

The shared binder classifier registers the selected category through its existing Simple or Collection parameter kind.
Its syntax traversal determines action order.
The field-layout check compares those actions with the generated enum fields.
Token captures retain their original positions.
Semantic parameter order remains separate from storage order.

Sole collection rules use the existing collection classifier.
They do not pass through the binder classifier.
Both classifiers consume the same category observation.
Macro map admission observes both original children and requires equal physical categories.
Canonical maps retain separate key and value categories.

Canonical lowering resolves the selected category through the existing category table.
An ordinary function no longer creates an identifier capture.
Missing categories fail lowering.
Authored capture retains both Arrow children, and constructor signatures retain all Function layers.
Existing nonfunction collection and binder-body lowering remains unchanged.
Function-bearing children must satisfy the physical carrier rule.

## Refined source retention

The owned authored store now retains a Refined type with three fields:

- The original variable name.
- The original base type reference.
- The exact predicate string.

Reference visitation checks the Name reference before the Type reference.
Capture remaps those two references in the same order.
The existing checked store rejects invalid, forward, or incorrectly typed references.
The raw binder observation remains `Other(original)`.
The separate value-root query follows the retained base reference.
This query does not erase the refinement payload.

The new enum variant follows all existing variants.
Existing variants retain their wire indices and payload layouts.
New Refined values require a reader that supports the appended variant.
Canonical schema authoring does not currently expose a Refined constructor.
This change does not introduce one.

## Formal boundary

[RewriteFunctionParameterProduction.v](../theories/RewriteFunctionParameterProduction.v) checks the changed producer clauses.
Fourteen declarations passed before the initial Rust changes.
Four additional declarations passed before the Refined store changes.
Compilation, kernel checking, and closed-assumption checks passed.
Existing checked source models supply the carrier walk, parameter traversal, and construction vocabulary.

The reader implementation connects the local model to the source:

- `value_type_root` follows only original Refined base references.
- Collection and map probes retain the original ordered child references.
- `value_category` follows the existing physical carrier walk.
- The macro validator performs pair admission before generated output.
- Canonical category lookup preserves the original complete type.

The model uses the binder collection tags: List 0, Bag 1, Set 2, and Map 3.
The carrier model uses Bag 0, Set 1, List 2, and Map 3.
These numeric encodings are distinct.
The source mapping selects each actual collection constructor explicitly.

The old complete-loop models retain their original vocabulary and behavior claims.
Their old Arrow omission and rejection clauses do not prove the new producer behavior.
The new local producer laws cover those changed clauses.
Likewise, the Refined payload laws cover its added visitation and remap branches.
They do not extend an old whole-capture theorem by assumption.
Actual traversal, validation, and serialization tests exercise the extended Rust store.

This model is not Rust extraction or a proof of complete parser correctness.
It does not establish installed semantic admission or evaluation of stored functions.
Task #13977 owns exact typed readback.
The parent task retains complete graph-valued and primary F1r3lang DDL integration.

## Checks and retained evidence

[The invariant ledger](../contracts/RewriteFunctionParameterProduction.json) maps every new law to implementation and behavior tests.
Properties exercise capture order, Optional fields, repeated occurrences, atomic refusal, collections, map children, complete function signatures, and Refined payloads.
Examples exercise authored scopes, sole collection routing, canonical source retention, missing carriers, and wire indices.
The generated parser fixture parses direct functions, nested functions, and a vector of functions.

Run the focused stages from the repository root:

```sh
python3 scripts/verify-function-parameter-production.py --stage macro
python3 scripts/verify-function-parameter-production.py --stage canonical
python3 scripts/verify-function-parameter-production.py --stage parser
python3 scripts/verify-function-parameter-production.py --stage regressions
```

The runner uses one Cargo job and a disk-backed temporary directory under `target`.
Run the stages in a memory-limited scope when system capacity requires it.
The campaign uses a 6 GiB cap with swap disabled.
Each test stage requires a nonzero passing test count.

[The evidence directory](../evidence/20261110-function-parameter-r1) retains proof receipts, failed attempts, and test results.
Sources, proofs, contracts, and documentation remain outside build directories.

The completed batch has 88 distinct passing tests.
Eight task properties each execute 64 generated cases.
An existing no-publication property supplies additional refusal coverage.
The batch includes the actual generated parser and both parameter producers.
[The validation summary](../evidence/20261110-function-parameter-r1/validation-summary.json) lists the exact commands and retained logs.
