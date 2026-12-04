# Task 14783: R7 action refusal

The five installed properties fail before payload checks. The first rejected original action is `Many : Expr` in `complete_core`.
The fixture declares `binders(x, body, arrow(Name, Expr))` with syntax `many Sep(x, ",") body`.
The plain binder-list worker requires a literal immediately after `Sep`. The fixture supplies `Param(body)` instead.

The source trace is exact:

1. `synthetic.rs::try_build_per_category_rules` retains user rule order within each category.
2. `authored_action.rs::observe_authored_actions_with_reader` tries binder, collection, atomic, and infix classification in that order.
3. `binder/rule.rs` rejects the `Many` binder-list branch because its next syntax item is not a literal.
4. The collection worker requires a simple collection parameter. `Many` has a multi-abstraction parameter.
5. Atomic classification returns `NonAtomic`. The infix projection retains the parameter as `Other`, which the infix worker rejects.
6. `argument_plan.rs::build_alternative` receives `Unsupported("no original action")` and returns the observed error.

The macro wrapper in `macros/src/gen/runtime/wpda_codegen/binder.rs` calls the same original classifier.
The macro action emitter uses the same branch order. It cannot emit a valid `Many` action for this fixture.
The existing `Many` and `Siblings` fixtures in `macros/tests/support/owned_engine_parity.rs` put a colon after their binder-list separators.

Proposed correction: add `lit(":")` between `binder_syntax(true)` and `body` in this one fixture.
Keep all five properties, 64 cases, assertions, nominal types, and payload variants.
The delimiter has no stored field. The binder and body retain action paths `[0]` and `[1]` and one selected Scope.
Canonical lowering will regenerate the grammar, source references, layout table, and fingerprint together.

`Holder` already supplies a closing literal after its binder-list separator, including the Optional variant.
`Single` uses the original single-binder branch.
`SetHolder` uses the existing open-ended simple-collection branch. Leave it unchanged.

Prior reuse applies without a new theorem:

- `BinderRuleProjection.original_main_classifier_source_correspondence` preserves the original classifier and its refusal branch.
- `AuthoredActionOccurrenceRetention.successful_retention_erases_to_original_descriptor` preserves the selected descriptor.
- `AuthoredActionOccurrenceRetention.full_binder_witness_is_retained_without_projection` preserves the complete binder witness.

The current binder model hash matches the archived 20261105 source/object manifest.
The current retention model hash matches its passed 20261120 compile, assumption, and kernel receipt.
These laws do not prove parser completeness. The corrected fixture must satisfy the unchanged original classifier's input contract.
No production behavior, proof statement, or runtime policy changes.

The failure log remains evidence. Root must approve the fixture correction before the Rust draft.
No Rust edits, builds, probes, or proof runs occurred during this diagnosis.

Focused validation remains the five tests under `installed_flt::complete_stored_tests::`.
