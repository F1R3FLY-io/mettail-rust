# Task 14584: owned action source retention

The owned parser retains source fields beside its existing syntax and evaluated values.
The source reaches the actual `WeightedParse` return.
Task 14586 owns the later public field conversion.

Each source node retains local payloads and references to child source nodes.
A source node does not retain a descendant `OwnedTerm`.
Only an independent leaf or native result stores a complete `DynamicValue`.
Equality, release, and weight calculation use explicit work stacks.

The source owner is the admitted parser image's `core_fingerprint`.
The source also retains category, rule, production, authored rule, and span coordinates.
These coordinates do not replace the grammar owner.

| Boundary | Existing worker | Retained observation |
| --- | --- | --- |
| Source selection | `try_observe_authored_actions_admitted` | Complete binder descriptor before projection |
| Physical field selection | `select_fields_in` and `try_field_shapes_agree_in` | Exact original field paths |
| Binder construction | `SelectedField::construct` | Ordered native identities and actual body |
| Reduction | `actions::reduce` | Existing syntax, evaluation, captures, and failure |
| Parser return | `PreparedBackend::parse` | Source root in `WeightedParse` |

Explicit Core Binder uses the checked raw erasure contract.
A single binder projects to one `NativeVariable` raw slot.
A multiple binder projects to one ordered `Sequence` raw slot.
Both projections use the same identities as the retained binder payload.

Macro `BinderCollection` uses the original `Repeat(List, [CaptureIdent])` production.
That production requires one `Collection(List, Text)` raw field.
The provider preserves the ordered source names in that field.
It separately retains the same native identities from the original ordered interning worker.
Zero names produce a present empty list.

The shared `runtime_identifier_token` selector preserves existing Builtin precedence.
Otherwise, it uses the original producer's exact retained `Ident` observation.
It preserves the configured regex, decoder, mode, and token ID.
Both normalization and dynamic admission use this selector.
Missing or incomplete metadata does not supply a default token.

The source retains raw scope observations.
It does not close scopes or create bound coordinates.
Each absent Optional slot is an empty `Sequence`.
Each present Optional slot wraps its original syntax and value once.
Nested wrappers follow the existing inner-to-outer runtime order.
A present empty multiple binder remains distinct from an absent Optional group.

The shared selector establishes valid field paths and representable source shapes.
The provider checks exact Core slot names, categories, Optional depth, and raw arity.
It retains capture text without moving adjacent binder or body slots.
Unsupported guest and predicate source forms retain explicit refusal.
The retained Repeat branch requires the existing Text decoder without evaluation.

Three local models have 39 checked laws.
The retention model has 15 laws for exact payload retention and transport through the original constructor result.
The binder model has 10 laws for ordered identity reuse, explicit Core Binder erasure, and Optional refusal.
The identifier and Repeat model has 14 laws for exact token selection and the separate Text-list connection.
These models do not prove source authority, scope closing, lexer correctness, or legacy Core parser parity.

The implementation reuses `RewriteScopeActionAssociation`, `RewriteActionOccurrenceSelection`, and `AuthoredActionOccurrenceRetention` for their stated source premises.
It reuses `OwnedActionAdapter` for the unchanged reduction sequence and failure boundary.
It uses the pattern and order observations from `RholangScopeConstructionRecipe`.
It reuses the exact append-position observations from `TokenKindBindingObservation`.

The property maps name each local law, source premise, and test:

- [Retention map](../../formal/rocq/prattail_wpda_runtime/property-maps/OwnedActionSourceRetention.json)
- [Core Binder map](../../formal/rocq/prattail_wpda_runtime/property-maps/OwnedBinderPatternErasure.json)
- [Identifier and Repeat map](../../formal/rocq/prattail_wpda_runtime/property-maps/OwnedIdentifierRepeatConnection.json)

All three local models passed compilation, closed-assumption checks, and `coqchk`.
Each proof run used a 512 MiB memory limit with no swap.
The [proof directory](../../formal/rocq/prattail_wpda_runtime/evidence/20261123-owned-action-retention-r1/) retains successful and failed attempts.

The five generated source properties passed in R8 with 64 cases per property.
The [R8 receipt](../../formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/rust-r8-check-8.json) binds the result to the shared source manifest.
The [log](../../formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/rust-r8-check-8.log) retains the five observed selectors.

| Requirement | Scoped property or control | Result |
| --- | --- | --- |
| Owner, paths, actual captures, binder identity, and body | `generated_owned_source_paths_and_payloads` | R8 passed |
| Zero, one, and many binders with original raw projection | `generated_owned_source_constructor_projection` | R8 passed |
| Nested Optional presence and paired absence | `generated_owned_source_scope_pairing` | R8 passed |
| Wrong category, invalid cardinality, missing or mistyped paired member | `generated_owned_source_first_refusal` | R8 passed |
| Reordered and repeated fields with sibling scopes | `generated_owned_source_reordered_sibling_fields` | R8 passed |
| Actual nested parser return through `WeightedParse` | `owned_parser_returns_nested_binder_capture_source` | R9 passed |
| Existing generated and owned unary publication | `typed_unary_publication_generated_and_owned_input_contract` | Retained pass |
| Original native evaluation and atomic failure | Existing action controls named in the retention map | Retained passes |
| Source equality, Optional lookup, linear retained weight, and cache weight | Four core controls named in the retention map | Retained passes |

The actual parser check failed in R8 before execution with `MissingRight(Reduce)`.
The fixture now uses its existing `FixtureHost` and grants both declared rights, `Parse` and `Reduce`.
The correction preserves the input, capability checks, and all returned source assertions.
The actual parser check passed in R9.
The [receipt](../../formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/rust-r9-check-4.json) binds the returned source assertions to the R9 source manifest.

The fixture uses the existing installation contract.
`CapabilitySeparation.runtime_operation_authorization_covers_every_effect` requires every declared operation right.
`CapabilitySeparation.parse_only_authority_is_inert_for_runtime_effects` preserves refusal for a Parse-only capability.
`InstalledLanguageAuthority.authorize_all_covers_every_requested_right` supplies the unchanged authorization premise.
The correction changes test setup only.

The existing source-limit and row-tariff budget controls each passed in R9.
The source-limit control checks the exact limit and each one-below limit before observation.
The row-tariff property checks every candidate row.
The two walker allocation refusal controls have retained passing receipts in `20261112-leading-call-r1`.
The retention map records this distinction.
The owned action API has no cancellation callback.
Resource refusal and capability revocation are not cancellation tests.

The committed support preserves the original producer and runtime policies:

| Commit | Existing component |
| --- | --- |
| `4111d286` | Exact identifier admission for repeated fields |
| `5ec473e4` | Original binder and Optional traversal workers in owned execution |
| `26d19adf` | Shared source carrier, lifecycle, equality, and heap accounting |
| `e614f1d5` | Raw reduction projections and original native input shapes |
| `eb90688d` | Original synthesized role dispatch and atomic publication |

The retention properties compare complete raw values with independent expected fields.
They retain every source path, binder identity, body, capture, and Optional assertion.
The selected source graph remains separate from raw reduction projections.
The local retention models do not establish scope closing.
The completed closed-view component supplies that separate observation contract.

Earlier failed receipts remain in the maps.
R3 exposed the missing identifier selector connection.
R5 exposed the missing owned traversal and synthesized action connections.
The later components supply those connections without removing binder or collection inputs from the fixture.
R8 retains the separate missing-right failure.

Task 14586 owns installed public field conversion.
This component does not add a canonical exporter, parser, evaluator, or semantic-key quotient.
All scoped checks have passing receipts.
The root owns the completion commit and task transitions.
Final campaign acceptance remains deferred.
