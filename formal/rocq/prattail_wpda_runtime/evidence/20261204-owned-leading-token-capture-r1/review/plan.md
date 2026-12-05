# Task 14802: owned leading token capture connection

This plan addresses the three R6 failures in the new cross-category fixture.
The native collection observation failure has a separate owner and repair plan.
No source edit, proof execution, or Rust test execution forms part of this review.

## Cause and boundary

`OwnedWpdaEngine::new` unconditionally rejects `LeadingTokenKindCapture`.
The fixture supplies the original descriptors, action provider, token source, absorption rows, primary category, and contextual-keyword policy.
The production backend calls the same constructor with those inputs.
There is no alternative constructor that supplies missing capture metadata.

The descriptor already retains the exact rule index, body category, and token-family name.
The shared classifier creates it from `TokenKind` syntax or the original leading identifier-capture classification.
The generated engine already consumes this descriptor through the original singleton, bucket, and lexical workers.

The finite production boundary has three files:

- `prattail/src/wpda_owned/engine.rs`
- `prattail/src/wpda_runtime.rs`
- `prattail/src/wpda_transitions/lexical_fork.rs`

No action-provider, binder, token-reader, classifier, backend-constructor, parser, or source-value change is required.

## Five engine connections

1. Include the capture rule in the existing represented-row and fork-ordinal registration match.
2. Admit the descriptor after the existing domain, action, binder-shape, and factoring checks.
3. Return owned capture metadata from `lexical_prefix`, in the existing rule and bucket order.
4. Call `prefix::singleton_token_capture` from the singleton branch, with the original arguments.
5. Call `prefix::push_token_capture` from the bucket branch, with the original arguments and position.

The fixed-token-only `primary_dispatch` policy remains unchanged.
The existing non-atomic query recognizes capture metadata through its existing lexical callback.
The existing leading capture continues at `RuleAt(1)` and uses the admitted binder continuation.
The existing capture-only binder shape completes immediately at slot one.

## Static and owned lexical metadata

`LexAltRuleKind::LeadingTokenKindCapture` holds a static name.
The admitted owned descriptor holds a `String`.
Add the narrow owned variant beside the existing owned guest variant.
Retain the exact body index and name through this representation change.

Factor each existing primary and secondary capture body once within `lexical_fork.rs`.
Both static and owned metadata must call that same body with equal borrowed observations.
Do not duplicate either body or change its eligibility gate.

The primary body preserves the rule symbol, caller floor, lexical weight call, binder state, guarded capture action, and survivor update.
The secondary body preserves the alternative index, next-position lookup, token length, weight call, token kind, text, and capture action.
Preserve callback order, branch order, duplicate branches, and the existing fall-through decision.
Do not convert a lexical capture into a fixed primary dispatch entry.

## Proof reuse and limits

`OriginalPrefixBucketDriverProjection.complete_original_driver_source_projection` covers the unchanged descriptor producer.
Its binder branch contains both token-family and leading identifier captures.
`AtomicPrefixDescriptorProjection.descriptor_identity` and `descriptor_composition` retain the capture rule, body, and name.
`UnifiedPrefixDescriptorProjection.finite_bucket_sequence_preserves_maps_order_and_events` covers the unchanged bucket sequence.
Its initiating-row laws retain the original row position and multiplicity.

`TransitionBodyRelocation.original_body_is_called_unchanged` covers calls to the original worker bodies.
`equal_observations_preserve_complete_output` requires equality of every actual input observation.
`relocation_preserves_order_and_duplicates` applies only after the original order and branch inputs are preserved.
The planned borrowed-name view does not need a new theorem.

The historical archive pins checked source and object hashes.
It does not provide recovered standalone kernel logs for every archived model.
The later binder-dispatch receipt independently compiles and kernel-checks the unchanged transition model.
These receipts do not prove an unreviewed Rust edit or the complete owned parser.
Root must review the literal body extraction and source bindings before application.
Tests must compare actual generated and owned outputs after implementation.

## Full fixture census

| Category and row | Original descriptor | Required connection |
| --- | --- | --- |
| Expr 0 Atom | Atomic fixed `a` | Existing |
| Expr 1 Text | LeadingTokenKindCapture, body 0, Ident | This plan |
| Expr 2 Single | CrossCatPrefixUnary, source 1, floor 2 | Existing 14800 |
| Expr 3 High | CrossCatPrefixUnary, source 1, floor 220 | Existing 14800 |
| Expr 4 Fork | CrossCatPrefixUnary, source 1, floor 2 | Existing 14800 |
| Expr 5 Marked | BinderPrefix, body 1 | Existing binder worker |
| Expr 6 Union | CrossCatPrefixUnary, source 1, floor 2 | Existing 14800 and grouping union |
| Expr 7 Quote | CrossCatPrefixUnary, source 1, floor 2 | Existing 14800 |
| Expr 8 Tight | CrossCatPrefixUnary, source 1, floor 220 | Existing 14800 |
| Name 0 Word | LeadingTokenKindCapture, body 1, Ident | This plan |

Both capture rows have one token-text input and an immediate binder continuation.
Marked retains its original bracket, Name operand, and closing bracket positions.
The fixture has no synthetic rows, infix operators, collection positions, Optional positions, or factoring groups.
No second unsupported descriptor kind occurs in this fixture.

## Focused acceptance

Retain the three failed 14800 tests and their complete fixture.
Retain the five original cross-category controls and the passed shared-host control.
Add direct capture checks within the existing parity fixture where practical.
Compare generated and owned singleton and bucket branches, body indices, caller floors, ordinals, and complete capture payloads.
Compare primary and secondary lexical capture branches with unequal token lengths and both alternative orders.
Check the existing non-atomic query and unchanged fixed-only primary predicate.
Keep wrong-kind refusal, missing-action refusal, and exact versus one-under preparation boundaries.
Use an original declared custom token capture as well as Ident where the existing fixture can supply it.
No fixture reduction, guessed metadata, leaked string, or weakened assertion is permitted.

## Ownership

Task 14802 owns this connection under parent 14785.
Its public ID is `mettail-m1-owned-leading-token-capture`.
The 14788 map explicitly retained the capture refusal.
Root owns dependency links, the claim, application, the shared test batch, and completion.

## Completion separation

The capture production changes do not depend on the pending 14800 unary changes.
Prepare a capture-only patch against HEAD, plus a separate integration patch against the current engine when implementation is authorized.
The five capture sites have independent match branches, so the existing unary changes can remain separate.
Keep the fixed-token primary-dispatch changes in 14800.
Use a focused capture fixture without cross-category unary rows for the 14802 completion tests.
The existing three cross-category properties remain owned by 14800.
The shared FixtureHost extraction may accompany the first commit if those focused tests require it.
That extraction must retain the reviewed original host body and its existing control.
No staging or source mutation forms part of this plan.
