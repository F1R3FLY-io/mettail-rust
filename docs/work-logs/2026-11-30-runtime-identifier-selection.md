# Runtime identifier selection

Task 14692 isolates the identifier selector from the owned carrier integration in task 14584.
The runtime normalizer must use the identifier token that the grammar producer selected.
The producer can retain an `Ident` observation while the token uses a configured regular expression.
The previous normalizer recognized only the built-in token pattern and could report `MissingIdentifierToken` for that grammar.

## Selection policy

`runtime_identifier_token` returns a reference to the original token definition.
The normalizer uses that token ID for identifier captures.

| Condition | Result |
| --- | --- |
| A token has the built-in Identifier pattern | Select the first such token. |
| No built-in Identifier exists and the observation table has the exact token count | Select the first token whose ID resolves to a retained `Ident` observation. |
| The table is absent, has the wrong size, or has no matching observation | Return no identifier token. |

Token names and regular-expression text do not establish an identifier observation.
The selector preserves the token ID, pattern, decoder, mode, priority, and all other fields.
It does not change the grammar or allocate a replacement token.

The selection procedure first searches for the built-in pattern.
If that search fails, it checks the table length and reads each original token's observation by ID.
The normalizer preserves its existing missing-identifier error when neither source supplies an identifier.

## Formal and behavioral evidence

The existing `OwnedIdentifierRepeatConnection` model contains six identifier-selection laws.
Its checked proof predates the Rust change.
The model also contains Repeat laws that remain outside this task.
Its unchanged `OwnedBinderPatternErasure` dependency is retained for proof reproduction.

The [property map](../../formal/rocq/prattail_wpda_runtime/property-maps/RuntimeIdentifierSelection.json) links all six applicable laws to the implementation and existing test receipts.
`generated_identifier_selection_preserves_original_token` passed 64 cases.
It covers built-in precedence, complete and malformed tables, missing observations, token identity, and unchanged grammar state.

`generated_identifier_capture_keeps_configured_lexing` also passed 64 cases.
It builds the actual parser image, parses an identifier capture, and checks the original text result.
It checks the configured regular-expression boundary and missing-observation refusal.
The current implementation and property sources match their recorded successful hashes.

These checks establish the selector prerequisite.
Tasks 14584, 14681, and 14682 retain the complete carrier, binder dispatch, and synthesized-action integration requirements.
This task does not claim the full owned parser integration complete.
