# Stored field kernel admission

Task 14745 connects canonical stored fields to the existing semantic kernel.
Task 14734 supplies the stored field codec.
The local worklist proof passed before the Rust implementation.
All 12 scoped implementation tests passed.

The head observation uses the existing `FramedSemanticOperator` carrier.
Its discriminant is `u32::MAX`.
It has exactly two byte segments.
The first segment is the ASCII domain `mettail-theory-stored-field/1`.
The second segment has this exact layout:

| Head | Payload bytes | Children |
| --- | --- | --- |
| Scope | Tag `0`, nominal sort `u32`, multiple flag `0` or `1`, arity `u32` | Exactly one body |
| Bound | Tag `1`, nominal sort `u32`, depth `u32`, slot `u32` | None |

All `u32` fields use four little-endian bytes.
Scope payloads have exactly 10 bytes.
Bound payloads have exactly 13 bytes.
Decoding must reject another domain, invalid flags, extra bytes, or incorrect child counts.
The existing primitive operator application binary interface remains unchanged.
This includes `TheoryImageOperatorV1::Abstraction` and `Substitution`.

Typed validation requires the authoritative installed image and the exact expected nominal sort.
A Scope head must match the expected function descriptor.
Only its body receives the new frame.
An empty multiple Scope still adds one frame.
Ordinary children and sibling fields retain their inherited frame and original order.

A Bound head must select its exact nominal binding by depth and slot.
A closed Scope can supply that binding.
A naked Bound has no lexical frame and must fail validation.
The stored head cannot replace the caller's expected nominal sort.

The visited key contains the class, expected nominal sort, and current frame identity.
A successful visit under one context cannot suppress a different context.
The frame vector is append-only.
Every completed validation must drain the pending worklist.
Refusal discards the operation-local worklist and cache.

One shared accounted validator serves the matcher and supports later installed adoption.
The adapter must not duplicate the lexical frame walk.
Existing work charges and cancellation checks remain before affected observations and allocations.
`SemanticTransitionInput::admit_accounted` continues to check structure.
It does not establish lexical typing.

`validate_ground_term_accounted` returns the validation result and cumulative work, including work before refusal.
Its node and byte limits bound semantic-key observations during validation.
Structural admission separately checks the complete input graph against its node and byte limits.
`StoredFieldHead::framed_bytes` returns the exact operator encoding length before allocation.
Its node payload calculation reuses the existing positional encoding calculation.

The [property map](../../formal/rocq/rewrite_extension/property-maps/StoredFieldValidationWorklist.json) defines the proof and source correspondence.
Six local laws cover worklist order, frame transport, complete context checks, and refusal.
They reuse 16 applicable head and frame laws from the existing 33-law `InstalledStoredFieldTransport` receipt.
The local model does not repeat the codec, typing, frame lookup, or resource foundations.

Four generated properties passed with 64 cases each:

| Selector in `semantic_transition_kernel::tests::stored_fields` | Required observation |
| --- | --- |
| `generated_stored_head_codec` | Exact stored bytes and child widths, with unchanged primitive controls |
| `generated_stored_scope_frames` | Nested and empty frames, second slots, outer depth, and shared classes under different contexts |
| `generated_stored_scope_first_refusal` | Naked Bound, malformed or late-invalid heads, exact and insufficient work, and cancellation |
| `generated_stored_scope_forwarding` | An admitted graph executes registered `C(f)->D(f)` and preserves the complete `f` key |

The [proof receipt](../../formal/rocq/rewrite_extension/evidence/20261201-stored-field-kernel-r1/proof-before-rust.json) records six closed laws and the kernel check.
The [test receipt](../../formal/rocq/rewrite_extension/evidence/20261201-stored-field-kernel-r1/rust-r1-check-1.json) records the four generated properties.
Five additional selectors checked eight existing encoding, sort, allocation-order, and rewrite tests.
All checks retained unchanged source hashes.
The serial build used a 14 GiB limit and no swap.
Its peak process memory was 2,462,400 KiB.

The kernel fixture does not complete installed publication.
Task 14746 owns copied-Par adoption through the same validator and the exact-sort caller connection.
Task 14586 remains the integration parent.
It also retains actual source-to-public-Par publication, selected-field plans where a whole value is absent, and complete Apply/MApply transport.
Shifting, beta, readback, and witness work remain outside this task.
The plan adds no parser, evaluator, adapter family, or alternate carrier.
