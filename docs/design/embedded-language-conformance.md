# Embedded language conformance

This is a proposed comparison for [EPOCH-002](../ToDos.md). Each result must identify the backend revision.
A capability on a development branch remains a candidate until the consumer tests its pin.

## Parser and frontend matrix

| Check | Comparison | Evidence |
| --- | --- | --- |
| [Distinct readings](https://github.com/F1R3FLY-io/mettail-rust/issues/56) | Compare constructors, spans, bindings and weights. | Returned and distinct counts for each fixture |
| [Growth](https://github.com/F1R3FLY-io/mettail-rust/issues/57) and [policy](https://github.com/F1R3FLY-io/mettail-rust/issues/58) | Separate table construction from term parsing. Compare defaults and explicit budgets. | CPU time, peak allocation, aggregate storage and deterministic limit results |
| [Keyword precedence](https://github.com/F1R3FLY-io/mettail-rust/issues/59) | Compare a keyword, a longer keyword and an identifier sharing the prefix. | Reading and portable projection |
| [Grammar admission](https://github.com/F1R3FLY-io/mettail-rust/issues/60) | Apply declared associativity and binding powers before evaluating conflicts. | Install result, reload assumption and replay result |
| [Character classes](https://github.com/F1R3FLY-io/mettail-rust/issues/61), [intrinsics](https://github.com/F1R3FLY-io/mettail-rust/issues/62) and [options](https://github.com/F1R3FLY-io/mettail-rust/issues/63) | Record supported forms or a specific refusal for each capability. | Diagnostic, canonical representation and effect on evaluation |

## Values and diagnostics

For each supported Boolean, integer and string carrier, compare standalone literals and constructor arguments.
Keep literal input separate from values supplied through holes.
Record the declared sort, resolved carrier, decoded value and supported aliases.
Compare supported forms across backends. Record the diagnostic for every unsupported declaration.

The consumer checks storage, readback, matching, guard evaluation and compatibility with existing values.
The consumer records its own revision and lockfile before adopting a parser update.

## Delivery

Verify the [stable build](https://github.com/F1R3FLY-io/mettail-rust/issues/65) with the exact dependency set.
Record upstream limitations and the tested consumer revision in [node issue 1461](https://github.com/F1R3FLY-io/f1r3node-rust/issues/1461).
Keep the original eleven-item scope. Track additional capabilities separately.

Keep [the eleven codegen cases](https://github.com/F1R3FLY-io/mettail-rust/issues/67) separate from [the two node cases](https://github.com/F1R3FLY-io/f1r3node-rust/issues/1458).
Run each case in isolation with its original input depth and stack size. Record the trace and owner before transferring a case.
