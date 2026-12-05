# Image default whitespace

Task 14798 connects the original default whitespace prefix to the existing image lexical jump.
Before this change, the image lexer sent spaces directly to its token automaton.
Valid source text therefore failed before parsing.

The shared worker retains the original ASCII class: space, tab, newline, and carriage return.
For non-ASCII input, it retains the original Unicode whitespace classification and UTF-8 byte width.
The worker repeats these two operations until neither advances.
This corrects the DAG scanner discrepancy for mixed Unicode and ASCII runs.
The generated scanner already repeats its skip operation through its outer loop.

The worker charges each consumed unit before it advances the cursor.
The image lexer uses its existing cumulative work budget and paid trivia jump.
The jump changes the byte offset and preserves the complete mode context.
The worker receives only the current text fragment.
Structural holes use their existing separate edge before the worker runs.
Raw modes retain all source bytes.

The local model proves eight connection claims.
Attempt 4 passed compilation, eight closed-assumption checks, and kernel checking in 13.716 seconds.
The check used 512 MiB of memory and no swap.
Three earlier proof-script failures and their exact inputs remain in the evidence directory.
No project proof dependency was compiled again.

The model treats decoded byte slices and classification as source premises.
It does not prove Unicode tables, token recognition, or a complete parser.
Its finite list length bounds the proof recursion only.
The Rust worker does not acquire a new fuel limit.
Existing mode, token ownership, typed-hole, and reservation laws remain in force.

The source correspondence and generated-property obligations are in
`formal/rocq/runtime_grammar/property-maps/DefaultWhitespacePrefix.json`.
The proof receipt is in
`formal/rocq/runtime_grammar/evidence/20261204-default-whitespace-r1/proof-before-rust.json`.
Eight distinct component tests passed across R4 and R5.
These tests include two 64-case properties and six retained lexical controls.
R4 passed seven tests and found one incorrect hole-end test assumption.
The unchanged worker preserves the raw hole span and returns a canonical edge endpoint after trailing trivia.
The corrected property checks both observations separately and passed in R5.
All budget, mode, offset, and refusal assertions remain.

The R4 failure, correction plan, source hashes, and selected receipts remain in the evidence directory.
The six component paths retain their R4 hashes except for the corrected test file.
The result record lists other shared input changes separately.
Original proof inputs and implementation hashes remain unchanged.
See `rust-results.json` beside the proof receipt for commands and source continuity.
Parent source-publication results remain separate and do not establish parent completion.
The image lexer has no cancellation callback. This component adds no cancellation claim.
Named whitespace channels remain outside this component.
