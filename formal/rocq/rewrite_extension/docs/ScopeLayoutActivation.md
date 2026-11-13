# Complete constructor field activation

Task 14213 connects the shared field layout to its production consumers.
The change applies to every declared language.
It adds no language-specific syntax or parser path.

The producer retains each syntax occurrence in encounter order.
Parameter identity comes from the original declaration.
A capture with the same spelling cannot hide a parameter.
The producer appends each unreached parameter once.
It appends the selected required scope once, after the complete prefix.
Without a syntax pattern, it retains declaration order.

Metadata and enum generation consume that same storage order.
Only the exact required trailing arrow scope selects a Binder or MultiBinder variant.
Other scope fields retain their domain, body category, binder mode, and optionality in the regular field metadata.
The parser bridge uses the existing leaf iterator to recognize multi-binders inside optional declarations.
It preserves the binder name, separator, and independent syntax optional groups.

The existing display renderer resolves each occurrence to its physical field.
It uses original source identities and unique generated bindings.
Binder references reuse the exact associated scope field.
The renderer rejects ambiguous binder associations instead of selecting an arbitrary occurrence.
Optional groups retain captures, guards, scopes, collections, and nested optional groups.
The existing delimiter and precedence rules remain in the renderer.
Operand thresholds follow syntax occurrence positions, including repeated and reordered parameters.
A trailing binder separator tests the exact scope pattern for emptiness.
An empty binder vector does not remove its scope body.

Capture evaluation binds every exposed value from the same physical slots.
The generated evaluator rejects ambiguous authored names in Rust evaluation code.
It retains the existing policy for scope and guard fields.

## Formal evidence and implementation properties

The P06 model and integrated G01 proof closure precede these Rust edits.
The proof receipt is `../evidence/20261111-scope-layout-activation-r1/proof-before-rust.json`.
No new foundational proof is required.
The complete 61-declaration mapping is `../property-maps/ScopeLayoutActivation.json`.

The property suite compares source identities, optionality, metadata, and actual enum fields.
The generated fixture executes display, cloning, scope storage, and native evaluation.
It includes permutations, repeated unequal values, omitted fields, capture-name collisions, and multiple scope domains.
It also includes optional single and multiple scopes, empty binder vectors, nested captures, guards, and guest bodies.
Exact output checks cover operator parentheses, capture spacing, and trailing binder separators.
The display proof reuse receipt records the existing position and scope identity laws.
Existing indexed consumer results remain supporting evidence for the unchanged operation implementations.

## Validation state

The complete generated fixture compiles and passes all 20 behavior properties.
Each property uses 128 cases.
The shared batch has 100 distinct passing checks, including the mapped source properties and scoped regressions.
Every test named in the 61-declaration map appears in a passing retained result.
The batch receipt records exact commands, source hashes, and log hashes.

The exact spacing assertion follows the existing renderer policy.
A single trailing binder renders as `trailing a,y0`.
A second binder renders as `trailing a,y0 , y1`.
Direct capture operands retain their separate punctuation spacing policy.

The bundled-language capability census has a preexisting baseline mismatch under task 11003.
Its term-generator totals and intersection counts match the retained November 5 baseline.
One additional unit-generator collection classification requires reconciliation under that task.
No census expectation was changed.

These results establish the scoped field-layout activation checks.
They do not establish installed primary DDL or public-node acceptance.
Those requirements remain separate campaign tasks.
