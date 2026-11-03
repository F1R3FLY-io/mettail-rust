# Native representation route matrix

This matrix records the current source interfaces used by P02.
Availability at one interface does not establish a conversion at another interface.
An unavailable conversion is not, by itself, an M1 requirement.
The required feature and its actual call path determine whether an interface needs a change.

## Generated schema and typed content writer

P02G supplies the exact generated schema roster and original writer dispatch.
P02A supplies exact canonical atom payload laws.
The content payload is part of a framed typed content key.
It is not the complete key or a reflected label.

| Generated spelling | Schema | Typed content writer | Atom payload |
|---|---|---|---|
| `bool` | Boolean | Boolean byte | Preserve the exact Boolean byte. |
| `i8` | Signed, 8 bits | Fixed signed, 8 bits | Preserve one signed byte. |
| `i16` | Signed, 16 bits | Fixed signed, 16 bits | Preserve two little-endian bytes. |
| `i32` | Signed, 32 bits | Fixed signed, 32 bits | Preserve four little-endian bytes. |
| `i64` | Signed, 64 bits | Fixed signed, 64 bits | Preserve eight little-endian bytes. |
| `i128` | Signed, 128 bits | Fixed signed, 128 bits | Preserve sixteen little-endian bytes and both signed endpoints. |
| `u8` | Unsigned, 8 bits | Fixed unsigned, 8 bits | Preserve one unsigned byte. |
| `u16` | Unsigned, 16 bits | Fixed unsigned, 16 bits | Preserve two little-endian bytes. |
| `u32` | Unsigned, 32 bits | Fixed unsigned, 32 bits | Preserve four little-endian bytes. |
| `u64` | Unsigned, 64 bits | Fixed unsigned, 64 bits | Preserve eight little-endian bytes. |
| `u128` | Unsigned, 128 bits | Fixed unsigned, 128 bits | Preserve sixteen unsigned bytes, including values above the i128 maximum. |
| `BigInt` | Signed, no fixed width | Canonical big integer | Retain the complete atom payload and its existing byte convention. |
| `CanonicalBigInt` | Signed, no fixed width | Canonical big integer | Retain the same complete atom payload. |
| `f32` | Float, 32 bits | Canonical 32-bit float | Preserve normalized bits and the observed NaN constant. |
| `f64` | Float, 64 bits | Canonical 64-bit float | Preserve normalized bits and the observed NaN constant. |
| `CanonicalFloat64` | Float, 64 bits | Debug fallback | The schema alias does not select the `f64` writer. |
| `String` | UTF-8 | UTF-8 bytes | Preserve the complete admitted bytes. |
| `str` | UTF-8 | UTF-8 bytes | Preserve the same exact bytes through the alternate spelling. |
| `()` | Unit | Debug fallback | The admitted schema does not supply an empty framed writer. |

`isize` and `usize` select platform-width writers but have no entry in the generated schema roster.
`CanonicalBigRat` and `CanonicalFixedPoint` select their native writers but have no entry in that roster.
A custom name with the recognized BigInt suffix can select a writer without acquiring a generated schema.
Unrecognized spellings remain refused by schema selection.
Collection dispatch precedes scalar dispatch and does not establish primitive scalar admission.

## Kernel literals, standalone labels, and installed routes

P02K retains all nine kernel literal families and their complete finite payloads.
P02R supplies the six standalone native label routes and their bounded source calls.
P02S joins the three current installed input variants to their exact source values.

The table's `Yes` entries identify a source branch.
They still require exact owner, category, payload, canonicality, bounds, and resource checks where applicable.

| Kernel literal | Generated schema or source connection | Canonical atom boundary | Standalone native label | Installed input | Installed output |
|---|---|---|---|---|---|
| String | `String`, `str`, UTF-8 writer | Exact UTF-8 bytes | Text | Yes | Yes |
| Bytes | No listed primitive scalar spelling | Bytes schema preserves exact bytes | None | No | No |
| Integer | `i128` has the exact current installed input join. | Exact width and signed or unsigned value | Integer, restricted to i128 | Yes, exact i128 | Yes, exact i128 |
| BigInt | `BigInt`, `CanonicalBigInt`, canonical writer | Atom and kernel bytes have different conventions | BigInt | No | Yes |
| BigRat | Canonical rational writer exists. Generated schema is absent. | No builtin rational atom schema | BigRat | No | Yes |
| FixedPoint | Canonical fixed-point writer exists. Generated schema is absent. | No builtin fixed-point atom schema | FixedPoint | No | Yes |
| FloatBits | Float schemas and writers have the distinctions listed above. | Exact normalized bits and width | None | No | No |
| Boolean | `bool`, Boolean writer | Exact Boolean byte | Boolean | Yes | Yes |
| Unit | `()` schema with the recorded writer mismatch | Unit schema requires empty bytes | None | No | No |

The general dynamic reflection function has separate Bytes and Unit branches.
Those branches do not belong to `decode_dynamic_native_label` or `RuntimeLiteralRef`.
FloatBits has no branch in the six-route native codec.
Carrier agreement does not create an absent route.
In particular, the Integer carrier does not make a decoded BigInt match the current i128 input case.

## Existing paths and required feature connections

`mettail-elab/src/theory_compile.rs::scalar_literal` preserves all nine authored canonical literal payloads.
It checks canonicality without endian conversion or float widening.
The installed reflected-input path has the separate limits in the table above.
Neither path requires conversion between every generated atom representation and every kernel literal.

`RewriteSourceValueView.view_literal` retains the exact literal operator and payload.
`RewriteKernelNativePayloads` supplies exact finite literal typing and closed support.
Freshness still requires complete dependency observation.
An unknown opaque payload cannot establish freshness.

| Owner | Required result |
|---|---|
| U02 | Preserve complete generated fields, declared types, and exact readback through the existing typed carriers. |
| U03 | Connect required M1 values through existing installed paths with owner, sort, bounds, and constructor checks. |
| G01 | Compose the required feature connections with the existing literal, field, scope, and publication contracts. |

A source capability difference requires implementation work only when a required feature uses that connection.
Do not infer a new native conversion, numeric domain, parser, or evaluator from this matrix.
Keep structural projection and semantic execution distinct.
Existing limitations cannot silently exclude required language behavior.

## Source anchors

- `macros/src/gen/runtime/dovetail_report/semantic_adapter.rs` selects schemas and observes typed native payloads.
- `macros/src/gen/runtime/dovetail_report/op_enum.rs` selects the original typed content writers.
- `grammar-core/src/theory_rule.rs` defines the canonical kernel literal families.
- `dovetail-runtime/src/semantic_transition_kernel.rs` checks literal carriers and exposes six `RuntimeLiteralRef` variants.
- `rholang-codegen/src/dynamic_reflection.rs` defines native labels and separate general reflection cases.
- `rholang-codegen/src/reflected_codec.rs` implements the bounded six-route native codec.
- `rholang-runtime/src/installed_flt.rs` selects constructors before native input and emits the six native output variants.

The P02S contract records the inspected source hashes and line anchors.
