# Native representation route matrix

This matrix records the current source interfaces used by P02.
Availability at one interface does not establish a conversion at another interface.
Every required missing conversion remains assigned to P08B, U02, or U03.

## Generated schema and typed content writer

P02G supplies the exact generated schema roster and original writer dispatch.
P02A supplies exact canonical atom payload laws.
The content payload is part of a framed typed content key.
It is not the complete key or a reflected label.

| Generated spelling | Schema | Typed content writer | Atom payload and join requirement |
|---|---|---|---|
| `bool` | Boolean | Boolean byte | Preserve the exact Boolean byte. |
| `i8` | Signed, 8 bits | Fixed signed, 8 bits | Preserve one signed byte. Check conversion to the installed i128 route. |
| `i16` | Signed, 16 bits | Fixed signed, 16 bits | Preserve two little-endian bytes. Check conversion to i128. |
| `i32` | Signed, 32 bits | Fixed signed, 32 bits | Preserve four little-endian bytes. Check conversion to i128. |
| `i64` | Signed, 64 bits | Fixed signed, 64 bits | Preserve eight little-endian bytes. Check conversion to i128. |
| `i128` | Signed, 128 bits | Fixed signed, 128 bits | Preserve sixteen little-endian bytes and both signed endpoints. |
| `u8` | Unsigned, 8 bits | Fixed unsigned, 8 bits | Preserve one unsigned byte. Check conversion to the installed integer representation. |
| `u16` | Unsigned, 16 bits | Fixed unsigned, 16 bits | Preserve two little-endian bytes. Check the installed conversion. |
| `u32` | Unsigned, 32 bits | Fixed unsigned, 32 bits | Preserve four little-endian bytes. Check the installed conversion. |
| `u64` | Unsigned, 64 bits | Fixed unsigned, 64 bits | Preserve eight little-endian bytes. Check the installed conversion. |
| `u128` | Unsigned, 128 bits | Fixed unsigned, 128 bits | Preserve sixteen bytes. Values above the i128 maximum require an exact supported representation. |
| `BigInt` | Signed, no fixed width | Canonical big integer | Prove conversion between the complete source, atom, and kernel byte conventions. |
| `CanonicalBigInt` | Signed, no fixed width | Canonical big integer | Retain the same explicit byte-convention obligation. |
| `f32` | Float, 32 bits | Canonical 32-bit float | Preserve normalized bits and the observed NaN constant. |
| `f64` | Float, 64 bits | Canonical 64-bit float | Preserve normalized bits and the observed NaN constant. |
| `CanonicalFloat64` | Float, 64 bits | Debug fallback | The schema alias does not select the `f64` writer. Resolve the required adapter correspondence. |
| `String` | UTF-8 | UTF-8 bytes | Preserve the complete admitted bytes. |
| `str` | UTF-8 | UTF-8 bytes | Preserve the same exact bytes through the alternate spelling. |
| `()` | Unit | Debug fallback | The admitted schema does not supply an empty framed writer. Resolve the required correspondence. |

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
| Integer | `i128` has the exact current join. Other widths require checked conversion. | Exact width and signed or unsigned value | Integer, restricted to i128 | Yes, exact i128 | Yes, exact i128 |
| BigInt | `BigInt`, `CanonicalBigInt`, canonical writer | Signed atom and kernel bytes need exact conversion | BigInt | No | Yes |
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

## Required adapter work

| Owner | Required result |
|---|---|
| P08B | Specify exact missing native mappings and prove installed value adoption before G01. |
| U02 | Retain complete generated payloads, source declarations, and exact codec observations in carrier round trips. |
| U03 | Implement the required mappings and test full values, owner and sort refusal, bounds, and constructor precedence. |

The adapter work must resolve width conversions, big-number byte conventions, absent native routes, and the recorded schema/writer mismatches.
This matrix records source facts and required work.
It does not authorize partial adoption or permanently unsupported required language behavior.

## Source anchors

- `macros/src/gen/runtime/dovetail_report/semantic_adapter.rs` selects schemas and observes typed native payloads.
- `macros/src/gen/runtime/dovetail_report/op_enum.rs` selects the original typed content writers.
- `grammar-core/src/theory_rule.rs` defines the canonical kernel literal families.
- `dovetail-runtime/src/semantic_transition_kernel.rs` checks literal carriers and exposes six `RuntimeLiteralRef` variants.
- `rholang-codegen/src/dynamic_reflection.rs` defines native labels and separate general reflection cases.
- `rholang-codegen/src/reflected_codec.rs` implements the bounded six-route native codec.
- `rholang-runtime/src/installed_flt.rs` selects constructors before native input and emits the six native output variants.

The P02S contract records the inspected source hashes and line anchors.

