# T-3c decisions (mettail-rust side)

Branch `f1r3lang-ca/T-3c`, cut from `f1r3lang-ca/T-3b` at `529a472`.

## 1. A decoder for the canonical bytes of a language value

T-3c stores the canonical language value in the node keyed by its hash, and a
node with an empty parser-image cache must rebuild the image from the stored
value. At `529a472` the canonical bytes could be written
(`RhoValue::canonical_bytes`) but not read back. This branch adds
`RhoValue::from_canonical_bytes` and `CanonicalBytesError` in
`mettail-elab/src/canonical.rs`.

The decoder accepts only the canonical encoding. Map keys must be strictly
ascending, every length must fit the remaining input, and no byte may follow
the value. A successful decode therefore re-encodes to the same bytes, and the
fingerprint of the decoded value is the BLAKE3 hash of the input.

The decoder does not recurse. It reserves no memory from a declared length
before the bytes for that length are present.

The encoding itself is unchanged. No existing function is changed.

## 2. What was run

`cargo test --locked -p mettail-elab --test canonical_bytes_round_trip` on
stable 1.97.0: 7 passed. The tests cover every kind of value, an elaborated
Theory (the grammar rebuilt by `value_to_core` from the decoded value has the
fingerprint of the elaborated grammar), every proper prefix, trailing bytes,
map key order, an unknown tag, a length past the end, a string that is not
UTF-8, and nesting 200,000 deep.

No other test in the workspace was run for this change.
