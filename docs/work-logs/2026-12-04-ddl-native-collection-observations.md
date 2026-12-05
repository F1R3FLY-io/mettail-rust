# DDL native collection observations

Task 14803 supplies the missing native collection observation in the primary DDL producer.
The prior proof and Rust implementation are pending. No Rust changes belong to this package.

The failing fixture declares `Table = Map(Name, Expr)`.
The source records its collection kind and first key, but marks its byte and literal observations unavailable.
Shared WPDA preparation requests the literal label before it searches for an absorption rule.
The unavailable byte observation therefore prevents installation, even when no absorption rule matches.
The Expr and Name categories already supply complete observations.

The approved change appends `CanonicalCollection(CollectionKind)` to `LiteralNativeObservation`.
The DDL producer supplies a false byte observation, the actual collection kind, and the current first key.
The existing selector uses `declared_collection_literal_label` for the new variant.
The original enum variants, fallible probes, native branches, and absorption worker remain unchanged.
No Rust wrapper or opaque carrier stands in for a collection kind.

The local model imports the existing collection label and constructor invocation definitions.
Its single law preserves the exact kind, first key, label, constructor result, state, and invocation trace.
The law covers successful positive source observations. Existing fallible-probe laws cover the unchanged error boundaries.
Source review must confirm that the new branch follows those same probes.
The theorem does not establish decoder equivalence or serialized-byte compatibility.

The retained 20261105 inventory pins the reused source and object files.
It does not supply a separate kernel log for every old module.
The local check reuses four exact object files and checks only the new module.
The current SyntheticRuleProjection source has later changes. The runner uses its retained checked source and matching object instead.

The property map names two generated 64-case properties and the existing controls.
The tests must retain all five collection kinds, distinct key/value categories, renamed keys, and exact callback outcomes.
The existing observation test must verify old serialized bytes and new round trips.
The existing payment control must retain its exact and one-under limits.
The unchanged public publication test must install and use `Table = Map(Name, Expr)`.

The source mapping and reuse manifest are in
`formal/rocq/prattail_wpda_runtime/evidence/20261204-ddl-native-collection-r1`.
The local property map is `formal/rocq/prattail_wpda_runtime/property-maps/CanonicalCollectionObservation.json`.
Task 14802 owns the separate leading-capture route. This task does not change that route.
