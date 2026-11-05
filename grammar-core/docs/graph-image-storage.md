# Named graph image format


`TheorySortKindImageV1::RewriteGraph` resolves the endpoint name to `TheorySortId`.
It copies the exact ordered source rewrite indices.
Source/image validation compares both fields against the source declaration.
It rejects substituted endpoints, changed membership, changed order, and replacement sort kinds.

Source indices and image program identifiers have different meanings.
Each equation contributes two image programs before source rewrites.
With one equation, source rewrite zero therefore has image program identifier two.
Membership always follows `TheoryRuleOriginV1::Rewrite { source }`.

The existing image encoder uses tag `5` for the graph kind.
Its payload contains the endpoint identifier, the member count, and the ordered member identifiers.
Each numeric field uses the existing little-endian `u32` encoding.
The enclosing sort record retains its existing dense identifier field.
Tags zero through four and their payloads remain unchanged.

The decoder checks the expected sort identifier, source kind, and member count before it returns the decoded sort.
It uses the existing bounded reads and fallible vector reservation.
Complete image validation subsequently checks endpoint and member equality against the source.
Primitive truncation, invalid tags, mismatched counts, and exceeded limits return errors.

Graph endpoints count toward `max_total_sort_references`.
Graph membership references count toward the existing `max_rules` image limit.
Source membership uniqueness also bounds their total by the source rewrite count.
The existing encoded-byte limit bounds the complete image.


The [storage contract](graph-storage.md) defines source admission and the shared formal evidence.
Task #13966 owns this component.
Its tests cover exact source/image transport, all malformed wire branches, reference limits, and frozen legacy encodings.
