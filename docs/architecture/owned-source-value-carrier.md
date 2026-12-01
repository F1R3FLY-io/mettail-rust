# Owned source value carrier

Task 14699 adds `DynamicValue::Source` to the existing runtime value. The value retains one `RuntimeSource` handle and its Syntax or Value projection. Clone retains the same shared allocation. The closed view follows the existing selected fields and preserves the lexical frame across Source edges.

Exact equality and hashing use the complete closed event sequence. They retain constructor identity, spans, ordered binder identities, Optional presence, native variable identity, and closed variable coordinates. Source provenance has a separate comparison. That comparison retains source origins and paths across both Source and DynamicValue edges.

A malformed source has a complete comparison outcome: its emitted prefix and terminal typed error. The error is distinct from an End event. Thus a malformed value remains equal to itself. Runtime keys and collection construction propagate the view error and do not return a partial key or collection.

Runtime semantic keys retain the existing flat node tags and bytes for ordinary values. The key erases spans as before. Additional node cases represent synthetic heads, scopes, Optional values, and closed variables. This key does not replace the generated semantic visitor used by the owned parser.

Collection construction uses the existing ordering, deduplication, and map-key checks. Source-backed pairs use the same two-element Sequence contract. Runtime normalization does not require portable serialization. Portable Source export refuses, and native variable export still refuses.

One mixed worklist handles retained heap weight and destruction. The heap scan counts each shared Source allocation once. It includes both Leaf projections, native results, child handles, and retained buffer capacities. The symbolic template cache uses one visited set across all result roots. Unique destruction detaches all child kinds before it releases their owner. Shared destruction does not visit descendants.

The implementation reuses eight checked laws from `OwnedSynthesizedActions.v` and the completed 14696 closed view. The proof receipt is `formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/proof-before-rust.json`. This work adds no proof or alternate carrier.

Template-hole checking preserves the original stack traversal and declaration checks for ordinary values. Only Source edges use the checked complete view from task 14696. A Source branch retains its first hole conflict and completes the view. That iterator can emit a prefix before its terminal error. The consumer rejects the entire result on that error, even when another parse is valid. This connection reuses the existing view laws and adds no template-hole theorem.

The focused checks include three properties with 64 cases each and seven fixed controls. They cover exact equality, semantic bytes, collections, malformed views, shared allocations, and a 20,000-node mixed chain on a 256 KiB stack. The new hole property compares ordinary and Source values when only one conflict is possible. Fixed controls preserve the ordinary first-error diagnostic and require atomic refusal for malformed Source results. All 29 scoped checks passed. Provider assembly 14700 and parser semantic keys 14701 remain separate components.

The retained receipts are `rust-r3-check-1.json` through `rust-r3-check-4.json` and `rust-r4-check-1.json` through `rust-r4-check-3.json`. They reside in `formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/`. The first four receipts contain 26 passing checks. The three delta receipts contain the template-hole checks. Each receipt confirms unchanged source during its run. The map records each receipt, log, manifest, and final carrier source hash.

The three new properties have 64 cases each. Seven new fixed controls and the existing controls bring the total to 29 distinct tests. The overlapping map filters do not increase that count. The r3 manifest preserves the source before the hole correction. The r4 manifest preserves the final carrier source. No parser-key result or complete M1 result is claimed here.
