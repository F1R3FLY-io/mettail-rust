# Task 14788: guest and predicate key boundary

Status: bounded source review complete. This plan precedes key-policy edits. No build or new proof is requested.

## Required behavior

`OwnedSemanticKeys::new` rejects the whole key profile when a row contains GuestBody or Predicate. `closed_frame` also lacks both field cases.

The provider returns `Ok(None)` for this profile. This alone does not force parse failure. It removes the original exact-key selection route.

The draft DynamicValue semantic-node refusal has a separate effect. Bag and Set entries, and Map keys containing either payload, fail runtime normalization.

A retained payload alone therefore does not complete the required parser selection and collection behavior. Portable export refusal remains separate.

## Existing policy

The generated `semantic_hash_field_tasks` classifies these fields as opaque leaves. It calls their actual `Hash` worker through `semantic_hash_opaque_task`.

Optional fields write the existing presence byte before the leaf. The retained consumer must use this same order.

BehavioralPred already has an iterative structural Hash worker in grammar-core. Reuse that worker directly.

FltNode derives Hash over ten fields in declaration order: selector, selector_name, category, open_src, body_src, holes, pieces, close_src, bounds, position.

Each list writes its length and ordered members. Hole and piece records retain every field and variant. Ranges, bounds, and position remain included.

OrdVar is a transparent newtype over Moniker Var. Var hashing retains its variant. FreeVar hashes unique_id. BoundVar hashes scope and binder.

These selector hashes exclude the pretty name. Do not substitute the category-variable semantic-name policy or add pretty-name bytes.

## Minimal implementation

1. Add one shared structural hash helper beside the already-required FltStructuralInput worker in grammar-core/src/flt_validation.rs.
2. Pass the borrowed input, actual Var, bounds, position, and existing Hasher to that helper.
3. Delegate runtime/src/flt_node.rs FltNode::Hash to the helper, preserving the former derived field stream.
4. Hash borrowed hole and piece observations with their original field and variant order.
5. Add GuestBody and Predicate leaf cases to prattail/src/wpda_owned/semantic_keys.rs::closed_frame.
6. Remove only those two preparation-time exclusions after both cases exist.
7. Append GuestBody and Predicate nodes to grammar-core/src/dynamic.rs::SemanticFlatNodeV1.
8. Store the existing FramedSemanticKeyHasher byte stream in those new semantic nodes.

The guest source event supplies a borrowed free variable or an already closed bound variable. A temporary borrowed Moniker Var can preserve its original identity.

Do not mint a FreeVar, use Display, use a pointer, or reduce the stream to a digest. No FltNode reconstruction is needed.

Both semantic consumers call the same structural worker. The parser sink uses SemanticKeyBuilder. The dynamic collection sink uses FramedSemanticKeyHasher.

The existing collection workers remain unchanged. Append new semantic node variants so all old postcard variant indices and old key bytes remain unchanged.

DynamicValue portable serialization continues to reject Source. Exact Eq/Hash policy remains separate from semantic collection keys.

PathMap no-key behavior remains unchanged because its missing mode is a separate source premise. Structural-hole behavior also remains unchanged.

Cache root ownership, lexical-frame rules, transactions, key limits, and first-error propagation remain unchanged. A failed key cannot become Ok(None).

## Prior proof reuse

OwnedSemanticVisitor supplies borrowed_worker_preserves_each_write_and_pending_task, equal_event_traces_have_equal_exact_keys, and shared_child_composition_preserves_original_stream.

Its failure laws retain failed_key_construction_cannot_publish_candidates and key_error_is_not_no_key. Reuse requires the same original leaf writes.

OwnedSynthesizedActions supplies runtime_collection_uses_the_existing_normalized_result and equal_closed_observations_keep_collection_normalization. It also retains the existing inherited-frame and root-cache premises.

ExactCollectionSemanticKey applies to the unchanged collection worker. Its prior source and proof checkpoint are recorded in OwnedClosedSemanticKeys.json.

The new 14788 capture proof supplies the actual original payload and selector observation. Its no-op predicate closure and selector-only guest closure remain required.

No new theorem is needed if the guest helper preserves the original Hash stream and Predicate calls its unchanged worker. Source review and properties must establish this extraction premise.

The old 14701 pass explicitly excluded these two profiles. Do not report that pass as new guest or predicate coverage.

## Finite property oracles

- Compare the shared guest stream with a borrowed, derived-Hash oracle in the original FltNode declaration order. Check every field, duplicate pieces, and None versus Some(empty).
- Compare actual generated AST keys with owned source keys for guest and predicate fields, including Optional states and a closed selector under Scope.
- Vary selector identity independently from spelling. Check free identity and bound coordinates while preserving original pretty-name exclusion.
- Use every original predicate variant with ordered children and domain alternatives. Reuse its existing iterative Hash and lifecycle controls.
- Exercise List, Bag, Set, and Map through DynamicValue::collection. Check normalized order, deduplication, duplicate-key refusal, and retained source order.
- Retain an ordinary-key byte control and portable Source refusal. Test low key capacity, malformed views, and no partial cache publication.

Add these cases to the planned 14788 properties. Do not create a new parser, evaluator, key family, cache framework, or test campaign.
