# Task 14783: exact stored payload records

Status: the four local laws passed before Rust. The implementation draft is authorized. Rust tests remain pending.

The two existing stored-head guard laws remain unchanged. This package supplies only the missing local payload record connection.

## Model boundary

`CompleteStoredPayloadRecords.v` observes one existing positional assembly operation. `Wire` is its mathematical tag and ordered field observation. It is not a new runtime carrier or serializer API.

`Field` distinguishes an already decoded Text, unsigned integer, signed integer, Boolean, or child reference. The existing native scalar decoder must establish that observation first. The model does not bypass native label checks, UTF-8 checks, integer bounds, or canonical decimal checks.

`PayloadRecord` contains the exact guest and predicate record cases. `schema.json` lists every case and field in order. `Rows` preserves reference order and multiplicity. `Absent` and `Present` distinguish optional fields. These cases use the existing positional assembly worker and the existing presence policy.

The two local inverse laws establish both directions at this boundary:

- `local_record_round_trip` restores each record after local encoding.
- `accepted_record_retains_exact_fields` restores the exact tag and field list after successful local decoding.

A bad local width or scalar/reference kind has no decoded record. A wrong but valid tag denotes a different record. The enclosing typed field obligation must reject that record when its role is wrong.

The source laws make the original record connection explicit:

- `guest_source_observation_round_trip` retains the complete capture, selector observation, and declared bounds.
- `predicate_source_observation_round_trip` retains the original variant, each scalar, and each ordered child.

The guest law includes the complete hole and piece lists as child observations. The predicate law includes each actual child predicate. Neither law assumes that a final decoded tree already equals the source. Both laws reconstruct the original local source record from its observation.

The model does not prove a new traversal. The existing occurrence stack must resolve each retained child reference to the exact original child. Source review must check this relation at each assembly site. The two `references_*` lemmas are local list inverses for the Rows case. They do not define another runtime traversal.

The model uses unbounded mathematical integers. Runtime scalar admission still checks the actual u32, usize, and i64 limits before conversion. The model does not claim that every mathematical integer has a Rust representation.

## Exact guest source connection

The unchanged `GuestBodyData` field order is selector_name, category, open_src, body_src, holes, pieces, close_src, position. Each hole retains id, name, optional category, and first_occurrence. Each piece retains its Text or Hole variant and exact range.

The original macro helper `flt_node_from_guest_body` maps these records into `FltNode::from_structural_parts`. That worker creates the selector, computes structural bounds, and validates the node. Task 14788 must reuse that source boundary. This codec does not repeat guest parsing or validation.

The stored guest record retains the FltNode field order. Its ten fields are selector, selector_name, category, open_src, body_src, holes, pieces, close_src, bounds, and position.

`GuestObservation` contains the actual selected variable observation and existing computed bounds. It does not assert that arbitrary capture data passed FltNode validation. It does not reconstruct an OrdVar or FltNode.

## Selector identity and consumers

Moniker 0.5.0 exposes a free UniqueId through its canonical decimal Display implementation. It does not expose a constructor that restores an arbitrary UniqueId. A fresh variable with the same spelling is not the original variable.

The codec therefore retains an exact stored selector observation. A free selector retains its identity and optional pretty name. A bound selector retains depth, slot, and optional pretty name. Optional None and Some(empty) remain different.

The implementation must obtain the free identity from the original UniqueId, not its hash or pretty name. The copied public value retains that scalar through the existing native codec. No identity is minted during stored decoding.

The inspected installed consumers use physical Par and kernel Ground values. `to_kernel_at_sort` admits Par. `reflect_roots` returns Par through positional assembly. The 14785 construction seam returns Par. None of these consumers requests a reconstructed FltNode.

`ground_virtual_term` and `materialize_horn_substitution` preserve the original Ground class. Physical equality retains all payload fields and selector bytes. The separate `parse_and_reflect_flt_template(FltNode)` guest parser is outside this stored decoder contract.

A bound selector remains an auxiliary field. Its admission checks the current frame, depth, and slot. It receives no nominal sort. Only the existing Scope branch creates a frame. The new codec does not close or open variables.

## Predicate connection

The eight original variants remain RelationQuery, Quantified, AcMatch, And, Or, Not, Implies, and Top. Their field order matches the original enum.

Quantifier retains ForAll or Exists. QuantifiedDomain retains Named, Bounded, or Enumerated. PredArg retains Var, IntLit, or StringLit. Argument and enumerated-domain lists retain order and duplicates.

Predicate transport remains passive. It does not evaluate a relation, substitute a name, normalize a Boolean expression, or infer a nominal sort.

## Reuse and limits

The exact G01 receipt pins NativeReflectionCodec and FltSelectorBinding. Native scalar inverse applies only after its stated bounds and canonical input conditions. FltSelectorBinding supplies selector-only close and unchanged payload semantics.

No checked ReflectedLocalAssembly receipt was found in the bounded review. This package records its source hash but claims no checked assembly theorem. The existing assembly worker remains a direct source correspondence obligation. The new local inverse proves the added record cases only.

The existing CompleteStoredHeadAdmission proof supplies layout and field guards. Existing stored-field worklist and refusal laws supply their stated frame, completion, and atomic refusal premises. This package adds no allocation, traversal, or evaluator theorem.

## Finite implementation and properties

Extend the existing reflected stored-field branch and StoredFieldHead branch with these record observations. Keep record tags distinct from Scope, Bound, outer-layout, and Optional-field heads. Use the existing native scalar and positional assembly workers.

Do not add a public PayloadRecord tree. Production tasks retain borrowed child references on the existing stack. A decoded guest result is a stored observation, not a reconstructed runtime FltNode.

Three 64-case properties cover the new branches:

1. `generated_guest_payload_records_preserve_original_observation` uses the original FltNode constructor and selector close worker as source oracles.
2. `generated_predicate_payload_records_preserve_original_variants` covers every predicate, domain, quantifier, and argument case with ordered children.
3. `generated_payload_records_refuse_malformed_or_unpaid_output` checks late shape, scalar, bounds, budget, and observed-cancellation failures.

The existing complete-adoption properties must also check auxiliary bound selectors under actual frames. They must preserve the same physical Ground through C(f)-to-D(f) forwarding.

The checked local gate permits the approved Rust draft. Task 14787 supplies the unchanged shared record definitions.

## Checked result

Attempt 4 passed on December 3, 2026. The four assumption reports were closed, and the independent kernel check passed. The command took 14.62 seconds under 512 MiB with swap disabled.

Receipt: `formal/rocq/rewrite_extension/evidence/20261203-stored-payload-records-r1/proof-before-rust.json`.

Model SHA256: `0e2172240c06dfec027aeb429cc6be2b3efdb269b433fb60bca68c40befb49f6`. Input manifest SHA256: `ce26fb3382bdb8364c4b9dd59a9ecb4d09cafab5b8f0e569ca342965e55c087a`.

Attempts 1 and 2 stopped at binder-name errors. Attempt 3 stopped at an induction-premise script error. The statements and encoding did not change. Each failed attempt retains its exact model, input manifest, receipt, and logs.

This result update leaves the checked input manifest unchanged. Its hashes name the exact files used by attempt 4. The updated result map and work log are later evidence.

Task 14787 completed the shared-record prerequisite at commit `6314fe64`. The three payload properties are drafted and await the shared Rust checks. No Rust result or complete traversal theorem is claimed.

## Production draft correspondence

The draft uses `StoredPayloadTag` for exact tags, widths, and ordered child roles. It adds no persistent payload tree.

`Quantified.domain` uses `Optional(Domain)`. This preserves the original absent domain and an explicitly present empty domain.

Native scalar encoding and borrowed decoding reuse the existing literal bodies. Destination checks retain u32, u64, usize, and i64 bounds.

Free selectors retain identity and pretty name. Bound selectors retain depth, slot, and pretty name. The existing frame walker checks their lexical coordinates.

Guest payloads remain auxiliary. Predicate fields retain their declared Opaque guard sort. Neither path substitutes Text for a record.

The existing occurrence stack and typed worklist check every child. A local error, resource refusal, or observed cancellation prevents complete publication.

The six mapped properties remain pending. Progress 31808 records the source corrections. The implementation source index identifies the draft separately from immutable proof inputs.

Before structural readback, the existing typed worker validates the original complete root once. This retains enclosing frames and rejects malformed payload or collection children.

The stage absorbs work on success and refusal. Existing assembly reservations retain separate payload-byte charges. Progress 31814 records this finite correction.
