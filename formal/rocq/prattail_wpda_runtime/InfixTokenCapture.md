# Inline token captures in postfix rules

The shared infix projection retains the token kind and optional binding name from an inline capture.
The postfix classifier uses the existing `MixfixPart` capture fields.
An inline capture advances the syntax cursor without consuming a declared parameter.
The existing runtime consumes the token and retains its text for the semantic action.

Both macro grammar rules and installed grammar rules use this projection.
The correction applies to built-in and custom token kinds.
It has no language-specific branch.

The proof extends `InfixClassifierProjection.v` with the exact capture observation.
`InfixTokenCapture.v` specifies only the added classifier step.
It reuses `MixfixDescriptorProjection.MixfixPart` and the binder naming convention.
The proof does not establish general parser correctness or extraction of Rust from Rocq.

| Formal law | Implementation property |
|---|---|
| `token_capture_projection_exact` | `inline_capture_payload_and_buffer_are_exact` |
| `token_capture_projection_injective` | `inline_capture_payload_and_buffer_are_exact` |
| `token_capture_keeps_its_position` | `inline_capture_payload_and_buffer_are_exact` |
| `capture_part_exact` | Both capture properties |
| `capture_name_reuses_binder_convention` | Both capture properties |
| `capture_updates_only_syntax_cursor` | `inline_capture_sequence_preserves_declared_parameters` |
| `capture_appends_exact_part_without_changing_prefix` | `inline_capture_sequence_preserves_declared_parameters` |

The properties use the macro reader and the installed grammar reader.
They compare complete descriptors, including captures, literal runs, declared operands, and repetitions.
The position controls also check unsupported leading captures and preserve the existing declared `Ident` case.
The existing baseline tests cover rules without inline captures.

The primary DDL property `graph_headers_keep_bases_order_and_duplicates` exercises named and unnamed graph blocks.
It checks explicit and implicit bases, empty and nonempty rule lists, field order, and duplicate entries.
The complete Theory fixture checks composition with recursive fields and typed equations.

The proof compile, assumption queries, and independent kernel check passed before the Rust correction.
The evidence is in `evidence/20261105-inline-capture-r1`.
The 24 assumption queries include seven added laws and the existing projection laws.
The kernel check also covers the affected authored, atomic, collection, and unary projection models.

Run the focused classifier tests with:

```sh
cargo test -p macros --lib wpda_codegen::infix::tests -- --test-threads=1
```

Run the primary DDL properties with:

```sh
cargo test -p languages --no-default-features --features rholang,strategies,rho-codegen,dovetail-codegen --test rholang_ddl_extension -- --test-threads=1
```

The focused macro checks passed all 40 tests, including capture transport, quotation boundaries, and source profiles.
The generated DDL checks passed all nine extension tests, 38 legacy tests, and one finite-strategy test.
The [execution receipt](../rewrite_extension/evidence/20261105-ddl-grammar-r1/results.json) records exact commands, source hashes, counts, and logs.

The synthetic materializers preserve the same capture fields in both interfaces.
The owned materializer interns the kind before the optional binding.
It retains an absent binding and creates no operation node for a capture.
Existing name enrollment and publication laws cover admission failures.

Four transport laws were checked before these consumer changes:

- `token_recipe_keeps_exact_kind_and_binding`
- `token_syntax_keeps_exact_handles_without_operation_node`
- `unbound_token_resolves_only_kind`
- `bound_token_resolves_kind_before_binding`

The property `synthetic_capture_transport_preserves_names_order_and_admission` covers these laws and failure at every admission event.
It compares the macro and owned representations with the source fields.
The transport evidence is in the `consumer-*` files of the same evidence directory.

The optional quotation certificate retains its previous exclusion of inline captures.
This exclusion does not reject a grammar rule or remove its ordinary parser route.
The existing `quoted_bind_rows_preserve_rule_associations` property checks both conditions.
Named DDL graphs use the same source and result category, so this certificate does not apply.
