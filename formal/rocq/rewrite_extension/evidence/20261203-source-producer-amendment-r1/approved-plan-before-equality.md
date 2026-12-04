# 14785: MLam production and nominal free references

Status: prior-formal plan for review. No Rust changes or proof run.

## Existing ownership

Task 14785 requires actual Lam/MLam, Apply/MApply, captured references, and copied public values.
The relevant 14586 and 14682 child trees contain no separate MLam or nominal-free component.
Completed 14702 supplies Apply/MApply/Lam. Completed 14734 supplies Scope/Bound framing.
Tasks 14783 and 14788 supply complete physical payloads and original retained captures.
Their current changes do not supply these two missing producer connections.
Keep this work within 14785 unless the root assigns a finite supporting child.
Do not change beta task 12365, portable source refusal, or the semantic machine artifact family.

## A. Actual MLam producer

Append one MLam pass after the complete existing Lam pass in `synthetic.rs::build_per_category_rules`.
Use the same HOL-demand, variable-admission, category lookup, and category declaration order.
Appending preserves every existing category-local row index and its role receipt.
Each new row has the existing home category as both domain and codomain.
Do not infer additional cross-category parser productions from metadata-only variant slots.

The recipe is `MultiAbstraction(x,p,home,home)` with syntax `^ [ Sep(x,",") ] . { p }`.
`BinderList` rejects a bare parameter reference. The existing separator branch accepts zero or more names.
Its `allow_empty=true` and `allow_multi=true` policy is at `binder/rule.rs:598`.
The original display emits the same ordered bracketed roster, including an empty roster.
Keep duplicates and original name order. Keep Optional wrappers separate from this nonoptional synthetic Scope.

Minimal source sites:

- `prattail/src/wpda_rule_analysis/synthetic.rs`: append MLam role, parameter recipe, and admitted pass.
- `authored_normalization.rs`: extend the existing parameter materializer with the original multiple abstraction constructor.
- `macros/src/gen/runtime/wpda_codegen/synthetic.rs`: materialize the same recipe into the original `TermParam::MultiAbstraction`.
- Both materializers retain `Arrow(MultiBinder(Base(home)),Base(home))`. This is the original explicit multiple-binder marker.
- `prattail/src/wpda_owned/semantic_roster.rs`: map the exact role to the existing `Variant::MLam(home)` tag and Scope field.
- `actions/provider.rs`: extend `prepare_synthetic` and its existing lambda action branch. Check BinderList, body category, paths, and multiple Scope.
- Reuse `provider/retained.rs::pattern(names,true,Category(home),get_or_create_var)` once. Do not create another interner or pattern worker.
- `grammar-core/src/runtime_source.rs`: append `RuntimeSourceHead::MLam { domain }`.
- `grammar-core/src/dynamic.rs` and `prattail/src/wpda_owned/semantic_keys.rs`: add only the matching head observation. Preserve all prior role bytes.
- `installed_flt/source_publication.rs`: select the existing generated MLam layout by exact source row and role.

The result has one selected Scope, its ordered actual binder identities, and the unchanged body source.
It has no fabricated Core production or constructor. The existing table producer supplies its exact Function sort and layout position.
Audit exhaustive matches and update existing recipe controls mechanically. Do not change their original-row or failure oracles.

Existing scope, interner, source schedule, selector, field-layout, admission, and publication laws remain reusable.
`OwnedSynthesizedActions` has no MLam role, so its Lam construction theorem does not prove this extension.
`SyntheticRuleProjection` and `AuthoredSyntheticMaterialization` also lack the new parameter recipe.

Only two local conclusions are needed before these Rust edits:

1. The appended recipe preserves the old row prefix and materializes the exact multiple parameter, separator syntax, home, and role.
2. Exact row authorization plus the existing multiple-pattern result publishes the same ordered roster/body, one multiple Scope, and no production identity.

Use the existing fallible admission worker. Do not reprove its budget, first-error, or private-publication laws.
The local materializer statement must retain binder/body/domain/codomain resolution order and the actual MultiBinder child edge.
It must not assume a completed source result as its premise.

## B. Nominal free-reference transport

The selected view already supplies the actual `FreeVar`, physical category, and current closed observation.
`RuntimeSourceView::selector` has already applied the original frame worker.
Only a reference that remains free reaches this branch. Do not perform another close operation.

Add `ReflectedStoredField::Free { sort: u32 }` and `StoredFieldHead::Free { sort: TheorySortId }`.
Use a distinct appended stored-head tag. Preserve existing tag bytes and the existing framed domain.
The public label is versioned and includes the exact nominal sort, for example `^free/1/<sort>`.
The two physical children use the existing U64 identity and Optional(Text) roles.
Preserve `None` versus an empty pretty name. Use the actual UniqueId observation already used by the guest selector emitter.
UniqueId Display exposes its numeric identity. Pretty spelling, Debug output, pointers, and fresh variables are not identity substitutes.

The public sort is necessary. A copied free reference has no lexical frame that can recover its original nominal sort.
Copied admission must compare the encoded sort with the requested exact sort.
The source publisher takes that sort from the checked field/layout or exact root context, never from CategoryId alone for a Function.
Preserve the existing physical category checks through the selected field's original category observation.
The encoded value is a complete stored free atom. It is not an ambient-binding lookup or a claim of reconstructed Moniker identity.

Minimal source sites:

- `rholang-codegen/src/reflected_codec.rs`: canonical label, width two, and scalar-child marker checks.
- `dovetail-runtime/src/semantic_transition_kernel.rs`: shared head decode/encode/sizing, exact sort check, and two existing payload obligations.
- `rholang-runtime/src/installed_flt.rs`: existing physical input/readback branches and `reflected_stored_head` mapping.
- `installed_flt/source_publication.rs` and its existing payload helper: emit the actual free observation through the same local assembly fold.

Use the existing nominal worklist and payload scalar checks. Free retains the incoming frame. Only Scope pushes a frame.
Keep the full physical Ground value through equality, substitution, materialization, and copied readback.
The free node remains an inert object value, not a Horn query variable or an executable value.
Its scalar children have the existing true marker. This agrees with the original reflected `^free` marker policy.
No new table, ambient registry, image version, source tree, or serializer is required.
Do not change existing semantic-key normalization for source variables or claim that physical equality replaces that policy.

The existing auxiliary SelectorFree record proves the scalar observation connection, but it cannot supply the nominal term discriminator.
`RewriteExpectedScopeTyping` requires an ambient identity lookup for free references. That premise is absent here, so do not cite its free theorem.

Only two local conclusions are needed before these Rust edits:

1. Source free observation, public field decoding, and kernel head encoding retain the exact sort, identity, optional pretty name, and two-child order.
2. Successful copied Free admission uses that exact requested sort and scalar roles while preserving the incoming frame. A mismatch returns no admitted root.

Reuse native scalar inverses, record framing, the existing typed worklist, and the checked atomic publication fold.
Do not reprove traversal, kernel materialization, equality, source closure, or scalar conversion.

## Finite property mapping

Extend the four already planned 14785 properties. Use actual installed parsing and construction rights.
Add only small worker properties where they provide an independent producer or malformed-byte oracle.

| Existing property | Required controls |
| --- | --- |
| `generated_installed_function_publication_preserves_outer_roles` | Parse `^[].{body}`, one binder, ordered multiple binders, and repeated names. Compare original multiple-pattern identities and closure coordinates. Retain MLam outer layout, multiple flag, exact Function sort, body, and copied Par. Keep existing Lam/Apply/ordered MApply controls. |
| `generated_installed_source_publication_preserves_complete_fields` | Publish free references from real parser results. Retain identity, optional pretty name, physical category, exact nominal sort, and full C(f)->D(f) forwarding. Compare the observed source and copied public record directly. |
| `generated_installed_source_publication_rejects_wrong_context` | Change the role/row, body category, public Free sort, owner, scalar width, canonical scalar spelling, or child count. Require whole-operation refusal. Equal spelling with distinct actual identities must remain distinct physical values. |
| `generated_installed_source_publication_accounts_all_stages` | Preserve original synthesis refusal order. Charge the additional recipe, source observations, identity/scalar encoding, and final typed admission through existing budgets. Test exact/one-under limits and observed cancellation with no partial Par. |

Completion requires all original publication coverage plus these actual producer paths.
Metadata-only MLam rows and hand-assembled public Free fixtures cannot satisfy completion.
The current 14783/14788 Rust results remain separate prerequisites. This plan does not claim those results or close 14785.
