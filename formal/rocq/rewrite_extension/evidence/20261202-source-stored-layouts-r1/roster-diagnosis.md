# Task 14781: R2 source roster refusals

The three failed properties reach two distinct refusals. The base Scope fixture is valid.

## Evidence

The diagnostic uses the exact compiled `mettail-elab`, `prattail`, `grammar-core`, and `ast` dependency graph from R2.
It compiles only a small NODE probe and a diagnostic copy of the existing roster reader.
The reader copy adds row and refusal logs. It does not change classification.
The probe also calls the unchanged library reader. Both readers return the same result for all 16 cases.

- Memory limit: 2 GiB, no swap.
- Compile exit: 0. Run exit: 0. Total time: 1.115 seconds.
- Cargo runs: none. MTL edits: none.
- Log: `roster-probe/run.log`.
- Log SHA256: `9d81305a8a2eaec3888bb27daaff50f8931e3817405d996741b047853baffe8e`.
- Receipt: `roster-probe/receipt.json`.
- Receipt SHA256: `2d2500c52f6be47b378929c69687e48dddc9ae8dce3e9c1974a463f248668b2a`.

## Heterogeneous authored Map

`TypedMap` uses the authored type `Map(Name0, Expr0)`. The original selected field worker rejects this shape.
`binder_action_fields.rs:570` requires equal key and value category identities for an authored Map field.
Otherwise, the worker returns `FieldShapeTag::Unmodelled`.
`semantic_roster.rs:341` rejects that result. The refusal returns through line 733 for engine row 2 in category 0.

The existing `field_shape_gate_preserves_physical_kinds_identity_and_presence` property covers the same refusal as kind 5.
Its kind 4 covers the admitted homogeneous Map.

This restriction does not apply to the distinct generated native Literal recipe.
The probe admits all five native collection rows, including unequal Map and PathMap key/value categories.
Those rows admit when the invalid authored row is absent or uses `Map(Expr0, Expr0)`.

The proposed fixture correction uses homogeneous `TypedMap` for the positive authored case.
It keeps unequal native maps and their exact key-projection assertions.
It also keeps a negative authored heterogeneous Map case, so the existing refusal remains visible.
No classifier change is proposed for this case.

## Repeated flat Ident occurrence

The Ident fixture admits with one Holder occurrence. It fails with a second occurrence of the same production.
`semantic_roster.rs:689` inserts the flat entry by `(category, constructor)`.
Line 696 refuses a duplicate key before the source rows can be emitted.
Each authored occurrence already has its own semantic tag and engine coordinate.
The source map can represent those distinct rows exactly.

This is a source-roster defect. The original declaration and occurrence roster validate.
The refusal comes from the optional flat projection, which cannot identify the correct occurrence tag.

The proposed repair keeps every source row and omits ambiguous entries from the flat constructor map.
All repetitions must remain ambiguous, including the third and later occurrences.
The derivation without source observations must retain its existing duplicate refusal.
The repair must not choose the first or last tag for a flat value.

`semantic_keys.rs:670` checks exact engine authority and reads `source_rules` for source values.
The independent flat path requires `constructors` at lines 234 and 699.
An omitted ambiguous flat entry therefore preserves the existing flat lookup refusal.

The nominal-field property must retain repeated Ident occurrences and check every source row.
It must also check that the ambiguous flat key is absent and the no-source derivation still refuses.

## Existing proof premises

The task's checked reuse receipts remain the authority. No proof rerun occurred.
`OwnedSemanticVisitor.roster_preserves_order_and_callback_state` preserves the complete original variant roster.
`InstalledArgumentJoin` preserves complete occurrence order and source associations.
`RewriteFieldProvenance` preserves the actual selected physical fields.
The Map correction uses the original field-shape gate without a new accepted shape.
The duplicate repair preserves occurrence-indexed source rows and refuses ambiguous flat observations.

The base repeated Scope fixture and all five BNF collection fixtures admit, including repeated BNF occurrences.
No BNF or Scope correction is proposed.

## Status

This note is a diagnosis and proposed correction. No correction patch has been written.
The parent must review the production repair before a Rust draft.
The tracker update is pending because MCP timed out and the CLI reported that the service was not ready.
