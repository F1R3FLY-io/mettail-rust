From Stdlib Require Import List PeanoNat Lia NArith.
From IntegratedRewrite Require Import RewriteProjectionRowChecks RewriteStructuralScopeReadback.
Import ListNotations.
Module W := RewriteProjectionRowChecks.RewriteProjectionRowChecks.
Module Q := RewriteProjectionRowChecks.Q.
Module A := RewriteProjectionRowChecks.A.
Module C := RewriteProjectionRowChecks.C.
Module P := RewriteProjectionRowChecks.P.
Module R := RewriteProjectionRoots.RewriteProjectionRoots.
Module B := RewriteProjectionRowChecks.B.
Module G := RewriteProjectionRows.A.
Module O := RewriteProjectionRows.O.
Module L := RewriteStructuralScopeReadback.RewriteStructuralScopeReadback.
Module T := RewriteStructuralScopeReadback.T.
Module F := RewriteStructuralScopeReadback.F.
Module V := RewriteProjectionRowChecks.V.
Module S := RewriteProjectionRowChecks.S.
Module D := RewriteProjectionRowChecks.D.

Module RewriteCanonicalFieldReadback.

Definition DecodedSourceField roots base projection source compiled :=
  exists mapped,
    R.FieldReferencesMapped (R.SourceRoots roots) source mapped /\
    P.compile_field base projection mapped = Some compiled /\
    P.decode_field base projection compiled = Some mapped /\
    forall candidate, R.FieldReferencesMapped (R.SourceRoots roots) candidate mapped -> candidate = source.

Theorem decoded_source_fields_have_one_exact_canonical_origin : forall roots base projection compiled left right,
  DecodedSourceField roots base projection left compiled ->
  DecodedSourceField roots base projection right compiled -> left = right.
Proof.
  intros roots base projection compiled left right
    [mapped [Hleft [Hcompile [Hdecode Hunique]]]]
    [other [Hright [Hother_compile [Hother_decode Hother_unique]]]].
  assert (other = mapped) by congruence. subst other. symmetry. apply Hunique. exact Hright.
Qed.

Theorem decoded_variable_fields_retain_their_original_coordinates : forall roots base projection variable compiled,
  DecodedSourceField roots base projection (C.VariableField variable) compiled ->
  P.decode_field base projection compiled = Some (C.VariableField variable).
Proof.
  intros roots base projection variable compiled [mapped [Hmapped [Hcompile [Hdecode Hunique]]]].
  pose proof (R.variable_coordinates_are_never_arena_references _ _ _ Hmapped) as Hequal.
  subst mapped. exact Hdecode.
Qed.

Theorem decoded_scope_fields_recover_the_original_body_through_source_roots :
  forall roots base projection domain arity body compiled,
  DecodedSourceField roots base projection (C.ScopeRef domain arity body) compiled ->
  exists machine_body,
    R.SourceRoots roots body = Some machine_body /\
    P.decode_field base projection compiled = Some (C.ScopeRef domain arity machine_body) /\
    forall candidate,
      R.FieldReferencesMapped (R.SourceRoots roots) candidate (C.ScopeRef domain arity machine_body) ->
      candidate = C.ScopeRef domain arity body.
Proof.
  intros roots base projection domain arity body compiled [mapped [Hmapped [Hcompile [Hdecode Hunique]]]].
  destruct (R.scope_transport_changes_only_the_body_reference _ _ _ _ _ Hmapped)
    as [machine_body [Hroot Hequal]]. subst mapped.
  exists machine_body. split; [exact Hroot|]. split; assumption.
Qed.

Definition selected_layout declaration :=
  G.semantic_adapter_layout (Q.signature_layout declaration) (map Q.erase_schema (Q.signature_fields declaration)).

Theorem selected_layout_retains_every_exact_schema_position : forall declaration position schema,
  nth_error (Q.signature_fields declaration) position = Some schema ->
  nth_error (G.adapter_fields (selected_layout declaration)) position = Some (Q.erase_schema schema).
Proof. intros. unfold selected_layout. cbn. rewrite nth_error_map, H. reflexivity. Qed.

Definition FieldBlockReadback emitted roots index declaration projection source_fields position field schema :=
  exists observation before_nodes before_roots field_before field_after suffix root later_nodes later_roots
    before_children after_children compiled parent mapped_fields mapped,
    nth_error (Q.machine_fields projection) position = Some observation /\
    Q.FieldCompatible position (length (Q.signature_fields declaration)) schema observation /\
    nth_error (G.adapter_fields (selected_layout declaration)) position = Some (Q.erase_schema schema) /\
    length before_roots = index /\ roots = before_roots ++ root :: later_roots /\
    emitted = before_nodes ++ suffix ++ later_nodes /\
    nth_error (before_nodes ++ suffix) root = Some parent /\
    suffix = (field_before ++ P.compiled_field_nodes compiled ++ field_after) ++ [parent] /\
    P.machine_node_children parent = before_children ++ P.compiled_parent_children compiled ++ after_children /\
    nth_error mapped_fields position = Some mapped /\
    Forall2 (R.FieldReferencesMapped (R.SourceRoots before_roots)) source_fields mapped_fields /\
    R.FieldReferencesMapped (R.SourceRoots before_roots) field mapped /\
    P.compile_fields (length before_nodes)
      (firstn position (P.projection_fields (Q.abstract_row projection))) (firstn position mapped_fields) =
      Some (field_before, before_children) /\
    P.compile_field (length before_nodes + length field_before) (Q.observed_projection observation) mapped = Some compiled /\
    P.decode_field (length before_nodes + length field_before) (Q.observed_projection observation) compiled = Some mapped /\
    DecodedSourceField before_roots (length before_nodes + length field_before)
      (Q.observed_projection observation) field compiled.

Theorem a_materialized_source_field_has_its_actual_block_and_unique_canonical_readback :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    sources emitted roots chunks concrete index source declaration projection position field schema,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error sources index = Some source ->
  Q.SelectedProjectionRow context (fst source) declaration projection ->
  nth_error (C.node_fields (snd source)) position = Some field ->
  nth_error (Q.signature_fields declaration) position = Some schema ->
  Q.HeaderMatches declaration (C.node_op (snd source)) /\
  FieldBlockReadback emitted roots index declaration projection (C.node_fields (snd source)) position field schema.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete index source declaration projection position field schema
    [Hselected Hmaterialized] Hsource Hrow Hfield Hschema.
  destruct (Q.selected_prefix_keeps_the_exact_row_context_for_every_source
    Grammar Bindings context sources emitted roots index source Hselected Hsource)
    as [projected [actual_declaration [actual_projection [Hprefix [Hactual_row [Hheader Hprojected]]]]]].
  destruct (Q.selected_rows_are_determined_by_their_context_and_index
    Grammar Bindings context (fst source) actual_declaration actual_projection declaration projection Hactual_row Hrow)
    as [Hdeclaration Hprojection]. subst actual_declaration actual_projection.
  destruct (A.every_existing_source_position_has_its_exact_compilation_prefix
    projected emitted roots index (Q.abstract_row projection) (snd source) Hprefix Hprojected)
    as [before_nodes [before_roots [mapped_fields [suffix [root [later_nodes [later_roots
      [Hbefore [Hcount [Hroots [Hnodes [Hroot [Hmapped Hcompile]]]]]]]]]]]]].
  destruct (Q.selected_field_positions_retain_full_source_metadata
    Grammar Bindings context (fst source) declaration projection position schema Hrow Hschema)
    as [observation [Hobservation [Hcompatible [Hprojection Hlayout]]]].
  pose proof (Q.actual_field_checks_derive_the_existing_decoder_validity _ _ _ _ Hcompatible) as Hvalid.
  destruct (R.compiled_node_appends_its_main_root_after_every_auxiliary _ _ _ _ _ Hcompile)
    as (auxiliaries & children & Hfields & Hsuffix & Hroot_position).
  destruct (R.source_field_provenance_composes_with_existing_decoder before_roots
    (C.node_fields (snd source)) mapped_fields (length before_nodes)
    (P.projection_fields (Q.abstract_row projection)) auxiliaries children position field
    (Q.observed_projection observation) Hmapped Hfields Hfield Hprojection Hvalid)
    as (mapped & field_before & field_after & before_children & after_children & compiled &
      Htransport & Hmapped_position & Hcompiled_prefix & Hcompiled & Hdecoded & Hauxiliaries & Hchildren).
  set (parent := P.machine_node
    (P.project_main_operator (P.projection_main_template (Q.abstract_row projection)) (C.node_op (snd source)))
    children (P.projection_canonicalize (Q.abstract_row projection))).
  split; [exact Hheader|].
  exists observation, before_nodes, before_roots, field_before, field_after, suffix, root, later_nodes, later_roots,
    before_children, after_children, compiled, parent, mapped_fields, mapped.
  split; [exact Hobservation|]. split; [exact Hcompatible|]. split; [exact Hlayout|].
  split; [exact Hcount|]. split; [exact Hroots|]. split; [exact Hnodes|]. split.
  - rewrite Hsuffix, Hroot_position. rewrite nth_error_app2; [|lia].
    replace (length before_nodes + length auxiliaries - length before_nodes) with (length auxiliaries) by lia.
    rewrite nth_error_app2; [|lia]. rewrite Nat.sub_diag. reflexivity.
  - split; [rewrite Hsuffix, Hauxiliaries; reflexivity|]. split; [exact Hchildren|].
    split; [exact Hmapped_position|]. split; [exact Hmapped|].
    split; [exact Htransport|]. split; [exact Hcompiled_prefix|].
    split; [exact Hcompiled|]. split; [exact Hdecoded|]. exists mapped. split; [exact Htransport|].
    split; [exact Hcompiled|]. split; [exact Hdecoded|]. intros candidate Hcandidate.
    eapply R.injective_reference_transport_retains_the_entire_source_field;
      [eapply R.every_projection_prefix_has_an_injective_source_map; exact Hbefore|exact Hcandidate|exact Htransport].
Qed.

Theorem checked_image_and_raw_nodes_supply_every_actual_field_readback :
  forall Grammar Bindings RawNode (context : Q.ProjectionContext Grammar Bindings)
    (raw_operator : RawNode -> nat) (raw_payload : RawNode -> option C.Scalar)
    (raw_fields : RawNode -> list C.Field) raw orders,
  W.ImageChecks context orders -> V.RawArenaChecks context raw_operator raw_payload raw_fields raw ->
  exists sources emitted roots chunks concrete,
    S.RosterReification context raw_operator raw_payload raw_fields raw sources /\
    D.ArenaAdmission context sources /\ A.ArenaMaterialization context sources emitted roots chunks concrete /\
    forall index source declaration projection position field schema,
      nth_error sources index = Some source ->
      Q.SelectedProjectionRow context (fst source) declaration projection ->
      nth_error (C.node_fields (snd source)) position = Some field ->
      nth_error (Q.signature_fields declaration) position = Some schema ->
      Q.HeaderMatches declaration (C.node_op (snd source)) /\
      FieldBlockReadback emitted roots index declaration projection (C.node_fields (snd source)) position field schema.
Proof.
  intros Grammar Bindings RawNode context raw_operator raw_payload raw_fields raw orders Himage Hraw.
  destruct (W.checked_local_image_and_raw_nodes_construct_the_existing_concrete_arena
    _ _ _ _ _ _ _ _ _ Himage Hraw)
    as (sources & emitted & roots & chunks & concrete & Hreified & Hadmitted & Hmaterialized).
  exists sources, emitted, roots, chunks, concrete.
  split; [exact Hreified|]. split; [exact Hadmitted|]. split; [exact Hmaterialized|].
  intros. eapply a_materialized_source_field_has_its_actual_block_and_unique_canonical_readback; eauto.
Qed.

Theorem actual_variable_block_composes_with_existing_lexical_reference_readback :
  forall roots base template compiled category_sorts sorts maximum_depth frames ambient ambient_lookup
    arena schemas parent position canonical variable reference,
  DecodedSourceField roots base (P.ProjectVariable template) (C.VariableField variable) compiled ->
  nth_error arena parent = Some canonical ->
  nth_error (C.node_fields canonical) position = Some (C.VariableField variable) ->
  O.ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas parent position reference ->
  L.ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference.
Proof.
  intros roots base template compiled category_sorts sorts maximum_depth frames ambient ambient_lookup
    arena schemas parent position canonical variable reference Hdecoded Hcanonical Hfield Hreference.
  split; [|exact Hreference]. exists canonical, (C.VariableField variable).
  split; [exact Hcanonical|]. split; [exact Hfield|].
  eapply decoded_variable_fields_retain_their_original_coordinates; exact Hdecoded.
Qed.

Theorem original_scope_node_readback_retains_canonical_body_and_actual_mapped_decode :
  forall roots base template compiled codecs declaration canonical typed position schema domain arity body,
  DecodedSourceField roots base (P.ProjectScope domain template) (C.ScopeRef domain arity body) compiled ->
  G.decode_typed_node codecs (selected_layout declaration) canonical = Some typed ->
  nth_error (Q.signature_fields declaration) position = Some (Q.SchemaScope schema) ->
  domain = O.scope_domain schema ->
  nth_error (C.node_fields canonical) position = Some (C.ScopeRef domain arity body) ->
  exists machine_body,
    R.SourceRoots roots body = Some machine_body /\
    P.decode_field base (P.ProjectScope domain template) compiled = Some (C.ScopeRef domain arity machine_body) /\
    nth_error (G.typed_node_fields typed) position = Some (G.TypedScope domain arity body) /\
    forall candidate,
      R.FieldReferencesMapped (R.SourceRoots roots) candidate (C.ScopeRef domain arity machine_body) ->
      candidate = C.ScopeRef domain arity body.
Proof.
  intros roots base template compiled codecs declaration canonical typed position schema domain arity body
    Hdecoded Htyped Hschema Hdomain Hfield.
  destruct (decoded_scope_fields_recover_the_original_body_through_source_roots _ _ _ _ _ _ _ Hdecoded)
    as [machine_body [Hroot [Hdecode Hunique]]].
  exists machine_body. split; [exact Hroot|]. split; [exact Hdecode|]. split; [|exact Hunique].
  eapply L.whole_node_readback_retains_its_typed_scope; [exact Htyped| |exact Hfield].
  pose proof (selected_layout_retains_every_exact_schema_position _ _ _ Hschema) as Hlayout.
  cbn in Hlayout. rewrite Hdomain. exact Hlayout.
Qed.

Theorem selected_variable_field_retains_actual_decode_typed_position_and_lexical_typing :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) index declaration projection
    category_sorts sorts maximum_depth frames ambient ambient_lookup arena parent position canonical
    category variable reference roots base template compiled codecs typed contract literals,
  Q.SelectedProjectionRow context index declaration projection ->
  Q.UniqueOperatorPairs (Q.context_signature context) -> Q.HeaderMatches declaration (C.node_op canonical) ->
  C.well_formed_arena arena -> nth_error arena parent = Some canonical ->
  nth_error (C.node_fields canonical) position = Some (C.VariableField variable) ->
  nth_error (Q.signature_fields declaration) position = Some (Q.SchemaVariable category) ->
  O.CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference ->
  DecodedSourceField roots base (P.ProjectVariable template) (C.VariableField variable) compiled ->
  G.decode_typed_node codecs (selected_layout declaration) canonical = Some typed ->
  O.ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup arena
    (Q.reference_schema_lookup (Q.context_signature context)) parent position reference /\
  P.decode_field base (P.ProjectVariable template) compiled = Some (C.VariableField variable) /\
  nth_error (G.typed_node_fields typed) position = Some (G.TypedVariable variable) /\
  T.RegisteredTyped sorts contract literals (O.lexical_scope frames ambient)
    (F.Bound reference) (F.binder_category reference).
Proof.
  intros Grammar Bindings context index declaration projection category_sorts sorts maximum_depth frames ambient ambient_lookup
    arena parent position canonical category variable reference roots base template compiled codecs typed contract literals
    Hrow Hunique Hheader Harena Hcanonical Hfield Hschema Hview Hdecoded Htyped.
  assert (Hreference : O.ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup arena
    (Q.reference_schema_lookup (Q.context_signature context)) parent position reference).
  { eapply Q.selected_variable_schema_supplies_the_existing_reference_relation; eauto. }
  assert (Hreadback : L.ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena
    (Q.reference_schema_lookup (Q.context_signature context)) parent position base template compiled reference).
  { eapply actual_variable_block_composes_with_existing_lexical_reference_readback; eauto. }
  split; [exact Hreference|]. split.
  - eapply decoded_variable_fields_retain_their_original_coordinates; exact Hdecoded.
  - split.
    + eapply L.whole_node_readback_retains_its_typed_variable; [exact Htyped| |exact Hfield].
      exact (selected_layout_retains_every_exact_schema_position _ _ _ Hschema).
    + eapply L.checked_variable_readback_derives_registered_typing; exact Hreadback.
Qed.

Theorem selected_scope_field_retains_actual_decode_canonical_body_and_lexical_frame :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) index declaration projection
    category_sorts sorts arena limits frames ambient roster parent position canonical schema domain arity body extended
    roots base template compiled codecs typed,
  Q.SelectedProjectionRow context index declaration projection ->
  Q.UniqueOperatorPairs (Q.context_signature context) -> Q.HeaderMatches declaration (C.node_op canonical) ->
  C.well_formed_arena arena -> nth_error arena parent = Some canonical ->
  nth_error (C.node_fields canonical) position = Some (C.ScopeRef domain arity body) ->
  nth_error (Q.signature_fields declaration) position = Some (Q.SchemaScope schema) ->
  O.ScopeView category_sorts sorts arena schema limits frames ambient roster (C.ScopeRef domain arity body) body extended ->
  DecodedSourceField roots base (P.ProjectScope domain template) (C.ScopeRef domain arity body) compiled ->
  G.decode_typed_node codecs (selected_layout declaration) canonical = Some typed ->
  exists machine_body body_node,
    R.SourceRoots roots body = Some machine_body /\
    P.decode_field base (P.ProjectScope domain template) compiled = Some (C.ScopeRef domain arity machine_body) /\
    nth_error (G.typed_node_fields typed) position = Some (G.TypedScope domain arity body) /\
    (forall candidate, R.FieldReferencesMapped (R.SourceRoots roots) candidate (C.ScopeRef domain arity machine_body) ->
      candidate = C.ScopeRef domain arity body) /\
    O.ScopeAt category_sorts sorts arena (Q.scope_schema_lookup (Q.context_signature context))
      limits frames ambient roster parent position body extended /\
    domain = O.scope_domain schema /\ arity = length roster /\ extended = O.frame domain roster :: frames /\
    nth_error arena body = Some body_node /\ C.core_category (C.node_op body_node) = O.scope_body_category schema /\
    body < parent /\ O.lexical_scope extended ambient = O.lexical_scope frames ambient ++ roster /\
    NoDup (map F.binder_identity (O.lexical_scope extended ambient)).
Proof.
  intros Grammar Bindings context index declaration projection category_sorts sorts arena limits frames ambient roster
    parent position canonical schema domain arity body extended roots base template compiled codecs typed
    Hrow Hunique Hheader Harena Hcanonical Hfield Hschema Hview Hdecoded Htyped.
  assert (Hscope : O.ScopeAt category_sorts sorts arena (Q.scope_schema_lookup (Q.context_signature context))
    limits frames ambient roster parent position body extended).
  { eapply Q.selected_scope_schema_supplies_the_existing_scope_relation; eauto. }
  pose proof (O.scope_admission_checks_schema_and_resource_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ Hview)
    as [Hdomain Hbounds].
  pose proof (O.a_scope_view_preserves_its_exact_body_and_single_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Hview)
    as [_ [Hframe Harity]].
  pose proof (O.a_scope_body_uses_exactly_the_extended_lexical_context _ _ _ _ _ _ _ _ _ _ _ Hview)
    as [Hcontext Hidentities].
  assert (Hbody : exists body_node, nth_error arena body = Some body_node /\
    C.core_category (C.node_op body_node) = O.scope_body_category schema).
  { inversion Hview; subst. eauto. }
  destruct Hbody as [body_node [Hbody Hcategory]].
  destruct (original_scope_node_readback_retains_canonical_body_and_actual_mapped_decode
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hdecoded Htyped Hschema Hdomain Hfield)
    as [machine_body [Hroot [Hdecode [Htyped_field Horigin]]]].
  exists machine_body, body_node. split; [exact Hroot|]. split; [exact Hdecode|].
  split; [exact Htyped_field|]. split; [exact Horigin|]. split; [exact Hscope|].
  split; [exact Hdomain|]. split; [exact Harity|]. split; [exact Hframe|].
  split; [exact Hbody|]. split; [exact Hcategory|]. split.
  - eapply O.a_scope_at_an_admitted_field_uses_a_backward_body_reference; exact Hscope.
  - split; assumption.
Qed.

Example the_checked_raw_scope_fixture_composes_its_actual_block_with_lexical_readback : forall codecs,
  exists emitted roots chunks concrete observation before_roots base compiled machine_body,
    A.ArenaMaterialization Q.example_context V.example_raw emitted roots chunks concrete /\
    nth_error (Q.machine_fields Q.example_scope_projection) 0 = Some observation /\
    DecodedSourceField before_roots base (Q.observed_projection observation) (C.ScopeRef 0 2 0) compiled /\
    P.decode_field base (Q.observed_projection observation) compiled = Some (C.ScopeRef 0 2 machine_body) /\
    G.decode_typed_node codecs (selected_layout Q.example_scope_declaration) R.example_scope_source =
      Some (G.typed_node (G.typed_op 1 1 1 None) [G.TypedScope 0 2 0]) /\
    O.ScopeAt O.example_category_sorts O.example_sorts O.example_reference_arena
      (Q.scope_schema_lookup (Q.context_signature Q.example_context)) (O.scope_limits 8 8)
      [] [] [F.binding 10 0; F.binding 11 0] 1 0 0 [O.example_two_binder_frame] /\
    O.ReferenceAt O.example_category_sorts O.example_sorts 8 [O.example_two_binder_frame] [] (fun _ => None)
      O.example_reference_arena O.example_reference_schemas 0 0 (F.binding 11 0).
Proof.
  intros codecs.
  destruct (checked_image_and_raw_nodes_supply_every_actual_field_readback unit unit Q.SourceNode Q.example_context
    (@fst nat (C.Node C.CoreOp)) V.example_payload V.example_fields V.example_raw [[None]; [None]]
    W.the_original_variable_and_scope_image_passes_indexed_checks
    V.the_existing_raw_variable_scope_roster_passes_the_local_checks)
    as (sources & emitted & roots & chunks & concrete & Hreified & Hadmitted & Hmaterialized & Hfields).
  assert (Hself : S.RosterReification Q.example_context (@fst nat (C.Node C.CoreOp))
    V.example_payload V.example_fields V.example_raw V.example_raw).
  { constructor.
    - exists Q.example_variable_declaration. repeat split; reflexivity.
    - constructor; [|constructor]. exists Q.example_scope_declaration. repeat split; reflexivity. }
  assert (sources = V.example_raw) by (eapply S.reified_node_rosters_are_determined; [exact Hreified|exact Hself]).
  subst sources.
  pose proof (proj2 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)) as Hrow.
  destruct (Hfields 1 (1, R.example_scope_source) Q.example_scope_declaration Q.example_scope_projection
    0 (C.ScopeRef 0 2 0) (Q.SchemaScope (O.scope_schema 0 0 0 None)) eq_refl Hrow eq_refl eq_refl)
    as [Hheader Hblock].
  destruct Hblock as (observation & before_nodes & before_roots & field_before & field_after & suffix & root & later_nodes & later_roots &
    before_children & after_children & compiled & parent & mapped_fields & mapped &
    Hobservation & Hcompatible & Hlayout & Hcount & Hroots & Hemitted & Hparent & Hsuffix & Hchildren &
    Hmapped_position & Hmapped_fields & Htransport & Hprefix & Hcompile & Hdecode & Hdecoded).
  assert (Hprojection : Q.observed_projection observation =
    P.ProjectScope 0 (Q.abstract_template Q.example_scope_template)).
  { cbn in Hobservation. inversion Hobservation. reflexivity. }
  assert (Hview : O.ScopeView O.example_category_sorts O.example_sorts O.example_reference_arena
    (O.scope_schema 0 0 0 None) (O.scope_limits 8 8) [] [] [F.binding 10 0; F.binding 11 0]
    (C.ScopeRef 0 2 0) 0 [O.example_two_binder_frame]).
  { destruct O.the_two_binder_scope_preserves_its_reference_body
      as [_ [node [schema [field [Hnode [Hfield [Hschema Hview]]]]]]].
    cbn in Hnode. inversion Hnode; subst node. cbn in Hfield. inversion Hfield; subst field.
    cbn in Hschema. inversion Hschema; subst schema. exact Hview. }
  pose proof Hdecoded as Hscope_decoded. rewrite Hprojection in Hscope_decoded.
  destruct (selected_scope_field_retains_actual_decode_canonical_body_and_lexical_frame
    unit unit Q.example_context 1 Q.example_scope_declaration Q.example_scope_projection
    O.example_category_sorts O.example_sorts O.example_reference_arena (O.scope_limits 8 8)
    [] [] [F.binding 10 0; F.binding 11 0] 1 0 R.example_scope_source (O.scope_schema 0 0 0 None)
    0 2 0 [O.example_two_binder_frame] before_roots (length before_nodes + length field_before)
    (Q.abstract_template Q.example_scope_template) compiled codecs
    (G.typed_node (G.typed_op 1 1 1 None) [G.TypedScope 0 2 0])
    Hrow Q.the_example_source_roster_has_unique_operator_pairs Hheader
    O.example_reference_arena_has_backward_references eq_refl eq_refl eq_refl Hview Hscope_decoded eq_refl)
    as (machine_body & body_node & Hbody_root & Hactual_decode & Htyped_field & Hunique & Hscope & Hrest).
  exists emitted, roots, chunks, concrete, observation, before_roots,
    (length before_nodes + length field_before), compiled, machine_body.
  split; [exact Hmaterialized|]. split; [exact Hobservation|]. split; [exact Hdecoded|].
  split; [rewrite Hprojection; exact Hactual_decode|]. split; [reflexivity|]. split; [exact Hscope|].
  exact O.the_two_binder_reference_body_selects_its_second_binding.
Qed.

Example the_nonidentity_scope_control_keeps_machine_and_canonical_bodies_distinct : forall codecs,
  let compiled := P.compiled_field [P.leaf (P.instantiate R.example_arity_template [2])] [2; 1] in
  DecodedSourceField [1] 2 (P.ProjectScope 0 R.example_arity_template) (C.ScopeRef 0 2 0) compiled /\
  P.decode_field 2 (P.ProjectScope 0 R.example_arity_template) compiled = Some (C.ScopeRef 0 2 1) /\
  G.decode_typed_node codecs (selected_layout Q.example_scope_declaration) R.example_scope_source =
    Some (G.typed_node (G.typed_op 1 1 1 None) [G.TypedScope 0 2 0]) /\
  ~ R.FieldReferencesMapped (R.SourceRoots [1]) (C.ScopeRef 0 2 0) (C.ScopeRef 0 2 0).
Proof.
  intros codecs. cbn zeta.
  destruct R.the_mapped_scope_field_decodes_and_recovers_its_source_body as [Hcompile [Hdecode Hunique]].
  split.
  - exists (C.ScopeRef 0 2 1). split; [exact (proj1 R.the_scope_body_uses_the_mapped_main_root)|].
    split; [exact Hcompile|]. split; assumption.
  - split; [exact Hdecode|]. split; [reflexivity|].
    exact (proj2 R.reusing_the_canonical_body_index_selects_the_wrong_machine_node).
Qed.

Definition empty_body_declaration := Q.signature_row 0 (G.operator_layout 1 0 0 None) [] (inl 0) None [].
Definition empty_scope_declaration := Q.signature_row 1 (G.operator_layout 1 1 1 None) [] (inl 1) None
  [Q.SchemaScope (O.scope_schema 0 1 0 None)].
Definition empty_scope_projection := Q.machine_row 1 (1%N, []) []
  [Q.field_observation (P.ProjectScope 0 (Q.abstract_template Q.example_scope_template)) [Q.example_scope_template] false].
Definition empty_context : Q.ProjectionContext unit unit := Q.projection_context unit unit tt tt
  [empty_body_declaration; empty_scope_declaration] [Q.machine_row 0 (0%N, []) [] []; empty_scope_projection].

Example the_closed_body_scope_keeps_its_empty_frame_and_typed_scope : forall codecs,
  exists compiled,
    DecodedSourceField [0] 1 (P.ProjectScope 0 (Q.abstract_template Q.example_scope_template)) (C.ScopeRef 0 0 0) compiled /\
    G.decode_typed_node codecs (selected_layout empty_scope_declaration)
      (C.node (C.core_op 1 1 1 None) [C.ScopeRef 0 0 0]) =
      Some (G.typed_node (G.typed_op 1 1 1 None) [G.TypedScope 0 0 0]) /\
    O.ScopeAt O.example_category_sorts O.example_sorts (O.example_scope_arena 0)
      (Q.scope_schema_lookup (Q.context_signature empty_context)) (O.scope_limits 8 8)
      [] [] [] 1 0 0 [O.frame 0 []] /\ O.lexical_scope [O.frame 0 []] [] = [].
Proof.
  intros codecs.
  set (compiled := P.compiled_field [P.leaf (P.instantiate (Q.abstract_template Q.example_scope_template) [0])] [1; 0]).
  assert (Hdecoded : DecodedSourceField [0] 1 (P.ProjectScope 0 (Q.abstract_template Q.example_scope_template))
    (C.ScopeRef 0 0 0) compiled).
  { exists (C.ScopeRef 0 0 0). split; [constructor; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. intros candidate Hcandidate.
    eapply (R.injective_reference_transport_retains_the_entire_source_field (R.SourceRoots [0])).
    - apply R.distinct_source_roots_give_injective_reference_transport. constructor; [cbn; tauto|constructor].
    - exact Hcandidate.
    - constructor; reflexivity. }
  assert (Hrow : Q.SelectedProjectionRow empty_context 1 empty_scope_declaration empty_scope_projection).
  { repeat constructor; vm_compute; reflexivity. }
  assert (Hunique : Q.UniqueOperatorPairs (Q.context_signature empty_context)).
  { change (NoDup [(1, 0); (1, 1)]). constructor.
    - intros [Hequal|Hfalse]; [discriminate|contradiction].
    - constructor; [cbn; tauto|constructor]. }
  assert (Hheader : Q.HeaderMatches empty_scope_declaration (C.core_op 1 1 1 None)) by (repeat split; reflexivity).
  assert (Hview : O.ScopeView O.example_category_sorts O.example_sorts (O.example_scope_arena 0)
    (O.scope_schema 0 1 0 None) (O.scope_limits 8 8) [] [] [] (C.ScopeRef 0 0 0) 0 [O.frame 0 []]).
  { destruct O.an_empty_multibinder_scope_is_constructively_admitted
      as [_ [node [schema [field [Hnode [Hfield [Hschema Hview]]]]]]].
    cbn in Hnode. inversion Hnode; subst node. cbn in Hfield. inversion Hfield; subst field.
    cbn in Hschema. inversion Hschema; subst schema. exact Hview. }
  destruct (selected_scope_field_retains_actual_decode_canonical_body_and_lexical_frame
    unit unit empty_context 1 empty_scope_declaration empty_scope_projection
    O.example_category_sorts O.example_sorts (O.example_scope_arena 0) (O.scope_limits 8 8)
    [] [] [] 1 0 (C.node (C.core_op 1 1 1 None) [C.ScopeRef 0 0 0]) (O.scope_schema 0 1 0 None)
    0 0 0 [O.frame 0 []] [0] 1 (Q.abstract_template Q.example_scope_template) compiled codecs
    (G.typed_node (G.typed_op 1 1 1 None) [G.TypedScope 0 0 0]) Hrow Hunique Hheader
    (O.example_scope_arena_has_backward_references 0) eq_refl eq_refl eq_refl Hview Hdecoded eq_refl)
    as (machine_body & body_node & Hbody_root & Hactual_decode & Htyped_field & Horigin & Hscope & Hrest).
  exists compiled. split; [exact Hdecoded|]. split; [reflexivity|]. split; [exact Hscope|reflexivity].
Qed.

Example canonical_readback_does_not_supply_an_absent_second_slot : forall roots base template compiled reference,
  DecodedSourceField roots base (P.ProjectVariable template) (C.VariableField (C.BoundVariable 0 1)) compiled ->
  ~ O.ReferenceAt O.example_category_sorts O.example_sorts 8 [O.frame 0 [F.binding 10 0]] [] (fun _ => None)
    O.example_reference_arena O.example_reference_schemas 0 0 reference.
Proof.
  intros. exact (O.the_same_body_node_is_refused_under_a_frame_without_its_second_slot reference).
Qed.

End RewriteCanonicalFieldReadback.
