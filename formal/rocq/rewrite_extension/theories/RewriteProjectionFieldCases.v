From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionFieldPreparation.
Import ListNotations.
Module F := RewriteProjectionFieldPreparation.RewriteProjectionFieldPreparation.
Module N := RewriteProjectionFieldPreparation.N.
Module V := RewriteProjectionFieldPreparation.V.
Module U := RewriteProjectionFieldPreparation.U.
Module B := RewriteProjectionFieldPreparation.B.
Module C := RewriteProjectionFieldPreparation.C.
Module M := RewriteProjectionFieldPreparation.M.
Module P := RewriteProjectionFieldPreparation.P.
Module R := RewriteProjectionFieldPreparation.R.
Module A := RewriteProjectionFieldPreparation.A.
Module E := RewriteProjectionFieldPreparation.E.
Module Q := RewriteProjectionFieldPreparation.Q.

Module RewriteProjectionFieldCases.

Inductive CopiedFieldBytes : C.Field -> list nat -> Prop :=
| copied_optional_token : forall bytes, CopiedFieldBytes (C.OptionalTokenText (Some bytes)) bytes
| copied_scalar : forall value, CopiedFieldBytes (C.ScalarField value) (C.scalar_bytes value)
| copied_token : forall bytes, CopiedFieldBytes (C.TokenText bytes) bytes
| copied_opaque : forall schema bytes, CopiedFieldBytes (C.OpaqueField schema bytes) bytes
| copied_bytes : forall bytes, CopiedFieldBytes (C.ByteString bytes) bytes.

Inductive PayloadHelpersObserved ceiling allocate source field_index
    : C.Field -> list B.Bytes -> N.LocalObservation (list B.Bytes) -> Prop :=
| no_payload_helpers : forall field,
    PayloadHelpersObserved ceiling allocate source field_index field [] N.observe_no_payload
| copied_payload_helpers : forall field bytes,
    CopiedFieldBytes field bytes ->
    PayloadHelpersObserved ceiling allocate source field_index field [B.octet_bytes bytes]
      (N.prepare_single_segment allocate (N.DynamicSegments source (Some field_index))
        (N.prepare_copy_bytes allocate (N.DynamicBytes source (Some field_index)) (B.octet_bytes bytes)))
| variable_payload_helpers : forall variable,
    PayloadHelpersObserved ceiling allocate source field_index (C.VariableField variable) [B.variable_bytes variable]
      (N.prepare_single_segment allocate (N.DynamicSegments source (Some field_index))
        (N.prepare_variable_bytes ceiling allocate (N.DynamicBytes source (Some field_index)) variable))
| scope_payload_helpers : forall domain arity body,
    PayloadHelpersObserved ceiling allocate source field_index (C.ScopeRef domain arity body) [B.scope_bytes arity]
      (N.prepare_single_segment allocate (N.DynamicSegments source (Some field_index))
        (N.prepare_scope_bytes allocate (N.DynamicBytes source (Some field_index)) arity)).

Definition FieldPayloadObserved ceiling allocate source field_index projection field offset slot tokens segments observation :=
  E.FieldRole projection field offset slot tokens segments /\
  PayloadHelpersObserved ceiling allocate source field_index field segments observation.

Theorem every_existing_auxiliary_role_has_its_actual_payload_preparation :
  forall ceiling allocate source field_index projection field offset slot tokens segments,
  E.FieldRole projection field offset slot tokens segments ->
  exists observation, FieldPayloadObserved ceiling allocate source field_index projection field offset slot tokens segments observation.
Proof.
  intros ceiling allocate source field_index projection field offset slot tokens segments Hrole.
  assert (Hhelpers : exists observation, PayloadHelpersObserved ceiling allocate source field_index field segments observation).
  { inversion Hrole; subst; eexists; try apply no_payload_helpers;
      try apply scope_payload_helpers; try apply variable_payload_helpers;
      apply copied_payload_helpers; constructor. }
  destruct Hhelpers as [observation Hhelpers]. exists observation. split; assumption.
Qed.

Theorem an_existing_role_prepares_at_most_one_dynamic_segment :
  forall ceiling allocate source field_index projection field offset slot tokens segments observation,
  FieldPayloadObserved ceiling allocate source field_index projection field offset slot tokens segments observation ->
  length segments <= 1.
Proof. intros. destruct H as [_ Hhelpers]. inversion Hhelpers; cbn; lia. Qed.

Theorem source_reference_mapping_preserves_copied_payload_bytes : forall resolve original mapped bytes,
  R.FieldReferencesMapped resolve original mapped ->
  CopiedFieldBytes original bytes -> CopiedFieldBytes mapped bytes.
Proof. intros resolve original mapped bytes Hmapping Hcopy. inversion Hcopy; subst; inversion Hmapping; subst; constructor. Qed.

Theorem copied_payload_bytes_are_determined_by_the_original_field : forall field left right,
  CopiedFieldBytes field left -> CopiedFieldBytes field right -> left = right.
Proof. intros field left right Hleft Hright. inversion Hleft; subst; inversion Hright; subst; reflexivity. Qed.

Theorem one_original_payload_has_one_helper_observation :
  forall ceiling allocate source field_index field segments left right,
  PayloadHelpersObserved ceiling allocate source field_index field segments left ->
  PayloadHelpersObserved ceiling allocate source field_index field segments right -> left = right.
Proof.
  intros ceiling allocate source field_index field segments left right Hleft Hright.
  inversion Hleft; subst; inversion Hright; subst; try reflexivity;
    try match goal with H : CopiedFieldBytes (C.VariableField _) _ |- _ => inversion H end;
    try match goal with H : CopiedFieldBytes (C.ScopeRef _ _ _) _ |- _ => inversion H end.
Qed.

Definition PayloadBounds ceiling segments := Forall (fun bytes : B.Bytes => length bytes <= ceiling) segments.
Definition PayloadAllocationsReady allocate source field_index (segments : list B.Bytes) :=
  match segments with
  | [] => True
  | [bytes] => allocate (N.DynamicBytes source (Some field_index)) (length bytes) = true /\
      allocate (N.DynamicSegments source (Some field_index)) 1 = true
  | _ => False
  end.

Theorem bounded_payloads_and_their_actual_allocations_prepare_the_existing_segments :
  forall ceiling allocate source field_index field segments observation,
  PayloadHelpersObserved ceiling allocate source field_index field segments observation ->
  PayloadBounds ceiling segments -> PayloadAllocationsReady allocate source field_index segments ->
  N.preparation_result observation = N.PreparationReady segments.
Proof.
  intros ceiling allocate source field_index field segments observation Hhelpers Hbounds Hallocate.
  inversion Hhelpers; subst; [reflexivity| | |].
  - destruct Hallocate as [Hbytes Hsegments].
    rewrite N.copied_payload_preparation_succeeds_with_its_two_actual_allocations by assumption. reflexivity.
  - inversion Hbounds; subst. destruct Hallocate as [Hbytes Hsegments].
    rewrite N.variable_payload_preparation_succeeds_with_its_two_actual_allocations by assumption. reflexivity.
  - destruct Hallocate as [Hbytes Hsegments]. rewrite B.scope_arity_payload_has_exactly_four_bytes in Hbytes.
    rewrite N.scope_payload_preparation_succeeds_with_its_two_actual_allocations by assumption. reflexivity.
Qed.

Theorem a_payload_without_dynamic_segments_needs_no_preparation_query :
  forall ceiling allocate source field_index field observation,
  PayloadHelpersObserved ceiling allocate source field_index field [] observation ->
  observation = N.observe_no_payload /\ N.attempted_calls observation = [].
Proof. intros. inversion H; subst. split; reflexivity. Qed.

Theorem a_prepared_dynamic_payload_has_exactly_its_byte_and_segment_queries :
  forall ceiling allocate source field_index field bytes observation,
  PayloadHelpersObserved ceiling allocate source field_index field [bytes] observation ->
  PayloadBounds ceiling [bytes] -> PayloadAllocationsReady allocate source field_index [bytes] ->
  N.attempted_calls observation =
    [(N.DynamicBytes source (Some field_index), length bytes); (N.DynamicSegments source (Some field_index), 1)].
Proof.
  intros ceiling allocate source field_index field bytes observation Hhelpers Hbounds Hallocate.
  inversion Hhelpers; subst.
  - destruct Hallocate as [Hbytes Hsegments].
    rewrite N.copied_payload_preparation_succeeds_with_its_two_actual_allocations by assumption. reflexivity.
  - inversion Hbounds; subst. destruct Hallocate as [Hbytes Hsegments].
    rewrite N.variable_payload_preparation_succeeds_with_its_two_actual_allocations by assumption. reflexivity.
  - destruct Hallocate as [Hbytes Hsegments]. rewrite B.scope_arity_payload_has_exactly_four_bytes in Hbytes |- *.
    rewrite N.scope_payload_preparation_succeeds_with_its_two_actual_allocations by assumption. reflexivity.
Qed.

Definition CompleteField (actual_children returned_children : list nat) state (calls : list N.PreparationCall) result :=
  returned_children = actual_children /\ calls = [] /\ result = F.FieldCompleted state.

Definition DirectFieldObserved prior_roots reference before returned_children calls result :=
  F.ContinueAfterPreparation (N.prepare_direct_reference prior_roots reference) before
    (fun resolved => CompleteField [resolved] returned_children before) calls result.

Inductive DirectReference : C.Field -> nat -> Prop :=
| direct_child : forall reference, DirectReference (C.ChildRef reference) reference
| direct_optional : forall reference, DirectReference (C.OptionalRef (Some reference)) reference.

Theorem a_direct_field_completes_with_its_original_reference_resolved_once :
  forall prior_roots reference target before,
  R.SourceRoots prior_roots reference = Some target ->
  DirectFieldObserved prior_roots reference before [target] [] (F.FieldCompleted before).
Proof.
  intros. unfold DirectFieldObserved.
  rewrite (N.direct_reference_preparation_retains_the_exact_existing_mapping prior_roots reference target H).
  change (F.ContinueAfterPreparation (N.local_observation [] (N.PreparationReady target)) before
    (fun resolved => CompleteField [resolved] [target] before) ([] ++ []) (F.FieldCompleted before)).
  apply F.continue_after_preparation with (value := target); [reflexivity|].
  unfold CompleteField. auto.
Qed.

Theorem a_missing_direct_reference_preserves_the_builder_without_a_call :
  forall prior_roots reference before returned_children,
  R.SourceRoots prior_roots reference = None ->
  DirectFieldObserved prior_roots reference before returned_children []
    (F.FieldPreparationRefused (N.PreparationReferenceFailure reference) before).
Proof.
  intros. unfold DirectFieldObserved.
  rewrite (N.direct_reference_failure_retains_the_requested_source_index prior_roots reference H).
  apply F.stop_after_preparation. reflexivity.
Qed.

Theorem a_mapped_direct_field_has_exactly_the_existing_compiler_contribution :
  forall prior_roots original reference mapped base projection compiled before,
  DirectReference original reference ->
  R.FieldReferencesMapped (R.SourceRoots prior_roots) original mapped ->
  P.compile_field base projection mapped = Some compiled ->
  exists target,
    R.SourceRoots prior_roots reference = Some target /\
    P.compiled_field_nodes compiled = [] /\ P.compiled_parent_children compiled = [target] /\
    DirectFieldObserved prior_roots reference before [target] [] (F.FieldCompleted before).
Proof.
  intros prior_roots original reference mapped base projection compiled before Hdirect Hmapping Hcompile.
  inversion Hdirect; subst; inversion Hmapping; subst; destruct projection;
    cbn [P.compile_field] in Hcompile; try discriminate.
  all: injection Hcompile as <-; eexists; split; [eassumption|];
    split; [reflexivity|]; split; [reflexivity|];
    apply a_direct_field_completes_with_its_original_reference_resolved_once; assumption.
Qed.

Theorem an_existing_direct_block_completes_without_an_auxiliary_node :
  forall prior_roots base schemas observations original_fields mapped_fields blocks field_index block original reference before,
  Forall2 (R.FieldReferencesMapped (R.SourceRoots prior_roots)) original_fields mapped_fields ->
  nth_error original_fields field_index = Some original ->
  M.BlockAt base schemas observations mapped_fields blocks field_index block ->
  DirectReference original reference ->
  exists target,
    P.compiled_field_nodes (fst block) = [] /\ P.compiled_parent_children (fst block) = [target] /\
    DirectFieldObserved prior_roots reference before [target] [] (F.FieldCompleted before).
Proof.
  intros prior_roots base schemas observations original_fields mapped_fields blocks field_index block original reference before
    Hmapping Horiginal Hblock Hdirect.
  destruct (F.field_entry_retains_original_inputs_even_without_auxiliary_nodes
    prior_roots base schemas observations original_fields mapped_fields blocks field_index block original Hmapping Horiginal Hblock)
    as (schema & observation & mapped & Hschema & Hobservation & Hmapped & Htransport & Hprefix & Hcompile & Hmaterial).
  destruct (a_mapped_direct_field_has_exactly_the_existing_compiler_contribution
    prior_roots original reference mapped (base + length (M.block_nodes (firstn field_index blocks)))
    (Q.observed_projection observation) (fst block) before Hdirect Htransport Hcompile)
    as (target & Htarget & Hnodes & Hchildren & Hcomplete).
  exists target. auto.
Qed.

Inductive PayloadLeaf : C.Field -> Prop :=
| leaf_optional_none : PayloadLeaf (C.OptionalRef None)
| leaf_optional_sequence_none : PayloadLeaf (C.OptionalSequenceRefs None)
| leaf_optional_token : forall text, PayloadLeaf (C.OptionalTokenText text)
| leaf_variable : forall variable, PayloadLeaf (C.VariableField variable)
| leaf_scalar : forall value, PayloadLeaf (C.ScalarField value)
| leaf_token : forall bytes, PayloadLeaf (C.TokenText bytes)
| leaf_opaque : forall schema bytes, PayloadLeaf (C.OpaqueField schema bytes)
| leaf_unit : PayloadLeaf C.UnitField
| leaf_bytes : forall bytes, PayloadLeaf (C.ByteString bytes).

Theorem payload_leaf_mapping_preserves_the_complete_original_field : forall resolve original mapped,
  PayloadLeaf original -> R.FieldReferencesMapped resolve original mapped -> mapped = original.
Proof. intros resolve original mapped Hleaf Hmapping. inversion Hleaf; subst; inversion Hmapping; reflexivity. Qed.

Theorem a_payload_leaf_compiles_to_one_childless_node_and_its_actual_root :
  forall field projection base compiled,
  PayloadLeaf field -> P.compile_field base projection field = Some compiled ->
  exists node, compiled = P.compiled_field [node] [base] /\
    P.machine_node_children node = [] /\ P.machine_node_canonicalize node = false.
Proof.
  intros field projection base compiled Hleaf Hcompile.
  inversion Hleaf; subst; destruct projection; cbn [P.compile_field] in Hcompile; try discriminate.
  all: repeat match goal with H : context [match ?text with Some _ => _ | None => _ end] |- _ => destruct text end.
  all: repeat match goal with H : context [if ?test then _ else _] |- _ => destruct test end.
  all: try discriminate.
  all: injection Hcompile as <-; eexists; repeat split; reflexivity.
Qed.

Theorem payload_leaf_origins_select_offset_zero_and_no_children :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    source prior_roots base offset field_index local_offset field node observation,
  A.SelectedOutputOrigin context source prior_roots base offset (Some (field_index, local_offset)) node observation ->
  nth_error (C.node_fields (snd source)) field_index = Some field -> PayloadLeaf field ->
  local_offset = 0 /\ P.machine_node_children node = [] /\ P.machine_node_canonicalize node = false.
Proof.
  intros Grammar Bindings context source prior_roots base offset field_index local_offset field node observation Horigin Hfield Hleaf.
  destruct (F.an_existing_field_origin_retains_its_original_reference_mapping
    Grammar Bindings context source prior_roots base offset field_index local_offset node observation Horigin)
    as (original & mapped & schema & field_observation & template & tokens & segments & before_nodes & before_children & compiled &
      Horiginal & Hmapping & Hfield_origin & Hmaterial & Hcompile & Hnode & Hoffset & Hrest).
  assert (original = field) by congruence. subst original.
  pose proof (payload_leaf_mapping_preserves_the_complete_original_field _ _ _ Hleaf Hmapping) as ->.
  destruct (a_payload_leaf_compiles_to_one_childless_node_and_its_actual_root
    field (Q.observed_projection field_observation) (base + length before_nodes) compiled Hleaf Hcompile)
    as (actual & -> & Hchildren & Horder).
  destruct local_offset as [|local_offset]; cbn in Hnode.
  - injection Hnode as <-. auto.
  - destruct local_offset; discriminate.
Qed.

Theorem value_reference_extraction_commutes_with_existing_entry_mapping :
  forall resolve original mapped,
  Forall2 (R.CollectionEntryMapped resolve) original mapped ->
  forall references, P.value_references original = Some references ->
  exists targets, P.value_references mapped = Some targets /\
    RewriteProjectionRoots.K.ChildrenRemapped resolve references targets.
Proof.
  intros resolve original mapped Hmapping. induction Hmapping; intros references Hextract.
  - injection Hextract as <-. exists []. split; [reflexivity|constructor].
  - inversion H; subst; cbn [P.value_references] in Hextract |- *; try discriminate.
    destruct (P.value_references l) as [later|] eqn:Hlater; [|discriminate].
    injection Hextract as <-.
    destruct (IHHmapping later eq_refl) as (targets & Htargets & Hresolved).
    rewrite Htargets. exists (target :: targets). split; [reflexivity|constructor; assumption].
Qed.

Inductive VectorFieldInput : P.FieldProjection -> C.Field -> list nat -> Prop :=
| vector_sequence : forall template references,
    VectorFieldInput (P.ProjectSequence template) (C.SequenceRefs references) references
| vector_optional_sequence : forall none spine references,
    VectorFieldInput (P.ProjectOptionalSequence none spine) (C.OptionalSequenceRefs (Some references)) references
| vector_values : forall kind spine order entries references,
    P.value_references entries = Some references ->
    VectorFieldInput (P.ProjectValueCollection kind spine order) (C.CollectionRefs kind entries) references.

Theorem vector_field_input_retains_its_original_ordered_mapping :
  forall resolve projection original mapped references,
  VectorFieldInput projection original references -> R.FieldReferencesMapped resolve original mapped ->
  exists targets, VectorFieldInput projection mapped targets /\
    RewriteProjectionRoots.K.ChildrenRemapped resolve references targets.
Proof.
  intros resolve projection original mapped references Hinput Hmapping.
  inversion Hinput; subst; inversion Hmapping; subst.
  - eexists. split; [constructor|eassumption].
  - eexists. split; [constructor|eassumption].
  - match goal with Hentries : Forall2 (R.CollectionEntryMapped _) _ _,
      Hextract : P.value_references _ = Some _ |- _ =>
      destruct (value_reference_extraction_commutes_with_existing_entry_mapping _ _ _ Hentries _ Hextract) as (resolved & Htargets & Hresolved)
    end.
    exists resolved. split; [constructor; exact Htargets|exact Hresolved].
Qed.

Theorem a_vector_field_compiles_to_one_spine_with_the_resolved_children :
  forall projection field references base compiled,
  VectorFieldInput projection field references -> P.compile_field base projection field = Some compiled ->
  exists node, compiled = P.compiled_field [node] [base] /\ P.machine_node_children node = references.
Proof.
  intros projection field references base compiled Hinput Hcompile. inversion Hinput; subst.
  - injection Hcompile as <-. eexists. split; reflexivity.
  - injection Hcompile as <-. eexists. split; reflexivity.
  - cbn [P.compile_field] in Hcompile. rewrite Nat.eqb_refl, H in Hcompile.
    injection Hcompile as <-. eexists. split; reflexivity.
Qed.

Theorem vector_reference_storage_uses_the_actual_source_field_count : forall projection field references,
  VectorFieldInput projection field references ->
  length references =
    match field with
    | C.SequenceRefs values | C.OptionalSequenceRefs (Some values) => length values
    | C.CollectionRefs _ entries => length entries
    | _ => 0
    end.
Proof.
  intros projection field references Hinput. inversion Hinput; subst; try reflexivity.
  eapply U.successful_value_references_keep_the_entry_count; eauto.
Qed.

Theorem vector_field_roles_have_no_dynamic_payload : forall projection field references offset slot tokens segments,
  VectorFieldInput projection field references -> E.FieldRole projection field offset slot tokens segments ->
  offset = 0 /\ tokens = [] /\ segments = [].
Proof. intros projection field references offset slot tokens segments Hinput Hrole. inversion Hinput; subst; inversion Hrole; auto. Qed.

Section ExistingArena.
Context {Grammar Bindings : Type}.
Variable context : Q.ProjectionContext Grammar Bindings.
Variable labels : list V.BorrowedRowLabels.
Variable sources : list Q.SourceNode.
Variable emitted : list P.MachineNode.
Variable roots : list nat.
Variable chunks : list A.SourceChunk.
Variable concrete : list E.NodeObservation.
Variable limits : U.ProjectionLimits.
Variable allocations : nat -> U.AllocationResults.

Definition SourceAuxiliaryAt source_index field_index local_offset field position node observation :=
  exists source chunk offset root,
    nth_error sources source_index = Some source /\ nth_error chunks source_index = Some chunk /\
    nth_error roots source_index = Some root /\
    position = length (A.chunk_nodes (firstn source_index chunks)) + offset /\
    nth_error (fst chunk) offset = Some node /\ nth_error (snd chunk) offset = Some observation /\
    position <> root /\ nth_error (C.node_fields (snd source)) field_index = Some field /\
    A.SelectedOutputOrigin context source (firstn source_index roots)
      (length (A.chunk_nodes (firstn source_index chunks))) offset (Some (field_index, local_offset)) node observation.

Definition SourceFieldProjectionAt source_index field_index selected :=
  exists source declaration projection observation,
    nth_error sources source_index = Some source /\
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    nth_error (Q.machine_fields projection) field_index = Some observation /\
    selected = Q.observed_projection observation.

Theorem a_source_field_has_one_selected_projection : forall source_index field_index left right,
  SourceFieldProjectionAt source_index field_index left ->
  SourceFieldProjectionAt source_index field_index right -> left = right.
Proof.
  intros source_index field_index left right
    (source & declaration & projection & observation & Hsource & Hrow & Hobservation & ->)
    (other_source & other_declaration & other_projection & other_observation & Hother_source & Hother_row & Hother_observation & ->).
  assert (other_source = source) by congruence. subst other_source.
  destruct (Q.selected_rows_are_determined_by_their_context_and_index
    Grammar Bindings context (fst source) declaration projection other_declaration other_projection Hrow Hother_row) as [Hd Hp].
  subst other_projection. assert (other_observation = observation) by congruence. now subst other_observation.
Qed.

Theorem a_source_auxiliary_supplies_its_actual_push_and_original_payload :
  forall source_index field_index local_offset field position node observation,
  SourceAuxiliaryAt source_index field_index local_offset field position node observation ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  exists input projection slot tokens,
    nth_error emitted position = Some node /\ nth_error concrete position = Some observation /\
    V.AnnotationAt context labels sources roots chunks position node observation input /\
    E.FieldRole projection field local_offset slot tokens (V.push_segments input) /\
    SourceFieldProjectionAt source_index field_index projection.
Proof.
  intros source_index field_index local_offset field position node observation
    (source & chunk & offset & root & Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Hnotroot & Hfield & Horigin)
    Harena Hlabels.
  destruct (A.source_and_local_offsets_select_the_same_arena_node_and_observation
    Grammar Bindings context sources emitted roots chunks concrete source_index chunk offset node observation
    Harena Hchunk Hnode Hobservation) as [Hglobal_node Hglobal_observation].
  rewrite <- Hposition in Hglobal_node, Hglobal_observation.
  destruct (F.actual_source_labels_annotate_the_specific_existing_field_role
    context labels sources roots chunks source_index source chunk offset root position field_index local_offset node observation
    Hlabels Hsource Hchunk Hroot Hposition Hnode Hobservation Horigin Hnotroot) as (input & tokens & Hannotation & Hchoice).
  destruct Hchoice as (declaration & projection & Hrow & Hheader & actual & schema & field_observation &
    Hactual & Hschema & Hfield_observation & Hfield_origin).
  assert (actual = field) by congruence. subst actual.
  destruct Hfield_origin as [Hfits [slot [Hrole Htemplate]]].
  exists input, (Q.observed_projection field_observation), slot, tokens.
  split; [exact Hglobal_node|]. split; [exact Hglobal_observation|]. split; [exact Hannotation|].
  split; [exact Hrole|]. exists source, declaration, projection, field_observation. auto.
Qed.

Theorem a_source_auxiliary_retains_its_selected_field_compilation :
  forall source_index field_index local_offset field position node observation selected,
  SourceAuxiliaryAt source_index field_index local_offset field position node observation ->
  SourceFieldProjectionAt source_index field_index selected ->
  exists mapped base compiled,
    R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) field mapped /\
    P.compile_field base selected mapped = Some compiled /\
    nth_error (P.compiled_field_nodes compiled) local_offset = Some node /\ position = base + local_offset.
Proof.
  intros source_index field_index local_offset field position node observation selected
    (source & chunk & offset & root & Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Hnotroot & Hfield & Horigin)
    Hselected.
  destruct (F.an_existing_field_origin_retains_its_original_reference_mapping
    Grammar Bindings context source (firstn source_index roots) (length (A.chunk_nodes (firstn source_index chunks)))
    offset field_index local_offset node observation Horigin)
    as (original & mapped & schema & field_observation & template & tokens & segments & before_nodes & before_children & compiled &
      Horiginal & Hmapping & Hfield_origin & Hmaterial & Hcompile & Hlocal_node & Hoffset &
      declaration & projection & mapped_fields & Hrow & Hschema & Hfield_observation & Hmapped & Hmapped_field & Hprefix).
  assert (original = field) by congruence. subst original.
  assert (Hactual : SourceFieldProjectionAt source_index field_index (Q.observed_projection field_observation)).
  { exists source, declaration, projection, field_observation. auto. }
  pose proof (a_source_field_has_one_selected_projection _ _ _ _ Hactual Hselected) as Hsame.
  rewrite Hsame in Hcompile.
  exists mapped, (length (A.chunk_nodes (firstn source_index chunks)) + length before_nodes), compiled.
  split; [exact Hmapping|]. split; [exact Hcompile|]. split; [exact Hlocal_node|lia].
Qed.

Theorem every_dynamic_segment_of_a_source_annotation_fits_the_machine_word :
  forall position node observation input,
  nth_error concrete position = Some observation ->
  V.AnnotationAt context labels sources roots chunks position node observation input ->
  V.ArenaBounds limits concrete -> PayloadBounds (U.word_ceiling limits) (V.push_segments input).
Proof.
  intros position node observation input Hobservation Hannotation Hbounds.
  destruct (V.a_source_annotation_retains_its_exact_resource_observations
    Grammar Bindings context labels sources roots chunks position node observation input Hannotation) as [_ [_ Hpayload]].
  pose proof (proj2 (V.a_selected_next_observation_has_exact_cumulative_totals
    position concrete observation Hobservation)) as Htotal.
  pose proof (proj2 (V.every_initial_arena_slice_has_bounded_child_and_payload_totals (S position) concrete)) as Hprefix.
  pose proof (V.bounded_payload_word limits concrete Hbounds) as Hword.
  rewrite U.raw_payload_accounting_preserves_segment_concatenation in Hpayload.
  assert (Hdynamic : U.raw_payload_bytes (V.push_segments input) <= U.word_ceiling limits) by lia.
  assert (Hsegments : forall segments : list B.Bytes,
    U.raw_payload_bytes segments <= U.word_ceiling limits ->
    Forall (fun bytes => length bytes <= U.word_ceiling limits) segments).
  { induction segments as [|bytes segments IH]; intros Hsum; [constructor|].
    change (length bytes + U.raw_payload_bytes segments <= U.word_ceiling limits) in Hsum.
    constructor; [lia|apply IH; lia]. }
  apply Hsegments. exact Hdynamic.
Qed.

Definition PreparedAuxiliaryObserved {X : Type} (preparation : N.LocalObservation X)
    (segments : X -> list B.Bytes) (children : X -> list nat) position before returned_root calls result :=
  F.ContinueAfterPreparation preparation before
    (fun value => F.ContinueAfterExistingPush context labels sources emitted roots chunks concrete limits allocations
      position (segments value) (children value) before
      (fun index after later_calls final => returned_root = index /\ later_calls = [] /\ final = F.FieldCompleted after)) calls result.

Theorem ready_auxiliary_preparation_uses_the_existing_bounded_push :
  forall X (preparation : N.LocalObservation X) segments children value position node observation input before,
  N.preparation_result preparation = N.PreparationReady value ->
  segments value = V.push_segments input -> children value = P.machine_node_children node ->
  nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
  V.AnnotationAt context labels sources roots chunks position node observation input ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> V.PushAllocationsReady (allocations position) input ->
  exists after,
    PreparedAuxiliaryObserved preparation segments children position before position (N.attempted_calls preparation) (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros X preparation segments children value position node observation input before
    Hpreparation Hsegments Hchildren Hnode Hobservation Hannotation Hprefix Hbounds Hallocate.
  destruct (F.finite_bounds_and_actual_allocations_supply_the_existing_prepared_push
    context labels sources emitted roots chunks concrete limits allocations
    position node observation input before Hnode Hobservation Hannotation Hprefix Hbounds Hallocate) as [after Hpush].
  exists after. split.
  - unfold PreparedAuxiliaryObserved. rewrite <- (app_nil_r (N.attempted_calls preparation)).
    apply F.continue_after_preparation with (value := value); [exact Hpreparation|].
    apply F.continue_after_existing_push with (index := position) (after := after).
    + rewrite Hsegments, Hchildren. exact Hpush.
    + auto.
  - exact (proj2 (F.successful_prepared_push_extends_the_existing_global_prefix
      context labels sources emitted roots chunks concrete limits allocations
      position (V.push_segments input) (P.machine_node_children node) before position after Hprefix Hpush)).
Qed.

Theorem every_prepared_auxiliary_outcome_keeps_exactly_its_preparation_calls :
  forall X (preparation : N.LocalObservation X) segments children position before returned_root calls result,
  PreparedAuxiliaryObserved preparation segments children position before returned_root calls result ->
  calls = N.attempted_calls preparation.
Proof.
  intros X preparation segments children position before returned_root calls result Hobserved.
  unfold PreparedAuxiliaryObserved in Hobserved. inversion Hobserved; subst; [reflexivity|].
  match goal with Hnext : F.ContinueAfterExistingPush _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    inversion Hnext; subst end.
  - apply app_nil_r.
  - match goal with Hdone : _ /\ _ = [] /\ _ |- _ => destruct Hdone as [_ [-> _]] end.
    apply app_nil_r.
Qed.

Theorem failed_auxiliary_preparation_preserves_its_calls_and_current_builder :
  forall X (preparation : N.LocalObservation X) segments children position before returned_root error,
  N.preparation_result preparation = N.PreparationRefused error ->
  PreparedAuxiliaryObserved preparation segments children position before returned_root
    (N.attempted_calls preparation) (F.FieldPreparationRefused error before).
Proof. intros. unfold PreparedAuxiliaryObserved. apply F.stop_after_preparation. assumption. Qed.

Theorem a_failed_auxiliary_push_keeps_its_returned_builder_state :
  forall X (preparation : N.LocalObservation X) segments children value position before returned_root error after,
  N.preparation_result preparation = N.PreparationReady value ->
  F.ExistingPushAt context labels sources emitted roots chunks concrete limits allocations
    position (segments value) (children value) before (U.PushRefused error after) ->
  PreparedAuxiliaryObserved preparation segments children position before returned_root
    (N.attempted_calls preparation) (F.FieldPushRefused error after).
Proof.
  intros. unfold PreparedAuxiliaryObserved. rewrite <- (app_nil_r (N.attempted_calls preparation)).
  apply F.continue_after_preparation with (value := value); [assumption|].
  apply F.stop_after_existing_push. assumption.
Qed.

Definition PayloadLeafObserved allocate source_index field_index field segments position before returned_root calls result :=
  PayloadLeaf field /\ exists preparation,
    PayloadHelpersObserved (U.word_ceiling limits) allocate source_index field_index field segments preparation /\
    PreparedAuxiliaryObserved preparation (fun prepared => prepared) (fun _ => [])
      position before returned_root calls result.

Theorem a_source_bound_payload_leaf_uses_its_actual_bytes_and_existing_push :
  forall allocate source_index field_index field position node observation before,
  SourceAuxiliaryAt source_index field_index 0 field position node observation -> PayloadLeaf field ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  (forall projection slot tokens segments, E.FieldRole projection field 0 slot tokens segments ->
    PayloadAllocationsReady allocate source_index field_index segments) ->
  (forall input, V.AnnotationAt context labels sources roots chunks position node observation input ->
    V.PushAllocationsReady (allocations position) input) ->
  exists segments calls after,
    (exists projection slot tokens, SourceFieldProjectionAt source_index field_index projection /\
      E.FieldRole projection field 0 slot tokens segments) /\
    PayloadLeafObserved allocate source_index field_index field segments position before position calls (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros allocate source_index field_index field position node observation before
    Hsource Hleaf Harena Hlabels Hprefix Hbounds Hpayload_allocate Hpush_allocate.
  destruct (a_source_auxiliary_supplies_its_actual_push_and_original_payload
    source_index field_index 0 field position node observation Hsource Harena Hlabels)
    as (input & projection & slot & tokens & Hnode & Hobservation & Hannotation & Hrole & Hprojection).
  destruct (every_existing_auxiliary_role_has_its_actual_payload_preparation
    (U.word_ceiling limits) allocate source_index field_index projection field 0 slot tokens (V.push_segments input) Hrole)
    as (preparation & Hactual_role & Hpreparation).
  pose proof (every_dynamic_segment_of_a_source_annotation_fits_the_machine_word
    position node observation input Hobservation Hannotation Hbounds) as Hpayload_bound.
  pose proof (bounded_payloads_and_their_actual_allocations_prepare_the_existing_segments
    (U.word_ceiling limits) allocate source_index field_index field (V.push_segments input) preparation
    Hpreparation Hpayload_bound (Hpayload_allocate projection slot tokens (V.push_segments input) Hrole)) as Hready.
  assert (Hchildren : P.machine_node_children node = []).
  { destruct Hsource as (source & chunk & offset & root & Hsource & Hchunk & Hroot & Hposition & Hlocal_node &
      Hlocal_observation & Hnotroot & Hfield & Horigin).
    exact (proj1 (proj2 (payload_leaf_origins_select_offset_zero_and_no_children
      Grammar Bindings context source (firstn source_index roots) (length (A.chunk_nodes (firstn source_index chunks)))
      offset field_index 0 field node observation Horigin Hfield Hleaf))). }
  destruct (ready_auxiliary_preparation_uses_the_existing_bounded_push
    (list B.Bytes) preparation (fun prepared => prepared) (fun _ => []) (V.push_segments input)
    position node observation input before Hready eq_refl (eq_sym Hchildren)
    Hnode Hobservation Hannotation Hprefix Hbounds (Hpush_allocate input Hannotation)) as (after & Hobserved & Hafter).
  exists (V.push_segments input), (N.attempted_calls preparation), after.
  split; [exists projection, slot, tokens; auto|]. split; [|exact Hafter].
  split; [exact Hleaf|]. exists preparation. auto.
Qed.

Definition ReferencesAuxiliaryObserved allocate site prior_roots requested position before returned_root calls result :=
  exists preparation,
    N.ReferencesPreparationObserved allocate site prior_roots requested preparation /\
    PreparedAuxiliaryObserved preparation (fun _ => []) (fun resolved => resolved)
      position before returned_root calls result.

Theorem mapped_reference_preparation_feeds_the_existing_bounded_push :
  forall allocate site prior_roots requested resolved position node observation input before,
  RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots prior_roots) requested resolved ->
  allocate site (length requested) = true ->
  V.push_segments input = [] -> P.machine_node_children node = resolved ->
  nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
  V.AnnotationAt context labels sources roots chunks position node observation input ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> V.PushAllocationsReady (allocations position) input ->
  exists after,
    ReferencesAuxiliaryObserved allocate site prior_roots requested position before position
      [(site, length requested)] (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros allocate site prior_roots requested resolved position node observation input before
    Hmapping Hallocate Hsegments Hchildren Hnode Hobservation Hannotation Hprefix Hbounds Hpushallocate.
  destruct (ready_auxiliary_preparation_uses_the_existing_bounded_push
    (list nat) (N.local_observation [(site, length requested)] (N.PreparationReady resolved))
    (fun _ => []) (fun children => children) resolved position node observation input before
    eq_refl (eq_sym Hsegments) (eq_sym Hchildren) Hnode Hobservation Hannotation Hprefix Hbounds Hpushallocate)
    as (after & Hprepared & Hafter).
  exists after. split; [|exact Hafter].
  exists (N.local_observation [(site, length requested)] (N.PreparationReady resolved)).
  split; [apply N.references_prepared; assumption|exact Hprepared].
Qed.

Theorem refused_reference_storage_stops_before_the_auxiliary_push :
  forall allocate site prior_roots requested position before returned_root,
  allocate site (length requested) = false ->
  ReferencesAuxiliaryObserved allocate site prior_roots requested position before returned_root
    [(site, length requested)] (F.FieldPreparationRefused (N.PreparationAllocationFailure site) before).
Proof.
  intros. exists (N.local_observation [(site, length requested)]
    (N.PreparationRefused (N.PreparationAllocationFailure site))).
  split; [apply N.references_storage_refused; assumption|].
  apply failed_auxiliary_preparation_preserves_its_calls_and_current_builder. reflexivity.
Qed.

Theorem the_first_missing_reference_stops_before_the_auxiliary_push :
  forall allocate site prior_roots requested missing position before returned_root,
  allocate site (length requested) = true -> V.FirstMissingRoot prior_roots requested missing ->
  ReferencesAuxiliaryObserved allocate site prior_roots requested position before returned_root
    [(site, length requested)] (F.FieldPreparationRefused (N.PreparationReferenceFailure missing) before).
Proof.
  intros. exists (N.local_observation [(site, length requested)]
    (N.PreparationRefused (N.PreparationReferenceFailure missing))).
  split; [apply N.references_lookup_refused; assumption|].
  apply failed_auxiliary_preparation_preserves_its_calls_and_current_builder. reflexivity.
Qed.

Theorem a_source_bound_vector_field_resolves_original_references_before_its_spine :
  forall allocate source_index field_index field selected requested position node observation before,
  SourceAuxiliaryAt source_index field_index 0 field position node observation ->
  SourceFieldProjectionAt source_index field_index selected -> VectorFieldInput selected field requested ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> allocate (N.FieldChildren source_index field_index) (length requested) = true ->
  (forall input, V.AnnotationAt context labels sources roots chunks position node observation input ->
    V.PushAllocationsReady (allocations position) input) ->
  exists after,
    ReferencesAuxiliaryObserved allocate (N.FieldChildren source_index field_index) (firstn source_index roots) requested
      position before position [(N.FieldChildren source_index field_index, length requested)] (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros allocate source_index field_index field selected requested position node observation before
    Hsource Hselected Hvector Harena Hlabels Hprefix Hbounds Hallocate Hpush_allocate.
  destruct (a_source_auxiliary_supplies_its_actual_push_and_original_payload
    source_index field_index 0 field position node observation Hsource Harena Hlabels)
    as (input & actual & slot & tokens & Hnode & Hobservation & Hannotation & Hrole & Hactual).
  pose proof (a_source_field_has_one_selected_projection _ _ _ _ Hactual Hselected) as ->.
  pose proof (proj2 (proj2 (vector_field_roles_have_no_dynamic_payload
    selected field requested 0 slot tokens (V.push_segments input) Hvector Hrole))) as Hsegments.
  destruct (a_source_auxiliary_retains_its_selected_field_compilation
    source_index field_index 0 field position node observation selected Hsource Hselected)
    as (mapped & base & compiled & Hmapping & Hcompile & Hlocal_node & Hposition).
  destruct (vector_field_input_retains_its_original_ordered_mapping
    (R.SourceRoots (firstn source_index roots)) selected field mapped requested Hvector Hmapping)
    as (resolved & Hmapped_vector & Hresolved).
  destruct (a_vector_field_compiles_to_one_spine_with_the_resolved_children
    selected mapped resolved base compiled Hmapped_vector Hcompile) as (actual_node & -> & Hchildren).
  cbn in Hlocal_node. injection Hlocal_node as <-.
  exact (mapped_reference_preparation_feeds_the_existing_bounded_push
    allocate (N.FieldChildren source_index field_index) (firstn source_index roots) requested resolved
    position actual_node observation input before Hresolved Hallocate Hsegments Hchildren
    Hnode Hobservation Hannotation Hprefix Hbounds (Hpush_allocate input Hannotation)).
Qed.

End ExistingArena.

Definition example_variable_node :=
  P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template) (P.encode_variable (C.BoundVariable 0 1))).
Definition example_variable_observation :=
  U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false.

Example the_existing_variable_example_has_its_source_bound_payload_site :
  SourceAuxiliaryAt Q.example_context [(0, R.example_variable_source); (1, R.example_scope_source)] [1;3]
    V.variable_scope_chunks 0 0 0 (C.VariableField (C.BoundVariable 0 1)) 0 example_variable_node example_variable_observation.
Proof.
  destruct (A.every_selected_node_output_has_its_original_source_origin
    unit unit Q.example_context (0, R.example_variable_source) [] 0 M.selected_variable_machine 1 V.variable_observations 0
    example_variable_node example_variable_observation V.the_existing_variable_source_has_the_explicit_observation_roster
    eq_refl eq_refl) as [role [Horigin Hmain]].
  destruct role as [[field_index local_offset]|].
  - assert (Hfield_index : field_index = 0).
    { destruct Horigin as (declaration & projection & Hrow & Hheader & field & schema & field_observation & template &
        tokens & segments & mapped_fields & mapped_field & before_nodes & before_children & compiled & Hfield & Hrest).
      destruct field_index as [|field_index]; [reflexivity|]. destruct field_index; discriminate. }
    subst field_index.
    pose proof (proj1 (payload_leaf_origins_select_offset_zero_and_no_children
      unit unit Q.example_context (0, R.example_variable_source) [] 0 0 0 local_offset
      (C.VariableField (C.BoundVariable 0 1)) example_variable_node example_variable_observation Horigin eq_refl
      (leaf_variable (C.BoundVariable 0 1)))) as ->.
    exists (0, R.example_variable_source), (M.selected_variable_machine, V.variable_observations), 0, 1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|exact Horigin].
  - exfalso. specialize (proj1 Hmain eq_refl). lia.
Qed.

Example the_existing_variable_leaf_prepares_nine_bytes_before_its_actual_push :
  PayloadLeafObserved Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.successful_push_allocations
    (fun _ _ => true) 0 0 (C.VariableField (C.BoundVariable 0 1)) [B.variable_bytes (C.BoundVariable 0 1)]
    0 (V.variable_scope_prefix_state 0) 0
    [(N.DynamicBytes 0 (Some 0), 9); (N.DynamicSegments 0 (Some 0), 1)]
    (F.FieldCompleted (V.variable_scope_prefix_state 1)).
Proof.
  destruct (@a_source_bound_payload_leaf_uses_its_actual_bytes_and_existing_push
    unit unit Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.successful_push_allocations
    (fun _ _ => true) 0 0 (C.VariableField (C.BoundVariable 0 1)) 0 example_variable_node example_variable_observation
    (V.variable_scope_prefix_state 0) the_existing_variable_example_has_its_source_bound_payload_site
    (leaf_variable (C.BoundVariable 0 1))
    V.the_existing_variable_and_scope_arena_has_the_explicit_concrete_roster
    V.the_example_labels_retain_both_main_and_auxiliary_templates
    (V.every_prefix_of_the_existing_example_has_its_exact_resource_state 0 ltac:(lia))
    V.the_combined_variable_and_scope_output_fits_its_exact_resource_limits
    ltac:(intros projection slot tokens segments Hrole; inversion Hrole; subst; split; reflexivity)
    ltac:(intros; repeat split; reflexivity))
    as (segments & calls & after & (projection & slot & tokens & Hprojection & Hrole) & Hleaf & Hprefix).
  inversion Hrole; subst.
  assert (Hcalls : calls = [(N.DynamicBytes 0 (Some 0), 9); (N.DynamicSegments 0 (Some 0), 1)]).
  { destruct Hleaf as [_ [preparation [Hpreparation Hobserved]]].
    assert (Hprep : preparation = N.local_observation
      [(N.DynamicBytes 0 (Some 0), 9); (N.DynamicSegments 0 (Some 0), 1)]
      (N.PreparationReady [B.variable_bytes (C.BoundVariable 0 1)])).
    { inversion Hpreparation; subst; try reflexivity.
      match goal with Hcopy : CopiedFieldBytes (C.VariableField _) _ |- _ => inversion Hcopy end. }
    subst preparation. unfold PreparedAuxiliaryObserved in Hobserved.
    destruct (F.ready_preparation_passes_its_exact_value_and_preserves_call_order
      (list B.Bytes) (N.local_observation
        [(N.DynamicBytes 0 (Some 0), 9); (N.DynamicSegments 0 (Some 0), 1)]
        (N.PreparationReady [B.variable_bytes (C.BoundVariable 0 1)]))
      (V.variable_scope_prefix_state 0) _ calls (F.FieldCompleted after)
      [B.variable_bytes (C.BoundVariable 0 1)] eq_refl Hobserved)
      as (later_calls & Hcalls & Hpush).
    inversion Hpush; subst; try discriminate.
    match goal with Hdone : _ /\ _ = [] /\ _ |- _ => destruct Hdone as [_ [-> _]] end.
    reflexivity. }
  subst calls.
  pose proof (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hnodes [_ [Hchildren Hpayload]]].
  rewrite Hnodes in Hchildren, Hpayload. destruct after as [nodes children payload].
  cbn [U.emitted_nodes U.used_children U.used_payload_bytes] in Hnodes, Hchildren, Hpayload.
  subst nodes children payload. exact Hleaf.
Qed.

Example an_empty_sequence_is_a_vector_field_and_not_a_payload_leaf :
  VectorFieldInput (P.ProjectSequence (P.machine_op 10 [])) (C.SequenceRefs []) [] /\
  ~ PayloadLeaf (C.SequenceRefs []).
Proof. split; [constructor|intros H; inversion H]. Qed.

Example an_empty_pair_collection_is_not_a_vector_field :
  ~ VectorFieldInput (P.ProjectPairCollection 0 (P.machine_op 10 []) (P.machine_op 11 []) false)
    (C.CollectionRefs 0 []) [].
Proof. intros H. inversion H. Qed.

Example absent_and_present_empty_tokens_have_distinct_preparation_calls :
  FieldPayloadObserved 255 (fun _ _ => true) 2 3 (P.ProjectOptionalToken (P.machine_op 10 []) (P.machine_op 11 []))
    (C.OptionalTokenText None) 0 0 [] [] N.observe_no_payload /\
  FieldPayloadObserved 255 (fun _ _ => true) 2 3 (P.ProjectOptionalToken (P.machine_op 10 []) (P.machine_op 11 []))
    (C.OptionalTokenText (Some [])) 0 1 [] [[]]
    (N.local_observation [(N.DynamicBytes 2 (Some 3), 0); (N.DynamicSegments 2 (Some 3), 1)] (N.PreparationReady [[]])).
Proof.
  split; split; try constructor.
  change (PayloadHelpersObserved 255 (fun _ _ => true) 2 3 (C.OptionalTokenText (Some [])) [B.octet_bytes []]
    (N.prepare_single_segment (fun _ _ => true) (N.DynamicSegments 2 (Some 3))
      (N.prepare_copy_bytes (fun _ _ => true) (N.DynamicBytes 2 (Some 3)) (B.octet_bytes [])))).
  apply copied_payload_helpers. constructor.
Qed.

End RewriteProjectionFieldCases.
