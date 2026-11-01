From Stdlib Require Import List PeanoNat NArith Lia.
From IntegratedRewrite Require Import RewriteProjectionReferenceChecks.
Import ListNotations.
Module V := RewriteProjectionReferenceChecks.RewriteProjectionReferenceChecks.
Module Q := RewriteProjectionReferenceChecks.Q.
Module B := RewriteProjectionReferenceChecks.B.
Module A := RewriteProjectionReferenceChecks.A.
Module S := RewriteProjectionReferenceChecks.S.
Module D := RewriteProjectionReferenceChecks.D.
Module C := RewriteProjectionReferenceChecks.C.
Module P := RewriteProjectionRows.P.
Module G := RewriteProjectionRows.A.
Module O := RewriteProjectionRows.O.
Module K := RewriteProjectionRows.K.

Module RewriteProjectionRowChecks.

Definition ChildOrderObserved (observation : Q.FieldObservation) (raw_order : option bool) :=
  match Q.observed_projection observation with
  | P.ProjectSequence _ | P.ProjectInlineValueCollection _
  | P.ProjectInlinePairCollection _ _ | P.ProjectOptionalSequence _ _ =>
      raw_order = Some (Q.observed_canonicalize observation)
  | P.ProjectValueCollection _ _ order | P.ProjectPairCollection _ _ _ order =>
      raw_order = Some order /\ Q.observed_canonicalize observation = order
  | _ => raw_order = None /\ Q.observed_canonicalize observation = false
  end.

Definition TemplateSlots slots observations :=
  Forall2 (fun slot observation => slot = Q.abstract_template observation) slots observations.

Theorem exact_template_slots_derive_the_existing_structural_roster : forall slots observations,
  TemplateSlots slots observations -> slots = map Q.abstract_template observations.
Proof. intros slots observations Hslots. induction Hslots; cbn; congruence. Qed.

Definition TemplateSeparationChecks projection (observations : list B.OperatorObservation) : Prop :=
  match projection with
  | P.ProjectOptionalSequence _ _ | P.ProjectOptionalToken _ _ =>
      match observations with [first_template; second_template] => fst first_template <> fst second_template | _ => False end
  | P.ProjectInlinePathMap _ _ _ _ =>
      match observations with
      | [empty; set; map; pair_template] =>
          empty <> set /\ empty <> map /\ empty <> pair_template /\ set <> map /\ set <> pair_template /\ map <> pair_template
      | _ => False
      end
  | _ => True
  end.

Theorem actual_pairwise_checks_derive_existing_template_separation : forall projection observations,
  TemplateSeparationChecks projection observations -> Q.RuntimeTemplateSeparation projection observations.
Proof.
  intros projection observations. destruct projection; cbn; try tauto.
  destruct observations as [|empty [|set [|map [|pair [|extra later]]]]]; cbn; try tauto.
  intros [Hes [Hem [Hep [Hsm [Hsp Hmp]]]]]. repeat constructor; cbn; intuition congruence.
Qed.

Definition FieldChecks position width schema observation raw_order :=
  B.U32Fits position /\
  ChildOrderObserved observation raw_order /\
  Q.SchemaCompatible position width schema
    (Q.observed_projection observation) (Q.observed_canonicalize observation) /\
  Forall B.OperatorFits (Q.observed_templates observation) /\
  TemplateSlots (Q.projection_templates (Q.observed_projection observation))
    (Q.observed_templates observation) /\
  TemplateSeparationChecks (Q.observed_projection observation) (Q.observed_templates observation).

Theorem actual_field_observations_derive_existing_field_compatibility :
  forall position width schema observation raw_order,
  FieldChecks position width schema observation raw_order -> Q.FieldCompatible position width schema observation.
Proof.
  intros position width schema observation raw_order [Hfinite [Horder [Hschema [Hfits [Htemplates Hseparation]]]]].
  split; [exact Hfits|]. split.
  - apply exact_template_slots_derive_the_existing_structural_roster. exact Htemplates.
  - split; [exact Hschema|]. apply actual_pairwise_checks_derive_existing_template_separation. exact Hseparation.
Qed.

Theorem actual_field_observations_derive_existing_decoder_validity :
  forall position width schema observation raw_order,
  FieldChecks position width schema observation raw_order -> P.projection_valid (Q.observed_projection observation).
Proof.
  intros. eapply Q.actual_field_checks_derive_the_existing_decoder_validity.
  eapply actual_field_observations_derive_existing_field_compatibility; eauto.
Qed.

Theorem a_field_observation_retains_one_exact_raw_child_order :
  forall observation left right,
  ChildOrderObserved observation left -> ChildOrderObserved observation right -> left = right.
Proof.
  intros [projection templates canonicalize] left right.
  unfold ChildOrderObserved; cbn. destruct projection; intuition congruence.
Qed.

Definition FieldRosterChecks position width schemas observations orders :=
  length schemas = length observations /\ length observations = length orders /\
  forall offset schema observation order,
    nth_error schemas offset = Some schema -> nth_error observations offset = Some observation ->
    nth_error orders offset = Some order -> FieldChecks (position + offset) width schema observation order.

Theorem indexed_field_checks_derive_the_existing_complete_field_roster :
  forall schemas observations orders position width,
  FieldRosterChecks position width schemas observations orders ->
  Q.FieldsCompatible position width schemas observations.
Proof.
  induction schemas as [|schema schemas IH]; intros [|observation observations] [|order orders]
    position width [Hlength [Horders Hchecks]]; cbn in Hlength, Horders; try discriminate; [exact I|].
  cbn [Q.FieldsCompatible]. split.
  - pose proof (Hchecks 0 schema observation order eq_refl eq_refl eq_refl) as Hfirst.
    rewrite Nat.add_0_r in Hfirst.
    eapply actual_field_observations_derive_existing_field_compatibility; exact Hfirst.
  - apply (IH observations orders (S position) width). split; [lia|]. split; [lia|].
    intros offset later next next_order Hschema Hobservation Horder.
    replace (S position + offset) with (position + S offset) by lia.
    exact (Hchecks (S offset) later next next_order Hschema Hobservation Horder).
Qed.

Theorem indexed_field_checks_retain_every_schema_and_order_occurrence :
  forall schemas observations orders position width offset schema,
  FieldRosterChecks position width schemas observations orders -> nth_error schemas offset = Some schema ->
  exists observation order,
    nth_error observations offset = Some observation /\ nth_error orders offset = Some order /\
    FieldChecks (position + offset) width schema observation order.
Proof.
  intros schemas observations orders position width offset schema [Hlength [Horders Hchecks]] Hschema.
  assert (Hbound : offset < length schemas).
  { apply (proj1 (nth_error_Some schemas offset)). rewrite Hschema. discriminate. }
  assert (Hobservation : nth_error observations offset <> None).
  { apply (proj2 (nth_error_Some observations offset)). lia. }
  assert (Horder : nth_error orders offset <> None).
  { apply (proj2 (nth_error_Some orders offset)). lia. }
  destruct (nth_error observations offset) as [observation|] eqn:Hobs; [|contradiction].
  destruct (nth_error orders offset) as [order|] eqn:Hord; [|contradiction].
  exists observation, order. split; [reflexivity|]. split; [reflexivity|]. eapply Hchecks; eauto.
Qed.

Definition RowChecks index declaration projection orders :=
  B.U32Fits index /\
  Q.machine_operator_id projection = index /\
  Q.signature_operator_id declaration = Q.machine_operator_id projection /\
  G.layout_discriminant (Q.signature_layout declaration) = N.to_nat (fst (Q.machine_main projection)) /\
  Q.signature_label declaration = Q.machine_label projection /\
  B.OperatorFits (Q.machine_main projection) /\
  FieldRosterChecks 0 (length (Q.machine_fields projection))
    (Q.signature_fields declaration) (Q.machine_fields projection) orders.

Theorem indexed_row_checks_derive_existing_row_compatibility : forall index declaration projection orders,
  RowChecks index declaration projection orders -> Q.RowCompatible declaration projection.
Proof.
  intros index declaration projection orders [Hfinite [Hindex [Hid [Hdiscriminant [Hlabel [Hmain Hfields]]]]]].
  split; [exact Hid|]. split; [exact Hdiscriminant|]. split; [exact Hlabel|]. split; [exact Hmain|].
  destruct Hfields as [Hlength Hrest]. rewrite Hlength.
  eapply indexed_field_checks_derive_the_existing_complete_field_roster. split; eassumption.
Qed.

Theorem indexed_row_checks_retain_actual_dense_ids : forall index declaration projection orders,
  RowChecks index declaration projection orders ->
  Q.signature_operator_id declaration = index /\ Q.machine_operator_id projection = index.
Proof. intros index declaration projection orders [Hfinite [Hindex [Hid Hrest]]]. split; congruence. Qed.

Definition ImageChecksFrom start declarations projections orders :=
  length declarations = length projections /\ length projections = length orders /\
  forall offset declaration projection field_orders,
    nth_error declarations offset = Some declaration -> nth_error projections offset = Some projection ->
    nth_error orders offset = Some field_orders -> RowChecks (start + offset) declaration projection field_orders.

Theorem indexed_image_checks_derive_the_existing_dense_row_roster :
  forall declarations projections orders start,
  ImageChecksFrom start declarations projections orders -> Q.RowsCheckedFrom start declarations projections.
Proof.
  induction declarations as [|declaration declarations IH]; intros [|projection projections] [|orders later_orders]
    start [Hlength [Horders Hchecks]]; cbn in Hlength, Horders; try discriminate; [exact I|].
  pose proof (Hchecks 0 declaration projection orders eq_refl eq_refl eq_refl) as Hfirst.
  rewrite Nat.add_0_r in Hfirst.
  destruct (indexed_row_checks_retain_actual_dense_ids _ _ _ _ Hfirst) as [Hsource Hmachine].
  cbn [Q.RowsCheckedFrom]. split; [exact Hsource|]. split; [exact Hmachine|]. split.
  - eapply indexed_row_checks_derive_existing_row_compatibility; exact Hfirst.
  - apply (IH projections later_orders (S start)). split; [lia|]. split; [lia|].
    intros offset next following field_orders Hdeclaration Hprojection Hfield_orders.
    replace (S start + offset) with (start + S offset) by lia.
    exact (Hchecks (S offset) next following field_orders Hdeclaration Hprojection Hfield_orders).
Qed.

Definition ImageChecks {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings) orders :=
  ImageChecksFrom 0 (Q.context_signature context) (Q.context_image context) orders.

Theorem actual_indexed_image_checks_derive_existing_rows_checked :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) orders,
  ImageChecks context orders -> Q.RowsChecked context.
Proof. intros. eapply indexed_image_checks_derive_the_existing_dense_row_roster; eauto. Qed.

Theorem checked_local_image_and_raw_nodes_construct_the_existing_concrete_arena :
  forall Grammar Bindings RawNode (context : Q.ProjectionContext Grammar Bindings)
    (raw_operator : RawNode -> nat) (raw_payload : RawNode -> option C.Scalar)
    (raw_fields : RawNode -> list C.Field) raw orders,
  ImageChecks context orders -> V.RawArenaChecks context raw_operator raw_payload raw_fields raw ->
  exists sources emitted roots chunks concrete,
    S.RosterReification context raw_operator raw_payload raw_fields raw sources /\
    D.ArenaAdmission context sources /\ A.ArenaMaterialization context sources emitted roots chunks concrete.
Proof.
  intros. eapply V.raw_checks_and_existing_rows_construct_the_complete_concrete_arena; [|eassumption].
  eapply actual_indexed_image_checks_derive_existing_rows_checked; eauto.
Qed.

Definition scope_observation schema template := Q.field_observation
  (P.ProjectScope (O.scope_domain schema) (Q.abstract_template template)) [template] false.
Definition opaque_observation schema template := Q.field_observation
  (P.ProjectOpaque schema (Q.abstract_template template)) [template] false.

Theorem scope_projection_metadata_comes_from_the_selected_schema : forall position width schema template,
  B.U32Fits position -> B.OperatorFits template -> FieldChecks position width (Q.SchemaScope schema) (scope_observation schema template) None.
Proof.
  intros position width schema template Hfinite Htemplate. unfold FieldChecks. split; [exact Hfinite|].
  unfold ChildOrderObserved, scope_observation. cbn.
  split; [auto|]. split; [auto|]. split; [constructor; [assumption|constructor]|]. split; [repeat constructor|exact I].
Qed.

Theorem opaque_projection_metadata_comes_from_the_selected_schema : forall position width schema template,
  B.U32Fits position -> B.OperatorFits template -> FieldChecks position width (Q.SchemaOpaque schema) (opaque_observation schema template) None.
Proof.
  intros position width schema template Hfinite Htemplate. unfold FieldChecks. split; [exact Hfinite|].
  unfold ChildOrderObserved, opaque_observation. cbn.
  split; [auto|]. split; [auto|]. split; [constructor; [assumption|constructor]|]. split; [repeat constructor|exact I].
Qed.

Theorem changed_raw_sequence_order_cannot_pass_the_existing_branch : forall position width category template templates canonicalize,
  ~ FieldChecks position width (Q.SchemaSequence category)
    (Q.field_observation (P.ProjectSequence template) templates canonicalize) (Some true).
Proof.
  intros position width category template templates canonicalize [_ [Horder [Hschema Hrest]]].
  cbn in Horder, Hschema. congruence.
Qed.

Theorem nonzero_inline_position_cannot_pass_the_existing_branch : forall width value kind order,
  ~ FieldChecks 1 width (Q.SchemaCollection kind None value)
    (Q.field_observation (P.ProjectInlineValueCollection (Q.collection_code kind)) [] (Q.collection_canonicalize kind)) order.
Proof.
  intros width value kind order [_ [_ [Hschema _]]].
  eapply Q.a_nonzero_inline_field_position_is_refused_by_the_existing_check; exact Hschema.
Qed.

Theorem multiple_fields_cannot_pass_the_existing_inline_branch : forall value kind order,
  ~ FieldChecks 0 2 (Q.SchemaCollection kind None value)
    (Q.field_observation (P.ProjectInlineValueCollection (Q.collection_code kind)) [] (Q.collection_canonicalize kind)) order.
Proof.
  intros value kind order [_ [_ [Hschema _]]].
  eapply Q.a_second_field_is_refused_by_the_existing_inline_check; exact Hschema.
Qed.

Example exact_runtime_id_zero_and_discriminant_thirty_seven_pass_row_checks :
  RowChecks 0 Q.different_discriminant_declaration Q.different_discriminant_projection [].
Proof.
  unfold RowChecks. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; [vm_compute; reflexivity|constructor]|].
  split; [reflexivity|]. split; [reflexivity|].
  intros offset schema observation order Hmissing. destruct offset; discriminate Hmissing.
Qed.

Example the_original_variable_and_scope_image_passes_indexed_checks :
  ImageChecks Q.example_context [[None]; [None]].
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  intros [|[|offset]] declaration projection orders Hdeclaration Hprojection Horders;
    cbn in Hdeclaration, Hprojection, Horders; try (destruct offset; discriminate);
    injection Hdeclaration as <-; injection Hprojection as <-; injection Horders as <-.
  - unfold RowChecks. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [repeat constructor; vm_compute; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    intros [|offset] schema observation order Hschema Hobservation Horder;
      cbn in Hschema, Hobservation, Horder; try (destruct offset; discriminate);
      injection Hschema as <-; injection Hobservation as <-; injection Horder as <-.
    unfold FieldChecks. split; [vm_compute; reflexivity|]. unfold ChildOrderObserved. cbn.
    split; [auto|]. split; [reflexivity|]. split; [repeat constructor; vm_compute; reflexivity|].
    split; [repeat constructor|exact I].
  - unfold RowChecks. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [repeat constructor; vm_compute; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    intros [|offset] schema observation order Hschema Hobservation Horder;
      cbn in Hschema, Hobservation, Horder; try (destruct offset; discriminate);
      injection Hschema as <-; injection Hobservation as <-; injection Horder as <-.
    apply scope_projection_metadata_comes_from_the_selected_schema.
    + vm_compute; reflexivity.
    + repeat constructor; vm_compute; reflexivity.
Qed.

Example original_local_image_and_node_checks_construct_the_concrete_projection :
  exists sources emitted roots chunks concrete,
    S.RosterReification Q.example_context (@fst nat (C.Node C.CoreOp))
      V.example_payload V.example_fields V.example_raw sources /\
    D.ArenaAdmission Q.example_context sources /\
    A.ArenaMaterialization Q.example_context sources emitted roots chunks concrete.
Proof.
  eapply checked_local_image_and_raw_nodes_construct_the_existing_concrete_arena.
  - exact the_original_variable_and_scope_image_passes_indexed_checks.
  - exact V.the_existing_raw_variable_scope_roster_passes_the_local_checks.
Qed.

Theorem changed_scope_metadata_cannot_pass_local_field_checks : forall position width schema domain template templates order,
  domain <> O.scope_domain schema ->
  ~ FieldChecks position width (Q.SchemaScope schema)
    (Q.field_observation (P.ProjectScope domain template) templates false) order.
Proof.
  intros position width schema domain template templates order Hdifferent [_ [_ [Hschema _]]].
  cbn in Hschema. tauto.
Qed.

Theorem changed_opaque_metadata_cannot_pass_local_field_checks : forall position width schema actual template templates order,
  actual <> schema ->
  ~ FieldChecks position width (Q.SchemaOpaque schema)
    (Q.field_observation (P.ProjectOpaque actual template) templates false) order.
Proof.
  intros position width schema actual template templates order Hdifferent [_ [_ [Hschema _]]].
  cbn in Hschema. tauto.
Qed.

Theorem a_missing_runtime_row_cannot_pass_the_indexed_image_checks : forall start declaration declarations orders,
  ~ ImageChecksFrom start (declaration :: declarations) [] orders.
Proof. intros start declaration declarations orders [Hlength _]. discriminate Hlength. Qed.

Theorem a_changed_runtime_row_id_cannot_pass_the_indexed_row_checks : forall index declaration projection orders,
  Q.machine_operator_id projection <> index -> ~ RowChecks index declaration projection orders.
Proof. intros index declaration projection orders Hdifferent [_ [Hid _]]. contradiction. Qed.

Example pair_field_slots_retain_spine_before_pair :
  TemplateSlots (Q.projection_templates (P.ProjectPairCollection 3
    (Q.abstract_template Q.example_variable_template) (Q.abstract_template Q.example_scope_template) false))
    [Q.example_variable_template; Q.example_scope_template].
Proof. repeat constructor. Qed.

Example reversing_distinct_pair_slots_fails_exact_template_observation :
  ~ TemplateSlots (Q.projection_templates (P.ProjectPairCollection 3
    (Q.abstract_template Q.example_variable_template) (Q.abstract_template Q.example_scope_template) false))
    [Q.example_scope_template; Q.example_variable_template].
Proof. intros Hslots. apply exact_template_slots_derive_the_existing_structural_roster in Hslots. discriminate Hslots. Qed.

Theorem equal_optional_discriminants_fail_even_when_segments_differ : forall discriminant first_segments second_segments,
  ~ TemplateSeparationChecks (P.ProjectOptionalToken
    (Q.abstract_template (discriminant, first_segments)) (Q.abstract_template (discriminant, second_segments)))
    [(discriminant, first_segments); (discriminant, second_segments)].
Proof. intros discriminant first_segments second_segments Hsame. exact (Hsame eq_refl). Qed.

Example pathmap_templates_can_share_a_discriminant_with_distinct_segments :
  TemplateSeparationChecks (P.ProjectInlinePathMap
    (Q.abstract_template (7%N, [])) (Q.abstract_template (7%N, [[]]))
    (Q.abstract_template (7%N, [[Ascii.ascii_of_nat 0]])) (Q.abstract_template (7%N, [[Ascii.ascii_of_nat 1]])))
    [(7%N, []); (7%N, [[]]); (7%N, [[Ascii.ascii_of_nat 0]]); (7%N, [[Ascii.ascii_of_nat 1]])].
Proof. cbn. repeat split; discriminate. Qed.

End RewriteProjectionRowChecks.
