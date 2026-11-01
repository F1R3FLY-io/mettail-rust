From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionSourceEntry.
Import ListNotations.
Module S := RewriteProjectionSourceEntry.RewriteProjectionSourceEntry.
Module D := RewriteProjectionSourceEntry.D.
Module Q := RewriteProjectionSourceEntry.Q.
Module E := RewriteProjectionSourceEntry.E.
Module C := RewriteProjectionSourceEntry.C.
Module G := RewriteProjectionSourceEntry.G.
Module A := RewriteProjectionSourceEntry.A.
Module R := RewriteProjectionRows.R.
Module B := RewriteProjectionRows.B.

Module RewriteProjectionReferenceChecks.

Section OriginalRuntimeNodes.
Context {Grammar Bindings RawNode : Type} (context : Q.ProjectionContext Grammar Bindings).
Variables raw_operator : RawNode -> nat.
Variables raw_payload : RawNode -> option C.Scalar.
Variables raw_fields : RawNode -> list C.Field.

Definition RawReferenceCheck (raw : list RawNode) parent expected target :=
  target < parent /\
  exists node declaration,
    nth_error raw target = Some node /\
    nth_error (Q.context_signature context) (raw_operator node) = Some declaration /\
    Q.signature_operator_id declaration = raw_operator node /\
    G.layout_category (Q.signature_layout declaration) = expected.

Theorem raw_reference_checks_derive_the_existing_typed_reference : forall raw sources parent expected target,
  S.RosterReification context raw_operator raw_payload raw_fields raw sources ->
  RawReferenceCheck raw parent expected target -> D.TypedReference context sources parent expected target.
Proof.
  intros raw sources parent expected target Hroster [Hbefore [node [declaration [Hnode [Hlookup [Hid Hcategory]]]]]].
  eapply S.reified_target_headers_supply_the_original_typed_reference; eassumption.
Qed.

Theorem forward_and_self_references_fail_the_raw_check : forall raw parent expected target,
  parent <= target -> ~ RawReferenceCheck raw parent expected target.
Proof. intros raw parent expected target Hnot_before [Hbefore _]. lia. Qed.

Theorem missing_raw_targets_fail_the_reference_check : forall raw parent expected target,
  nth_error raw target = None -> ~ RawReferenceCheck raw parent expected target.
Proof. intros raw parent expected target Hmissing [_ [node [declaration [Hnode _]]]]. congruence. Qed.

Theorem raw_target_lookup_determines_its_only_admitted_category : forall raw parent target left right,
  RawReferenceCheck raw parent left target -> RawReferenceCheck raw parent right target -> left = right.
Proof.
  intros raw parent target left right
    [_ [node [declaration [Hnode [Hlookup [Hid Hleft]]]]]]
    [_ [other [second [Hother [Hsecond [Hother_id Hright]]]]]].
  assert (node = other) by congruence. subst other.
  assert (declaration = second) by congruence. subst second. congruence.
Qed.

Definition RawFieldChecks raw parent schema field :=
  D.StructuralFieldAdmission schema field /\
  Forall2 (RawReferenceCheck raw parent) (D.reference_categories schema field) (C.field_refs field).

Theorem ordered_raw_checks_derive_the_existing_field_reference_typing :
  forall raw sources parent schema field,
  S.RosterReification context raw_operator raw_payload raw_fields raw sources ->
  Forall2 (RawReferenceCheck raw parent) (D.reference_categories schema field) (C.field_refs field) ->
  D.FieldReferencesTyped context sources parent schema field.
Proof.
  intros raw sources parent schema field Hroster Hchecks.
  change (Forall2 (D.TypedReference context sources parent) (D.reference_categories schema field) (C.field_refs field)).
  revert Hchecks. generalize (D.reference_categories schema field), (C.field_refs field).
  intros categories references Hchecks. induction Hchecks; constructor;
    [eapply raw_reference_checks_derive_the_existing_typed_reference; eauto|exact IHHchecks].
Qed.

Theorem raw_field_checks_derive_schema_relative_field_admission : forall raw sources parent schema field,
  S.RosterReification context raw_operator raw_payload raw_fields raw sources ->
  RawFieldChecks raw parent schema field -> D.FieldAdmission context sources parent schema field.
Proof.
  intros raw sources parent schema field Hroster [Hstructural Hreferences].
  split; [exact Hstructural|]. eapply ordered_raw_checks_derive_the_existing_field_reference_typing; eauto.
Qed.

Theorem raw_checks_retain_every_reference_occurrence_in_order :
  forall raw parent categories references,
  Forall2 (RawReferenceCheck raw parent) categories references ->
  forall position expected, nth_error categories position = Some expected ->
  exists target, nth_error references position = Some target /\ RawReferenceCheck raw parent expected target.
Proof.
  intros raw parent categories references Hchecks. induction Hchecks; intros [|position] expected Hexpected; cbn in Hexpected; try discriminate.
  - injection Hexpected as <-. exists y. split; [reflexivity|exact H].
  - destruct (IHHchecks _ _ Hexpected) as [target [Htarget Hchecked]]. exists target. split; assumption.
Qed.

Theorem raw_field_checks_preserve_the_exact_reference_count : forall raw parent schema field,
  RawFieldChecks raw parent schema field -> length (D.reference_categories schema field) = length (C.field_refs field).
Proof. intros raw parent schema field [_ Hreferences]. induction Hreferences; cbn; congruence. Qed.

Theorem ordered_raw_field_rosters_derive_existing_field_admission : forall raw sources parent schemas fields,
  S.RosterReification context raw_operator raw_payload raw_fields raw sources ->
  Forall2 (RawFieldChecks raw parent) schemas fields ->
  Forall2 (D.FieldAdmission context sources parent) schemas fields.
Proof.
  intros raw sources parent schemas fields Hroster Hfields. induction Hfields; constructor; auto.
  eapply raw_field_checks_derive_schema_relative_field_admission; eauto.
Qed.

Definition RawNodeChecks raw parent node :=
  exists declaration tokens segments,
    nth_error (Q.context_signature context) (raw_operator node) = Some declaration /\
    Q.signature_operator_id declaration = raw_operator node /\
    Forall2 (RawFieldChecks raw parent) (Q.signature_fields declaration) (raw_fields node) /\
    E.MainPayloadOrigin (Q.signature_payload_schema declaration) (raw_payload node) tokens segments.

Definition RawArenaChecks raw :=
  forall index node, nth_error raw index = Some node -> RawNodeChecks raw index node.

Theorem raw_node_checks_derive_the_existing_node_consequences : forall raw sources parent node,
  S.RosterReification context raw_operator raw_payload raw_fields raw sources ->
  RawNodeChecks raw parent node ->
  S.RawNodeConsequences context raw_operator raw_payload raw_fields sources parent node.
Proof.
  intros raw sources parent node Hroster [declaration [tokens [segments [Hlookup [Hid [Hfields Hpayload]]]]]].
  exists declaration, tokens, segments. split; [exact Hlookup|]. split; [exact Hid|].
  split; [eapply ordered_raw_field_rosters_derive_existing_field_admission; eauto|exact Hpayload].
Qed.

Theorem raw_arena_checks_construct_the_exact_source_reification : forall raw,
  RawArenaChecks raw -> exists sources, S.RosterReification context raw_operator raw_payload raw_fields raw sources.
Proof.
  intros raw Hchecks. apply S.exact_runtime_lookups_construct_the_original_source_roster.
  intros node Hin. apply In_nth_error in Hin as [index Hnode].
  destruct (Hchecks index node Hnode) as [declaration [tokens [segments [Hlookup [Hid Hrest]]]]].
  exists declaration. auto.
Qed.

Theorem raw_arena_checks_derive_admission_without_a_typed_reference_premise : forall raw,
  RawArenaChecks raw -> exists sources,
    S.RosterReification context raw_operator raw_payload raw_fields raw sources /\ D.ArenaAdmission context sources.
Proof.
  intros raw Hchecks. destruct (raw_arena_checks_construct_the_exact_source_reification _ Hchecks) as [sources Hroster].
  exists sources. split; [exact Hroster|].
  eapply S.original_roster_observations_supply_the_existing_arena_admission; [exact Hroster|].
  intros index node Hnode. eapply raw_node_checks_derive_the_existing_node_consequences; [exact Hroster|exact (Hchecks index node Hnode)].
Qed.

Theorem raw_checks_and_existing_rows_construct_the_complete_concrete_arena : forall raw,
  Q.RowsChecked context -> RawArenaChecks raw ->
  exists sources emitted roots chunks concrete,
    S.RosterReification context raw_operator raw_payload raw_fields raw sources /\
    D.ArenaAdmission context sources /\ A.ArenaMaterialization context sources emitted roots chunks concrete.
Proof.
  intros raw Hrows Hchecks.
  destruct (raw_arena_checks_derive_admission_without_a_typed_reference_premise _ Hchecks) as [sources [Hroster Hadmitted]].
  destruct (D.independent_source_admission_constructs_the_existing_concrete_arena _ _ _ _ Hrows Hadmitted)
    as [emitted [roots [chunks [concrete Harena]]]].
  exists sources, emitted, roots, chunks, concrete. split; [exact Hroster|]. split; assumption.
Qed.

End OriginalRuntimeNodes.

Definition example_raw := [(0, R.example_variable_source); (1, R.example_scope_source)].
Definition example_payload (node : Q.SourceNode) := C.core_payload (C.node_op (snd node)).
Definition example_fields (node : Q.SourceNode) := C.node_fields (snd node).

Example the_original_scope_body_passes_its_actual_raw_category_check :
  RawReferenceCheck Q.example_context (@fst nat (C.Node C.CoreOp)) example_raw 1 0 0.
Proof.
  split; [lia|]. exists (0, R.example_variable_source), Q.example_variable_declaration.
  repeat split; reflexivity.
Qed.

Example the_original_scope_body_fails_a_changed_raw_category_check :
  ~ RawReferenceCheck Q.example_context (@fst nat (C.Node C.CoreOp)) example_raw 1 1 0.
Proof.
  intros Hwrong.
  pose proof (raw_target_lookup_determines_its_only_admitted_category _ _ _ _ _ _ _
    the_original_scope_body_passes_its_actual_raw_category_check Hwrong). discriminate.
Qed.

Example a_forward_raw_body_reference_is_refused :
  ~ RawReferenceCheck Q.example_context (@fst nat (C.Node C.CoreOp)) example_raw 0 1 1.
Proof. apply forward_and_self_references_fail_the_raw_check. lia. Qed.

Example repeated_raw_references_retain_both_ordered_occurrences :
  RawFieldChecks Q.example_context (@fst nat (C.Node C.CoreOp)) example_raw 1
    (Q.SchemaSequence 0) (C.SequenceRefs [0;0]).
Proof.
  split; [split; exact I|]. constructor; [exact the_original_scope_body_passes_its_actual_raw_category_check|].
  constructor; [exact the_original_scope_body_passes_its_actual_raw_category_check|constructor].
Qed.

Example the_existing_raw_variable_scope_roster_passes_the_local_checks :
  RawArenaChecks Q.example_context (@fst nat (C.Node C.CoreOp)) example_payload example_fields example_raw.
Proof.
  intros [|[|index]] node Hnode; cbn in Hnode; try (destruct index; discriminate); injection Hnode as <-.
  - exists Q.example_variable_declaration, [], [].
    split; [reflexivity|]. split; [reflexivity|]. split; [|constructor].
    constructor; [|constructor]. split.
    + split; [exact I|]. unfold E.FieldPayloadFits, B.VariableFits, B.U32Fits, B.WordFits. split; vm_compute; reflexivity.
    + constructor.
  - exists Q.example_scope_declaration, [], [].
    split; [reflexivity|]. split; [reflexivity|]. split; [|constructor].
    constructor; [|constructor]. split.
    + split.
      * split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. discriminate Hmaximum.
      * unfold E.FieldPayloadFits, B.U32Fits, B.WordFits. vm_compute. reflexivity.
    + constructor; [exact the_original_scope_body_passes_its_actual_raw_category_check|constructor].
Qed.

Example the_existing_raw_roster_constructs_its_concrete_projection :
  exists sources emitted roots chunks concrete,
    S.RosterReification Q.example_context (@fst nat (C.Node C.CoreOp)) example_payload example_fields example_raw sources /\
    D.ArenaAdmission Q.example_context sources /\
    A.ArenaMaterialization Q.example_context sources emitted roots chunks concrete.
Proof.
  apply raw_checks_and_existing_rows_construct_the_complete_concrete_arena.
  - exact (proj1 Q.variable_and_scope_rows_have_constructive_checked_selection).
  - exact the_existing_raw_variable_scope_roster_passes_the_local_checks.
Qed.

End RewriteProjectionReferenceChecks.
