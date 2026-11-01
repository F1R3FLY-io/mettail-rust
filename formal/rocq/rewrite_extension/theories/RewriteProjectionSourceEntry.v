From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionAdmission.
Import ListNotations.
Module D := RewriteProjectionAdmission.RewriteProjectionAdmission.
Module Q := RewriteProjectionAdmission.Q.
Module E := RewriteProjectionAdmission.E.
Module C := RewriteProjectionAdmission.C.
Module G := RewriteProjectionAdmission.G.
Module A := RewriteProjectionAdmission.A.
Module V := RewriteProjectionAdmission.V.

Module RewriteProjectionSourceEntry.

Definition source_header declaration payload :=
  C.core_op (G.layout_category (Q.signature_layout declaration))
    (G.layout_constructor (Q.signature_layout declaration))
    (G.layout_discriminant (Q.signature_layout declaration)) payload.

Definition SourceReification {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    operator payload fields source :=
  exists declaration,
    nth_error (Q.context_signature context) operator = Some declaration /\
    Q.signature_operator_id declaration = operator /\
    source = (operator, C.node (source_header declaration payload) fields).

Theorem source_reification_uses_the_exact_indexed_signature_header :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) operator payload fields source,
  SourceReification context operator payload fields source ->
  exists declaration,
    nth_error (Q.context_signature context) operator = Some declaration /\
    Q.signature_operator_id declaration = operator /\
    Q.HeaderMatches declaration (C.node_op (snd source)).
Proof.
  intros Grammar Bindings context operator payload fields source [declaration [Hlookup [Hid ->]]].
  exists declaration. split; [exact Hlookup|]. split; [exact Hid|]. repeat split; reflexivity.
Qed.

Theorem source_reification_preserves_operator_payload_and_field_order :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) operator payload fields source,
  SourceReification context operator payload fields source ->
  fst source = operator /\ C.core_payload (C.node_op (snd source)) = payload /\ C.node_fields (snd source) = fields.
Proof.
  intros Grammar Bindings context operator payload fields source [declaration [Hlookup [Hid ->]]].
  repeat split; reflexivity.
Qed.

Theorem exact_signature_lookup_constructs_source_reification :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) operator declaration payload fields,
  nth_error (Q.context_signature context) operator = Some declaration -> Q.signature_operator_id declaration = operator ->
  SourceReification context operator payload fields (operator, C.node (source_header declaration payload) fields).
Proof. intros. exists declaration. auto. Qed.

Theorem source_reification_is_determined_by_the_actual_context_and_inputs :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) operator payload fields left right,
  SourceReification context operator payload fields left -> SourceReification context operator payload fields right -> left = right.
Proof.
  intros Grammar Bindings context operator payload fields left right
    [declaration [Hlookup [Hid ->]]] [other [Hother [Hother_id ->]]].
  assert (declaration = other) by congruence. now subst.
Qed.

Theorem unknown_runtime_operator_has_no_source_reification :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) operator payload fields source,
  nth_error (Q.context_signature context) operator = None -> ~ SourceReification context operator payload fields source.
Proof. intros Grammar Bindings context operator payload fields source Hmissing [declaration [Hlookup _]]. congruence. Qed.

Theorem nonmatching_runtime_operator_id_has_no_source_reification :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) operator declaration payload fields source,
  nth_error (Q.context_signature context) operator = Some declaration -> Q.signature_operator_id declaration <> operator ->
  ~ SourceReification context operator payload fields source.
Proof.
  intros Grammar Bindings context operator declaration payload fields source Hlookup Hwrong [other [Hother [Hid _]]].
  assert (declaration = other) by congruence. subst. contradiction.
Qed.

Section OriginalNodeRoster.
Context {Grammar Bindings RawNode : Type} (context : Q.ProjectionContext Grammar Bindings).
Variables raw_operator : RawNode -> nat.
Variables raw_payload : RawNode -> option C.Scalar.
Variables raw_fields : RawNode -> list C.Field.

Definition NodeReification raw source := SourceReification context (raw_operator raw) (raw_payload raw) (raw_fields raw) source.
Definition RosterReification raw sources := Forall2 NodeReification raw sources.

Theorem reified_node_rosters_preserve_each_original_occurrence : forall raw sources index node,
  RosterReification raw sources -> nth_error raw index = Some node ->
  exists source, nth_error sources index = Some source /\ NodeReification node source.
Proof.
  intros raw sources index node Hroster. revert index node.
  induction Hroster; intros [|index] node Hnode; cbn in Hnode; try discriminate.
  - injection Hnode as <-. exists y. split; [reflexivity|exact H].
  - destruct (IHHroster _ _ Hnode) as [source [Hsource Hreified]]. exists source. split; assumption.
Qed.

Theorem reified_node_rosters_have_the_original_length : forall raw sources,
  RosterReification raw sources -> length raw = length sources.
Proof. intros raw sources Hroster. induction Hroster; cbn; congruence. Qed.

Theorem reified_node_rosters_are_determined : forall raw left right,
  RosterReification raw left -> RosterReification raw right -> left = right.
Proof.
  intros raw left right Hleft. revert right. induction Hleft; intros right Hright; inversion Hright; subst; [reflexivity|].
  f_equal; [eapply source_reification_is_determined_by_the_actual_context_and_inputs; eauto|eauto].
Qed.

Theorem exact_runtime_lookups_construct_the_original_source_roster : forall raw,
  (forall node, In node raw -> exists declaration,
    nth_error (Q.context_signature context) (raw_operator node) = Some declaration /\
    Q.signature_operator_id declaration = raw_operator node) ->
  exists sources, RosterReification raw sources.
Proof.
  induction raw as [|node later IH]; intros Hlookups.
  - exists []; constructor.
  - destruct (Hlookups node (or_introl eq_refl)) as [declaration [Hlookup Hid]].
    destruct (IH ltac:(intros item Hin; apply Hlookups; right; exact Hin)) as [sources Hsources].
    exists ((raw_operator node, C.node (source_header declaration (raw_payload node)) (raw_fields node)) :: sources).
    constructor; [apply exact_signature_lookup_constructs_source_reification; assumption|exact Hsources].
Qed.

Definition RawNodeConsequences sources index node :=
  exists declaration tokens segments,
    nth_error (Q.context_signature context) (raw_operator node) = Some declaration /\
    Q.signature_operator_id declaration = raw_operator node /\
    Forall2 (D.FieldAdmission context sources index) (Q.signature_fields declaration) (raw_fields node) /\
    E.MainPayloadOrigin (Q.signature_payload_schema declaration) (raw_payload node) tokens segments.

Theorem reification_derives_source_admission_from_original_field_observations : forall sources index raw source,
  NodeReification raw source -> RawNodeConsequences sources index raw -> D.SourceAdmission context sources index source.
Proof.
  intros sources index raw source [declaration [Hlookup [Hid ->]]]
    [other [tokens [segments [Hother [Hother_id [Hfields Hpayload]]]]]].
  assert (declaration = other) by congruence. subst other.
  exists declaration, tokens, segments. split; [exact Hlookup|]. split; [exact Hid|].
  split; [repeat split; reflexivity|]. split; assumption.
Qed.

Theorem original_roster_observations_supply_the_existing_arena_admission : forall raw sources,
  RosterReification raw sources ->
  (forall index node, nth_error raw index = Some node -> RawNodeConsequences sources index node) ->
  D.ArenaAdmission context sources.
Proof.
  intros raw sources Hroster Hchecked index source Hsource.
  assert (Hinside : index < length raw).
  { pose proof (reified_node_rosters_have_the_original_length _ _ Hroster) as Hlength.
    assert (Hsource_bound : index < length sources).
    { apply (proj1 (nth_error_Some sources index)). intro Hnone.
      assert (Some source = None) as Hbad by (transitivity (nth_error sources index); [symmetry; exact Hsource|exact Hnone]).
      discriminate Hbad. }
    lia. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hinside) as [node Hnode].
  destruct (reified_node_rosters_preserve_each_original_occurrence _ _ _ _ Hroster Hnode) as [actual [Hactual Hreified]].
  assert (Hequal : Some actual = Some source).
  { transitivity (nth_error sources index); [symmetry; exact Hactual|exact Hsource]. }
  injection Hequal as Hequal. subst actual.
  eapply reification_derives_source_admission_from_original_field_observations; [exact Hreified|exact (Hchecked _ _ Hnode)].
Qed.

Theorem reified_target_headers_supply_the_original_typed_reference :
  forall raw sources parent target node declaration expected,
  RosterReification raw sources -> nth_error raw target = Some node -> target < parent ->
  nth_error (Q.context_signature context) (raw_operator node) = Some declaration ->
  Q.signature_operator_id declaration = raw_operator node ->
  G.layout_category (Q.signature_layout declaration) = expected ->
  D.TypedReference context sources parent expected target.
Proof.
  intros raw sources parent target node declaration expected Hroster Hnode Hbefore Hlookup Hid Hcategory.
  destruct (reified_node_rosters_preserve_each_original_occurrence _ _ _ _ Hroster Hnode) as [source [Hsource [other [Hother [Hother_id ->]]]]].
  assert (declaration = other) by congruence. subst other.
  split; [exact Hbefore|]. exists (raw_operator node, C.node (source_header declaration (raw_payload node)) (raw_fields node)), declaration.
  split; [exact Hsource|]. split; [exact Hlookup|]. split; [exact Hid|]. split; [repeat split; reflexivity|exact Hcategory].
Qed.

Theorem original_roster_observations_construct_the_existing_concrete_arena : forall raw sources,
  Q.RowsChecked context -> RosterReification raw sources ->
  (forall index node, nth_error raw index = Some node -> RawNodeConsequences sources index node) ->
  exists emitted roots chunks concrete, A.ArenaMaterialization context sources emitted roots chunks concrete.
Proof.
  intros raw sources Hrows Hroster Hchecked.
  apply D.independent_source_admission_constructs_the_existing_concrete_arena; [exact Hrows|].
  eapply original_roster_observations_supply_the_existing_arena_admission; eauto.
Qed.

End OriginalNodeRoster.

Inductive EntryCall := ImageValidation | TermVerification | ProjectionEntry.

Inductive EntryObserved {Error Result : Type} (image term : unit + Error) (project : Result -> Prop)
    : list EntryCall -> Result + Error -> Prop :=
| image_refused : forall error,
    image = inr error -> EntryObserved image term project [ImageValidation] (inr error)
| term_refused : forall error,
    image = inl tt -> term = inr error ->
    EntryObserved image term project [ImageValidation; TermVerification] (inr error)
| projection_entered : forall result,
    image = inl tt -> term = inl tt -> project result ->
    EntryObserved image term project [ImageValidation; TermVerification; ProjectionEntry] (inl result).

Definition entry_forest {Error Result : Type} (published : Result -> option (list E.NodeObservation * list nat)) (result : Result + Error) :=
  match result with inl projected => published projected | inr _ => None end.

Theorem failed_image_validation_prevents_term_verification_and_projection :
  forall Error Result (image term : unit + Error) (project : Result -> Prop) error calls result,
  image = inr error -> EntryObserved image term project calls result ->
  calls = [ImageValidation] /\ result = inr error.
Proof.
  intros Error Result image term project error calls result Himage Hentry.
  inversion Hentry; subst; try discriminate. split; congruence.
Qed.

Theorem failed_term_verification_prevents_projection_preparation :
  forall Error Result (image term : unit + Error) (project : Result -> Prop) error calls result,
  image = inl tt -> term = inr error -> EntryObserved image term project calls result ->
  calls = [ImageValidation; TermVerification] /\ result = inr error.
Proof.
  intros Error Result image term project error calls result Himage Hterm Hentry.
  inversion Hentry; subst; try discriminate. split; congruence.
Qed.

Theorem projection_entry_retains_the_same_existing_projection_observation :
  forall Error Result (image term : unit + Error) (project : Result -> Prop) calls result,
  EntryObserved image term project calls (inl result) ->
  image = inl tt /\ term = inl tt /\
  calls = [ImageValidation; TermVerification; ProjectionEntry] /\ project result.
Proof. intros Error Result image term project calls result Hentry. inversion Hentry; subst. auto. Qed.

Theorem every_validation_refusal_exposes_no_forest :
  forall Error Result (image term : unit + Error) (project : Result -> Prop) (published : Result -> option (list E.NodeObservation * list nat)) error calls,
  EntryObserved image term project calls (inr error) ->
  @entry_forest Error Result published (inr error) = None.
Proof. intros. reflexivity. Qed.

Theorem image_refusal_requires_no_later_validation_or_projection_success :
  forall Error Result (term : unit + Error) (project : Result -> Prop) error,
  EntryObserved (inr error) term project [ImageValidation] (inr error).
Proof. intros. constructor. reflexivity. Qed.

Theorem term_refusal_requires_no_later_projection_success :
  forall (Error Result : Type) (project : Result -> Prop) (error : Error),
  EntryObserved (inl tt) (inr error) project [ImageValidation; TermVerification] (inr error).
Proof. intros. apply term_refused; reflexivity. Qed.

Theorem passing_validators_preserve_the_actual_projection_result :
  forall (Error Result : Type) (project : Result -> Prop) result,
  project result ->
  EntryObserved (inl tt : unit + Error) (inl tt) project
    [ImageValidation; TermVerification; ProjectionEntry] (inl result).
Proof. intros. apply projection_entered; auto. Qed.

Example runtime_operator_zero_retains_discriminant_thirty_seven :
  SourceReification Q.different_discriminant_context 0 None []
    (0, C.node (C.core_op 0 0 37 None) []) /\
  fst (0, C.node (C.core_op 0 0 37 None) []) <> C.core_discriminant (C.core_op 0 0 37 None).
Proof.
  split.
  - exists Q.different_discriminant_declaration. repeat split; reflexivity.
  - discriminate.
Qed.

Example a_discriminant_is_not_a_replacement_runtime_operator_id :
  forall source, ~ SourceReification Q.different_discriminant_context 37 None [] source.
Proof. intros. apply unknown_runtime_operator_has_no_source_reification. reflexivity. Qed.

End RewriteProjectionSourceEntry.
