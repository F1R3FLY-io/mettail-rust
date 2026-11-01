From Stdlib Require Import List Bool Strings.Ascii NArith PeanoNat Lia.
From IntegratedRewrite Require Import RewriteProjectionBytes RewriteObjectScopeView.
From RuntimeGrammar Require Import GeneratedSemanticAdapter SemanticTransitionKernel.
Import ListNotations.
Module B := RewriteProjectionBytes.RewriteProjectionBytes.
Module O := RewriteObjectScopeView.RewriteObjectScopeView.
Module C := RewriteObjectScopeView.C.
Module P := RewriteObjectScopeView.P.
Module A := GeneratedSemanticAdapter.GeneratedSemanticAdapter.
Module K := SemanticTransitionKernel.SemanticTransitionKernel.
Module R := RewriteProjectionRoots.RewriteProjectionRoots.

Module RewriteProjectionRows.

Definition abstract_template (observation : B.OperatorObservation) :=
  P.machine_op (N.to_nat (fst observation)) (map nat_of_ascii (B.operator_bytes observation)).

Lemma byte_observations_are_injective_as_natural_lists : forall left right,
  map nat_of_ascii left = map nat_of_ascii right -> left = right.
Proof.
  induction left as [|first rest IH]; intros [|other later] Hequal; try discriminate; [reflexivity|].
  injection Hequal as Hfirst Hrest. f_equal.
  - apply (f_equal ascii_of_nat) in Hfirst. now repeat rewrite ascii_nat_embedding in Hfirst.
  - now apply IH.
Qed.

Theorem exact_template_abstraction_is_injective : forall left right,
  B.OperatorFits left -> B.OperatorFits right -> abstract_template left = abstract_template right -> left = right.
Proof.
  intros left right Hleft Hright Hequal.
  apply (f_equal P.machine_payload) in Hequal.
  apply byte_observations_are_injective_as_natural_lists in Hequal.
  eapply B.complete_framed_operator_observation_is_injective; eauto.
Qed.

Lemma existing_natural_list_equality_test_is_exact : forall left right,
  P.nat_list_eqb left right = true <-> left = right.
Proof.
  induction left as [|first rest IH]; intros [|other later]; cbn; try (split; congruence).
  rewrite andb_true_iff, Nat.eqb_eq, IH. split; [intros [-> ->]; reflexivity|intros H; inversion H; auto].
Qed.

Lemma existing_machine_operator_equality_test_is_exact : forall left right,
  P.machine_op_eqb left right = true <-> left = right.
Proof.
  intros [left_discriminant left_payload] [right_discriminant right_payload].
  unfold P.machine_op_eqb. cbn. rewrite andb_true_iff, Nat.eqb_eq, existing_natural_list_equality_test_is_exact.
  split; [intros [-> ->]; reflexivity|intros H; inversion H; auto].
Qed.

Theorem abstract_template_equality_test_reflects_full_segment_identity : forall left right,
  B.OperatorFits left -> B.OperatorFits right ->
  (P.machine_op_eqb (abstract_template left) (abstract_template right) = true <-> left = right).
Proof.
  intros left right Hleft Hright. rewrite existing_machine_operator_equality_test_is_exact.
  split; [eapply exact_template_abstraction_is_injective; eauto|intros ->; reflexivity].
Qed.

Theorem exact_template_distinction_implies_existing_model_distinction : forall left right,
  B.OperatorFits left -> B.OperatorFits right -> left <> right ->
  P.templates_distinct (abstract_template left) (abstract_template right).
Proof.
  intros left right Hleft Hright Hdistinct. unfold P.templates_distinct.
  destruct (P.machine_op_eqb (abstract_template left) (abstract_template right)) eqn:Hequal; [|reflexivity].
  apply abstract_template_equality_test_reflects_full_segment_identity in Hequal; auto. contradiction.
Qed.

Theorem different_discriminants_retain_the_stronger_optional_separation : forall left right,
  fst left <> fst right -> P.templates_disjoint (abstract_template left) (abstract_template right).
Proof.
  intros left right Hdifferent. unfold P.templates_disjoint, abstract_template. cbn.
  apply Nat.eqb_neq. intros Hequal. apply Hdifferent. apply N2Nat.inj. exact Hequal.
Qed.

Definition collection_code (kind : K.RuntimeCollectionKind) :=
  match kind with
  | K.AdmissionBag => 0
  | K.AdmissionSet => 1
  | K.AdmissionList => 2
  | K.AdmissionMap => 3
  | K.AdmissionPathMap => 4
  end.

Definition collection_canonicalize (kind : K.RuntimeCollectionKind) :=
  match kind with K.AdmissionBag | K.AdmissionSet => true | _ => false end.

Definition pair_collection_kind kind := kind = K.AdmissionMap \/ kind = K.AdmissionPathMap.

Inductive SchemaView :=
| SchemaChild (category : nat)
| SchemaSequence (element : nat)
| SchemaCollection (kind : K.RuntimeCollectionKind) (key : option nat) (value : nat)
| SchemaOptional (category : nat)
| SchemaOptionalSequence (element : nat)
| SchemaOptionalToken
| SchemaScope (schema : O.ScopeSchema)
| SchemaVariable (category : nat)
| SchemaAtom (schema : nat)
| SchemaToken
| SchemaOpaque (schema : nat)
| SchemaUnit
| SchemaPathMap (key value : nat)
| SchemaBytes.

Definition erase_schema (schema : SchemaView) : A.FieldLayout :=
  match schema with
  | SchemaChild _ => A.LayoutChild
  | SchemaSequence _ => A.LayoutSequence
  | SchemaCollection kind _ _ => A.LayoutCollection (collection_code kind)
  | SchemaOptional _ => A.LayoutOptional
  | SchemaOptionalSequence _ => A.LayoutOptionalSequence
  | SchemaOptionalToken => A.LayoutOptionalToken
  | SchemaScope scope => A.LayoutScope (O.scope_domain scope)
  | SchemaVariable _ => A.LayoutVariable
  | SchemaAtom _ => A.LayoutScalar
  | SchemaToken => A.LayoutToken
  | SchemaOpaque schema => A.LayoutOpaque schema
  | SchemaUnit => A.LayoutUnit
  | SchemaPathMap _ _ => A.LayoutPathMap
  | SchemaBytes => A.LayoutBytes
  end.

Record SignatureRow := signature_row {
  signature_operator_id : nat;
  signature_layout : A.OperatorLayout;
  signature_label : B.Bytes;
  signature_origin : (nat + B.Bytes * nat)%type;
  signature_payload_schema : option nat;
  signature_fields : list SchemaView
}.

Definition operator_pair row :=
  (A.layout_category (signature_layout row), A.layout_constructor (signature_layout row)).

Definition HeaderMatches row (operator : C.CoreOp) :=
  A.layout_category (signature_layout row) = C.core_category operator /\
  A.layout_constructor (signature_layout row) = C.core_constructor operator /\
  A.layout_discriminant (signature_layout row) = C.core_discriminant operator.

Definition header_matchesb row (operator : C.CoreOp) :=
  Nat.eqb (A.layout_category (signature_layout row)) (C.core_category operator) &&
  (Nat.eqb (A.layout_constructor (signature_layout row)) (C.core_constructor operator) &&
   Nat.eqb (A.layout_discriminant (signature_layout row)) (C.core_discriminant operator)).

Definition signature_row_for_header rows operator := find (fun row => header_matchesb row operator) rows.
Definition UniqueOperatorPairs rows := NoDup (map operator_pair rows).

Theorem source_header_test_preserves_category_constructor_and_discriminant : forall row operator,
  header_matchesb row operator = true <-> HeaderMatches row operator.
Proof.
  intros. unfold header_matchesb, HeaderMatches. repeat rewrite andb_true_iff. repeat rewrite Nat.eqb_eq. reflexivity.
Qed.

Lemma a_unique_key_identifies_its_list_member : forall (X Y : Type) (key : X -> Y) rows,
  NoDup (map key rows) -> forall left right,
  In left rows -> In right rows -> key left = key right -> left = right.
Proof.
  intros X Y key rows Hunique. induction rows as [|first rest IH]; intros left right Hleft Hright Hequal; [contradiction|].
  inversion Hunique as [|first_key rest_keys Hfresh Hrest]; subst.
  destruct Hleft as [Hleft|Hleft]; destruct Hright as [Hright|Hright].
  - congruence.
  - subst left. exfalso. apply Hfresh. rewrite Hequal. now apply in_map.
  - subst right. exfalso. apply Hfresh. rewrite <- Hequal. now apply in_map.
  - eapply IH; eauto.
Qed.

Theorem checked_unique_headers_recover_the_exact_indexed_signature_row : forall rows index row operator,
  UniqueOperatorPairs rows -> nth_error rows index = Some row -> HeaderMatches row operator ->
  signature_row_for_header rows operator = Some row.
Proof.
  intros rows index row operator Hunique Hindex Hheader.
  pose proof (nth_error_In rows index Hindex) as Hmember.
  unfold signature_row_for_header.
  destruct (find (fun candidate => header_matchesb candidate operator) rows) as [found|] eqn:Hfind.
  - apply find_some in Hfind. destruct Hfind as [Hfound Hmatch].
    apply source_header_test_preserves_category_constructor_and_discriminant in Hmatch.
    assert (found = row).
    { eapply a_unique_key_identifies_its_list_member; [exact Hunique|exact Hfound|exact Hmember|].
      unfold operator_pair. unfold HeaderMatches in *. destruct Hmatch as [Hc [Hk Hd]]. destruct Hheader as [Hc' [Hk' Hd']].
      now rewrite Hc, Hc', Hk, Hk'. }
    now subst.
  - apply find_none with (x := row) in Hfind; [|exact Hmember].
    apply source_header_test_preserves_category_constructor_and_discriminant in Hheader. congruence.
Qed.

Definition scope_schema_lookup rows operator position :=
  match signature_row_for_header rows operator with
  | Some row =>
      match nth_error (signature_fields row) position with
      | Some (SchemaScope schema) => Some schema
      | _ => None
      end
  | None => None
  end.

Definition reference_schema_lookup rows operator position :=
  match signature_row_for_header rows operator with
  | Some row =>
      match nth_error (signature_fields row) position with
      | Some (SchemaVariable category) => Some category
      | _ => None
      end
  | None => None
  end.

Theorem scope_lookup_retains_all_metadata_of_the_exact_source_row : forall rows index row operator position schema,
  UniqueOperatorPairs rows -> nth_error rows index = Some row -> HeaderMatches row operator ->
  nth_error (signature_fields row) position = Some (SchemaScope schema) ->
  scope_schema_lookup rows operator position = Some schema.
Proof.
  intros rows index row operator position schema Hunique Hrow Hheader Hschema.
  unfold scope_schema_lookup.
  rewrite (checked_unique_headers_recover_the_exact_indexed_signature_row _ _ _ _ Hunique Hrow Hheader).
  now rewrite Hschema.
Qed.

Theorem reference_lookup_retains_the_exact_declared_category : forall rows index row operator position category,
  UniqueOperatorPairs rows -> nth_error rows index = Some row -> HeaderMatches row operator ->
  nth_error (signature_fields row) position = Some (SchemaVariable category) ->
  reference_schema_lookup rows operator position = Some category.
Proof.
  intros rows index row operator position category Hunique Hrow Hheader Hschema.
  unfold reference_schema_lookup.
  rewrite (checked_unique_headers_recover_the_exact_indexed_signature_row _ _ _ _ Hunique Hrow Hheader).
  now rewrite Hschema.
Qed.

Definition projection_templates projection :=
  match projection with
  | P.ProjectChild | P.ProjectInlineValueCollection _ => []
  | P.ProjectSequence spine | P.ProjectValueCollection _ spine _ => [spine]
  | P.ProjectPairCollection _ spine pair_template _ => [spine; pair_template]
  | P.ProjectInlinePairCollection _ pair_template => [pair_template]
  | P.ProjectInlinePathMap empty set map pair_template => [empty; set; map; pair_template]
  | P.ProjectOptional none => [none]
  | P.ProjectOptionalSequence none spine | P.ProjectOptionalToken none spine => [none; spine]
  | P.ProjectScope _ leaf | P.ProjectVariable leaf | P.ProjectScalar leaf
  | P.ProjectToken leaf | P.ProjectOpaque _ leaf | P.ProjectUnit leaf | P.ProjectBytes leaf => [leaf]
  end.

Record FieldObservation := field_observation {
  observed_projection : P.FieldProjection;
  observed_templates : list B.OperatorObservation;
  observed_canonicalize : bool
}.

Definition SchemaCompatible position width schema projection canonicalize : Prop :=
  match schema, projection with
  | SchemaChild _, P.ProjectChild
  | SchemaSequence _, P.ProjectSequence _
  | SchemaOptional _, P.ProjectOptional _
  | SchemaOptionalSequence _, P.ProjectOptionalSequence _ _
  | SchemaOptionalToken, P.ProjectOptionalToken _ _
  | SchemaVariable _, P.ProjectVariable _
  | SchemaAtom _, P.ProjectScalar _
  | SchemaToken, P.ProjectToken _
  | SchemaUnit, P.ProjectUnit _
  | SchemaBytes, P.ProjectBytes _ => canonicalize = false
  | SchemaCollection kind None _, P.ProjectValueCollection actual _ order =>
      actual = collection_code kind /\ order = collection_canonicalize kind /\ canonicalize = order
  | SchemaCollection kind (Some _) _, P.ProjectPairCollection actual _ _ order =>
      actual = collection_code kind /\ pair_collection_kind kind /\ order = false /\ canonicalize = false
  | SchemaCollection kind None _, P.ProjectInlineValueCollection actual =>
      actual = collection_code kind /\ position = 0 /\ width = 1 /\ canonicalize = collection_canonicalize kind
  | SchemaCollection kind (Some _) _, P.ProjectInlinePairCollection actual _ =>
      actual = collection_code kind /\ pair_collection_kind kind /\ position = 0 /\ width = 1 /\ canonicalize = false
  | SchemaPathMap _ _, P.ProjectInlinePathMap _ _ _ _ =>
      position = 0 /\ width = 1 /\ canonicalize = false
  | SchemaScope scope, P.ProjectScope domain _ =>
      domain = O.scope_domain scope /\ canonicalize = false
  | SchemaOpaque schema, P.ProjectOpaque actual _ => actual = schema /\ canonicalize = false
  | _, _ => False
  end.

Definition RuntimeTemplateSeparation projection (observations : list B.OperatorObservation) : Prop :=
  match projection with
  | P.ProjectOptionalSequence _ _ | P.ProjectOptionalToken _ _ =>
      match observations with [first_template; second_template] => fst first_template <> fst second_template | _ => False end
  | P.ProjectInlinePathMap _ _ _ _ =>
      match observations with [empty; set; map; pair_template] => NoDup [empty; set; map; pair_template] | _ => False end
  | _ => True
  end.

Definition FieldCompatible position width schema observation :=
  Forall B.OperatorFits (observed_templates observation) /\
  projection_templates (observed_projection observation) = map abstract_template (observed_templates observation) /\
  SchemaCompatible position width schema (observed_projection observation) (observed_canonicalize observation) /\
  RuntimeTemplateSeparation (observed_projection observation) (observed_templates observation).

Lemma two_element_rosters_retain_each_element : forall (X : Type) (a b x y : X),
  [a; b] = [x; y] -> a = x /\ b = y.
Proof. intros X a b x y H. injection H as Ha Hb. auto. Qed.

Lemma four_element_rosters_retain_each_element : forall (X : Type) (a b c d w x y z : X),
  [a; b; c; d] = [w; x; y; z] -> a = w /\ b = x /\ c = y /\ d = z.
Proof. intros X a b c d w x y z H. injection H as Ha Hb Hc Hd. auto. Qed.

Lemma a_four_element_unique_roster_has_all_pairwise_distinctions : forall (X : Type) (a b c d : X),
  NoDup [a; b; c; d] -> a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d.
Proof.
  intros X a b c d H. inversion H as [|a' later Ha Hlater]; subst.
  inversion Hlater as [|b' later' Hb Hlater']; subst.
  inversion Hlater' as [|c' later'' Hc Hlater'']; subst.
  cbn in Ha, Hb, Hc. intuition congruence.
Qed.

Theorem actual_pathmap_template_distinction_derives_existing_projection_validity : forall empty set map pair,
  Forall B.OperatorFits [empty; set; map; pair] -> NoDup [empty; set; map; pair] ->
  P.projection_valid (P.ProjectInlinePathMap
    (abstract_template empty) (abstract_template set) (abstract_template map) (abstract_template pair)).
Proof.
  intros empty set map pair Hfits Hunique.
  inversion Hfits as [|a rest He Hrest]; subst.
  inversion Hrest as [|b rest' Hs Hrest']; subst.
  inversion Hrest' as [|c rest'' Hm Hrest'']; subst.
  inversion Hrest'' as [|d rest''' Hp Hrest''']; subst.
  apply a_four_element_unique_roster_has_all_pairwise_distinctions in Hunique.
  destruct Hunique as [Hes [Hem [Hep [Hsm [Hsp Hmp]]]]].
  cbn [P.projection_valid]. unfold P.four_templates_pairwise_distinct.
  repeat split; apply exact_template_distinction_implies_existing_model_distinction; assumption.
Qed.

Theorem actual_field_checks_derive_the_existing_decoder_validity : forall position width schema observation,
  FieldCompatible position width schema observation -> P.projection_valid (observed_projection observation).
Proof.
  intros position width schema [projection observations order] [Hfits [Htemplates [Hschema Hseparation]]].
  cbn [observed_projection observed_templates observed_canonicalize] in *.
  destruct projection; cbn [P.projection_valid]; try exact I.
  - cbn [RuntimeTemplateSeparation] in Hseparation.
    destruct observations as [|empty [|set [|map [|pair [|extra rest]]]]]; try contradiction.
    cbn [projection_templates List.map] in Htemplates.
    apply four_element_rosters_retain_each_element in Htemplates.
    destruct Htemplates as [-> [-> [-> ->]]].
    exact (actual_pathmap_template_distinction_derives_existing_projection_validity _ _ _ _ Hfits Hseparation).
  - cbn [RuntimeTemplateSeparation] in Hseparation.
    destruct observations as [|none [|spine [|extra rest]]]; try contradiction.
    cbn [projection_templates List.map] in Htemplates.
    apply two_element_rosters_retain_each_element in Htemplates.
    destruct Htemplates as [-> ->]. now apply different_discriminants_retain_the_stronger_optional_separation.
  - cbn [RuntimeTemplateSeparation] in Hseparation.
    destruct observations as [|none [|leaf [|extra rest]]]; try contradiction.
    cbn [projection_templates List.map] in Htemplates.
    apply two_element_rosters_retain_each_element in Htemplates.
    destruct Htemplates as [-> ->]. now apply different_discriminants_retain_the_stronger_optional_separation.
Qed.

Fixpoint FieldsCompatible position width schemas observations : Prop :=
  match schemas, observations with
  | [], [] => True
  | schema :: later_schemas, observation :: later_observations =>
      FieldCompatible position width schema observation /\
      FieldsCompatible (S position) width later_schemas later_observations
  | _, _ => False
  end.

Theorem checked_field_rosters_have_equal_lengths : forall schemas observations position width,
  FieldsCompatible position width schemas observations -> length schemas = length observations.
Proof.
  induction schemas as [|schema schemas IH]; intros [|observation observations] position width H; cbn in *; try contradiction; [reflexivity|].
  destruct H. f_equal. eauto.
Qed.

Theorem every_checked_field_position_retains_its_exact_schema : forall schemas observations position width offset schema,
  FieldsCompatible position width schemas observations -> nth_error schemas offset = Some schema ->
  exists observation, nth_error observations offset = Some observation /\ FieldCompatible (position + offset) width schema observation.
Proof.
  induction schemas as [|first later IH]; intros [|observation observations] position width [|offset] schema Hfields Hschema;
    cbn in Hfields, Hschema; try contradiction; try discriminate.
  - injection Hschema as <-. exists observation. split; [reflexivity|]. now rewrite Nat.add_0_r.
  - destruct Hfields as [Hfirst Hlater]. destruct (IH observations (S position) width offset schema Hlater Hschema) as [found [Hfound Hchecked]].
    exists found. split; [exact Hfound|]. replace (position + S offset) with (S position + offset) by lia. exact Hchecked.
Qed.

Theorem checked_field_rosters_supply_every_existing_projection_validity : forall schemas observations position width,
  FieldsCompatible position width schemas observations ->
  Forall P.projection_valid (map observed_projection observations).
Proof.
  induction schemas as [|schema schemas IH]; intros [|observation observations] position width H; cbn in *; try contradiction; [constructor|].
  destruct H as [Hfirst Hlater]. constructor.
  - eapply actual_field_checks_derive_the_existing_decoder_validity; eauto.
  - eapply IH; eauto.
Qed.

Definition main_canonicalize observations :=
  match observations with
  | [observation] =>
      match observed_projection observation with
      | P.ProjectInlineValueCollection _ | P.ProjectInlinePairCollection _ _ => observed_canonicalize observation
      | _ => false
      end
  | _ => false
  end.

Record MachineRow := machine_row {
  machine_operator_id : nat;
  machine_main : B.OperatorObservation;
  machine_label : B.Bytes;
  machine_fields : list FieldObservation
}.

Definition abstract_row row :=
  P.projection_table (abstract_template (machine_main row))
    (map observed_projection (machine_fields row)) (main_canonicalize (machine_fields row)).

Definition RowCompatible declaration projection :=
  signature_operator_id declaration = machine_operator_id projection /\
  A.layout_discriminant (signature_layout declaration) = N.to_nat (fst (machine_main projection)) /\
  signature_label declaration = machine_label projection /\
  B.OperatorFits (machine_main projection) /\
  FieldsCompatible 0 (length (signature_fields declaration)) (signature_fields declaration) (machine_fields projection).

Record ProjectionContext (Grammar Bindings : Type) := projection_context {
  context_grammar : Grammar;
  context_bindings : Bindings;
  context_signature : list SignatureRow;
  context_image : list MachineRow
}.

Arguments context_grammar {Grammar Bindings} _.
Arguments context_bindings {Grammar Bindings} _.
Arguments context_signature {Grammar Bindings} _.
Arguments context_image {Grammar Bindings} _.

Fixpoint RowsCheckedFrom index declarations projections : Prop :=
  match declarations, projections with
  | [], [] => True
  | declaration :: later_declarations, projection :: later_projections =>
      signature_operator_id declaration = index /\ machine_operator_id projection = index /\
      RowCompatible declaration projection /\ RowsCheckedFrom (S index) later_declarations later_projections
  | _, _ => False
  end.

Definition RowsChecked {Grammar Bindings} (context : ProjectionContext Grammar Bindings) :=
  RowsCheckedFrom 0 (context_signature context) (context_image context).

Definition SelectedProjectionRow {Grammar Bindings} (context : ProjectionContext Grammar Bindings) index declaration projection :=
  nth_error (context_signature context) index = Some declaration /\
  nth_error (context_image context) index = Some projection /\
  signature_operator_id declaration = index /\ machine_operator_id projection = index /\
  RowCompatible declaration projection.

Definition select_rows {Grammar Bindings} (context : ProjectionContext Grammar Bindings) index :=
  match nth_error (context_image context) index, nth_error (context_signature context) index with
  | Some projection, Some declaration =>
      if Nat.eqb (machine_operator_id projection) index && Nat.eqb (signature_operator_id declaration) index
      then Some (declaration, projection) else None
  | _, _ => None
  end.

Theorem checked_rows_have_equal_counts : forall declarations projections index,
  RowsCheckedFrom index declarations projections -> length declarations = length projections.
Proof.
  induction declarations as [|declaration declarations IH]; intros [|projection projections] index H;
    cbn in *; try contradiction; [reflexivity|].
  destruct H as [_ [_ [_ Hlater]]]. f_equal. eauto.
Qed.

Theorem checked_rosters_supply_the_exact_row_at_each_position : forall declarations projections start offset declaration,
  RowsCheckedFrom start declarations projections -> nth_error declarations offset = Some declaration ->
  exists projection, nth_error projections offset = Some projection /\
    signature_operator_id declaration = start + offset /\
    machine_operator_id projection = start + offset /\ RowCompatible declaration projection.
Proof.
  induction declarations as [|first later IH]; intros [|projection projections] start [|offset] declaration Hrows Hdeclaration;
    cbn in Hrows, Hdeclaration; try contradiction; try discriminate.
  - injection Hdeclaration as <-. destruct Hrows as [Hsource [Hmachine [Hcompatible Hlater]]].
    exists projection. rewrite Nat.add_0_r. auto.
  - destruct Hrows as [_ [_ [_ Hlater]]].
    destruct (IH projections (S start) offset declaration Hlater Hdeclaration) as [found [Hfound [Hsource [Hmachine Hcompatible]]]].
    exists found. replace (start + S offset) with (S start + offset) by lia. auto.
Qed.

Theorem indexed_selection_observes_both_rows_and_their_actual_ids : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection,
  select_rows context index = Some (declaration, projection) <->
    nth_error (context_signature context) index = Some declaration /\
    nth_error (context_image context) index = Some projection /\
    signature_operator_id declaration = index /\ machine_operator_id projection = index.
Proof.
  intros Grammar Bindings context index declaration projection. unfold select_rows.
  destruct (nth_error (context_image context) index) as [machine|] eqn:Hmachine;
    destruct (nth_error (context_signature context) index) as [source|] eqn:Hsource;
    try (split; [discriminate|intros H; destruct H as [Hfirst [Hsecond Hrest]]; discriminate]).
  destruct (Nat.eqb (machine_operator_id machine) index && Nat.eqb (signature_operator_id source) index) eqn:Hids.
  - apply andb_true_iff in Hids. destruct Hids as [Hm Hs]. apply Nat.eqb_eq in Hm, Hs.
    split; intros H.
    + inversion H; subst. auto.
    + destruct H as [Hs' [Hm' Hrest]]. inversion Hs'; inversion Hm'; subst. reflexivity.
  - split; [discriminate|]. intros [Hs [Hm [Hsi Hmi]]].
    assert (source = declaration) by congruence. assert (machine = projection) by congruence.
    subst source machine.
    rewrite Hsi, Hmi, !Nat.eqb_refl in Hids. discriminate.
Qed.

Theorem existing_indexed_selector_matches_checked_row_selection : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection,
  RowsChecked context ->
  (select_rows context index = Some (declaration, projection) <-> SelectedProjectionRow context index declaration projection).
Proof.
  intros Grammar Bindings context index declaration projection Hchecked.
  rewrite indexed_selection_observes_both_rows_and_their_actual_ids.
  split.
  - intros [Hdeclaration [Hprojection [Hd Hp]]]. unfold SelectedProjectionRow.
    split; [exact Hdeclaration|]. split; [exact Hprojection|]. split; [exact Hd|]. split; [exact Hp|].
    unfold RowsChecked in Hchecked.
    destruct (checked_rosters_supply_the_exact_row_at_each_position _ _ _ _ _ Hchecked Hdeclaration)
      as [found [Hfound [_ [_ Hcompatible]]]].
    assert (found = projection) by congruence. now subst.
  - intros [Hdeclaration [Hprojection [Hd [Hp Hcompatible]]]]. auto.
Qed.

Theorem selected_rows_are_determined_by_their_context_and_index : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection other_declaration other_projection,
  SelectedProjectionRow context index declaration projection ->
  SelectedProjectionRow context index other_declaration other_projection ->
  declaration = other_declaration /\ projection = other_projection.
Proof.
  intros Grammar Bindings context index declaration projection other_declaration other_projection
    [Hd [Hp Hrest]] [Hd' [Hp' Hrest']]. split; congruence.
Qed.

Theorem missing_signature_or_machine_rows_cannot_select : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index,
  nth_error (context_signature context) index = None \/ nth_error (context_image context) index = None ->
  select_rows context index = None.
Proof.
  intros Grammar Bindings context index [Hmissing|Hmissing]; unfold select_rows; rewrite Hmissing;
    destruct (nth_error (context_image context) index); reflexivity.
Qed.

Theorem a_changed_source_row_id_cannot_select : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration,
  nth_error (context_signature context) index = Some declaration -> signature_operator_id declaration <> index ->
  select_rows context index = None.
Proof.
  intros Grammar Bindings context index declaration Hrow Hwrong. unfold select_rows. rewrite Hrow.
  destruct (nth_error (context_image context) index); [|reflexivity].
  apply Nat.eqb_neq in Hwrong. rewrite Hwrong, andb_false_r. reflexivity.
Qed.

Theorem a_changed_machine_row_id_cannot_select : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index projection,
  nth_error (context_image context) index = Some projection -> machine_operator_id projection <> index ->
  select_rows context index = None.
Proof.
  intros Grammar Bindings context index projection Hrow Hwrong. unfold select_rows. rewrite Hrow.
  destruct (nth_error (context_signature context) index); [|reflexivity].
  apply Nat.eqb_neq in Hwrong. now rewrite Hwrong.
Qed.

Theorem selected_rows_retain_main_identity_and_field_positions : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection,
  SelectedProjectionRow context index declaration projection ->
  P.machine_discriminant (P.projection_main_template (abstract_row projection)) =
    A.layout_discriminant (signature_layout declaration) /\
  signature_label declaration = machine_label projection /\
  length (signature_fields declaration) = length (P.projection_fields (abstract_row projection)) /\
  Forall P.projection_valid (P.projection_fields (abstract_row projection)).
Proof.
  intros Grammar Bindings context index declaration projection [_ [_ [_ [_ [_ [Hd [Hl [Hfits Hfields]]]]]]]].
  cbn [abstract_row P.projection_main_template P.machine_discriminant abstract_template P.projection_fields].
  split; [symmetry; exact Hd|]. split; [exact Hl|]. split.
  - rewrite length_map. eapply checked_field_rosters_have_equal_lengths; eauto.
  - eapply checked_field_rosters_supply_every_existing_projection_validity; eauto.
Qed.

Theorem selected_field_positions_retain_full_source_metadata : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection position schema,
  SelectedProjectionRow context index declaration projection ->
  nth_error (signature_fields declaration) position = Some schema ->
  exists observation,
    nth_error (machine_fields projection) position = Some observation /\
    FieldCompatible position (length (signature_fields declaration)) schema observation /\
    nth_error (P.projection_fields (abstract_row projection)) position = Some (observed_projection observation) /\
    nth_error (map erase_schema (signature_fields declaration)) position = Some (erase_schema schema).
Proof.
  intros Grammar Bindings context index declaration projection position schema [_ [_ [_ [_ [_ [_ [_ [_ Hfields]]]]]]]] Hschema.
  destruct (every_checked_field_position_retains_its_exact_schema _ _ _ _ _ _ Hfields Hschema)
    as [observation [Hposition Hcompatible]].
  exists observation. split; [exact Hposition|]. split; [exact Hcompatible|]. split.
  - unfold abstract_row. cbn [P.projection_fields]. rewrite nth_error_map, Hposition. reflexivity.
  - rewrite nth_error_map, Hschema. reflexivity.
Qed.

Theorem incompatible_fields_cannot_belong_to_a_selected_row : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection position schema observation,
  nth_error (signature_fields declaration) position = Some schema ->
  nth_error (machine_fields projection) position = Some observation ->
  ~ FieldCompatible position (length (signature_fields declaration)) schema observation ->
  ~ SelectedProjectionRow context index declaration projection.
Proof.
  intros Grammar Bindings context index declaration projection position schema observation Hschema Hposition Hbad Hselected.
  destruct (selected_field_positions_retain_full_source_metadata _ _ _ _ _ _ _ _ Hselected Hschema)
    as [found [Hfound [Hcompatible Hrest]]].
  assert (found = observation) by congruence. subst. contradiction.
Qed.

Theorem selected_scope_schema_supplies_the_existing_scope_relation : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection
    category_sorts sorts arena limits frames ambient roster parent position node field schema body extended,
  SelectedProjectionRow context index declaration projection ->
  UniqueOperatorPairs (context_signature context) -> HeaderMatches declaration (C.node_op node) ->
  C.well_formed_arena arena -> nth_error arena parent = Some node ->
  nth_error (C.node_fields node) position = Some field ->
  nth_error (signature_fields declaration) position = Some (SchemaScope schema) ->
  O.ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended ->
  O.ScopeAt category_sorts sorts arena (scope_schema_lookup (context_signature context))
    limits frames ambient roster parent position body extended.
Proof.
  intros Grammar Bindings context index declaration projection category_sorts sorts arena limits frames ambient roster
    parent position node field schema body extended [Hrow Hrest] Hunique Hheader Harena Hnode Hfield Hschema Hview.
  split; [exact Harena|]. exists node, schema, field. repeat split; try assumption.
  eapply scope_lookup_retains_all_metadata_of_the_exact_source_row; eauto.
Qed.

Theorem selected_variable_schema_supplies_the_existing_reference_relation : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) index declaration projection
    category_sorts sorts maximum_depth frames ambient ambient_lookup arena parent position node category variable reference,
  SelectedProjectionRow context index declaration projection ->
  UniqueOperatorPairs (context_signature context) -> HeaderMatches declaration (C.node_op node) ->
  C.well_formed_arena arena -> nth_error arena parent = Some node ->
  nth_error (C.node_fields node) position = Some (C.VariableField variable) ->
  nth_error (signature_fields declaration) position = Some (SchemaVariable category) ->
  O.CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference ->
  O.ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup arena
    (reference_schema_lookup (context_signature context)) parent position reference.
Proof.
  intros Grammar Bindings context index declaration projection category_sorts sorts maximum_depth frames ambient ambient_lookup
    arena parent position node category variable reference [Hrow Hrest] Hunique Hheader Harena Hnode Hfield Hschema Hview.
  split; [exact Harena|]. exists node, category, variable. split; [exact Hnode|]. split; [exact Hfield|].
  split; [|exact Hview]. eapply reference_lookup_retains_the_exact_declared_category; eauto.
Qed.

Theorem checked_main_order_is_exact : forall schemas observations,
  FieldsCompatible 0 (length schemas) schemas observations ->
  main_canonicalize observations =
    match schemas, observations with
    | [SchemaCollection kind None _], [observation] =>
        match observed_projection observation with
        | P.ProjectInlineValueCollection _ => collection_canonicalize kind
        | _ => false
        end
    | _, _ => false
    end.
Proof.
  intros schemas [|[projection templates order] [|next rest]] Hfields;
    [destruct schemas; cbn in Hfields; [reflexivity|contradiction]| |destruct schemas as [|schema [|schema' schemas]]; try reflexivity; destruct schema; try reflexivity; destruct key; reflexivity].
  destruct schemas as [|schema [|extra rest]]; cbn [FieldsCompatible] in Hfields; try contradiction.
  - destruct Hfields as [[Hfits [Htemplates [Hschema Hseparation]]] Hlater].
    cbn [main_canonicalize observed_projection observed_canonicalize observed_templates] in *.
    destruct projection; try reflexivity;
      destruct schema as [category|element|kind key value|category|element| |scope|category|atom| |opaque| |key_category value_category|];
      cbn [SchemaCompatible] in Hschema; try contradiction; try reflexivity;
      destruct key; cbn [SchemaCompatible] in Hschema; try contradiction; intuition congruence.
  - destruct Hfields as [_ Hlater]. contradiction.
Qed.

Definition SourceNode := (nat * C.Node C.CoreOp)%type.

Definition SelectedSource {Grammar Bindings} (context : ProjectionContext Grammar Bindings)
    (source : SourceNode) (projected : P.ProjectionTable * C.Node C.CoreOp) :=
  exists declaration projection,
    SelectedProjectionRow context (fst source) declaration projection /\
    HeaderMatches declaration (C.node_op (snd source)) /\
    projected = (abstract_row projection, snd source).

Definition SelectedProjectionPrefix {Grammar Bindings} (context : ProjectionContext Grammar Bindings)
    sources emitted roots :=
  exists projected,
    Forall2 (SelectedSource context) sources projected /\ R.ProjectionPrefix projected emitted roots.

Theorem selected_prefix_retains_one_root_per_actual_source_node : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) sources emitted roots,
  SelectedProjectionPrefix context sources emitted roots -> length roots = length sources.
Proof.
  intros Grammar Bindings context sources emitted roots [projected [Hselected Hprefix]].
  rewrite (R.projection_prefix_has_one_root_per_source_node _ _ _ Hprefix).
  clear Hprefix. induction Hselected; cbn; congruence.
Qed.

Theorem selected_prefix_preserves_all_existing_backward_reference_laws : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) sources emitted roots position node,
  SelectedProjectionPrefix context sources emitted roots -> nth_error emitted position = Some node ->
  Forall (fun child => child < position) (P.machine_node_children node).
Proof.
  intros Grammar Bindings context sources emitted roots position node [projected [Hselected Hprefix]] Hnode.
  eapply R.every_emitted_child_precedes_its_consuming_machine_node; eauto.
Qed.

Lemma selected_source_rosters_retain_each_runtime_operator_id : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) sources projected,
  Forall2 (SelectedSource context) sources projected -> forall position source,
  nth_error sources position = Some source ->
  exists declaration projection,
    SelectedProjectionRow context (fst source) declaration projection /\
    HeaderMatches declaration (C.node_op (snd source)) /\
    nth_error projected position = Some (abstract_row projection, snd source).
Proof.
  intros Grammar Bindings context sources projected Hselected.
  induction Hselected; intros position source Hsource; destruct position; cbn in Hsource; try discriminate.
  - injection Hsource as <-. destruct H as [declaration [projection [Hrow [Hheader ->]]]].
    exists declaration, projection. auto.
  - eapply IHHselected; eauto.
Qed.

Theorem selected_prefix_keeps_the_exact_row_context_for_every_source : forall Grammar Bindings
    (context : ProjectionContext Grammar Bindings) sources emitted roots position source,
  SelectedProjectionPrefix context sources emitted roots -> nth_error sources position = Some source ->
  exists projected declaration projection,
    R.ProjectionPrefix projected emitted roots /\
    SelectedProjectionRow context (fst source) declaration projection /\
    HeaderMatches declaration (C.node_op (snd source)) /\
    nth_error projected position = Some (abstract_row projection, snd source).
Proof.
  intros Grammar Bindings context sources emitted roots position source [projected [Hselected Hprefix]] Hsource.
  destruct (selected_source_rosters_retain_each_runtime_operator_id _ _ _ _ _ Hselected _ _ Hsource)
    as [declaration [projection [Hrow [Hheader Hposition]]]].
  exists projected, declaration, projection. auto.
Qed.

Definition example_variable_template : B.OperatorObservation := (100%N, [[]]).
Definition example_scope_template : B.OperatorObservation := (101%N, [[ascii_of_nat 255]]).
Definition example_variable_declaration := signature_row 0 (A.operator_layout 0 0 0 None)
  [ascii_of_nat 86] (inl 0) None [SchemaVariable 0].
Definition example_scope_declaration := signature_row 1 (A.operator_layout 1 1 1 None)
  [ascii_of_nat 83] (inl 1) None [SchemaScope (O.scope_schema 0 0 0 None)].
Definition example_variable_projection := machine_row 0 (0%N, []) [ascii_of_nat 86]
  [field_observation (P.ProjectVariable (abstract_template example_variable_template)) [example_variable_template] false].
Definition example_scope_projection := machine_row 1 (1%N, [[]]) [ascii_of_nat 83]
  [field_observation (P.ProjectScope 0 (abstract_template example_scope_template)) [example_scope_template] false].
Definition example_context : ProjectionContext unit unit :=
  projection_context unit unit tt tt [example_variable_declaration; example_scope_declaration]
    [example_variable_projection; example_scope_projection].

Theorem variable_and_scope_rows_have_constructive_checked_selection :
  RowsChecked example_context /\
  SelectedProjectionRow example_context 0 example_variable_declaration example_variable_projection /\
  SelectedProjectionRow example_context 1 example_scope_declaration example_scope_projection.
Proof. repeat constructor; vm_compute; reflexivity. Qed.

Theorem the_example_source_roster_has_unique_operator_pairs :
  UniqueOperatorPairs (context_signature example_context).
Proof.
  change (NoDup [(0, 0); (1, 1)]). constructor.
  - intros [Hequal|Hfalse]; [discriminate|contradiction].
  - constructor; [cbn; tauto|constructor].
Qed.

Theorem the_exact_example_rows_supply_the_existing_scope_and_variable_metadata :
  reference_schema_lookup (context_signature example_context) (C.core_op 0 0 0 None) 0 = Some 0 /\
  scope_schema_lookup (context_signature example_context) (C.core_op 1 1 1 None) 0 = Some (O.scope_schema 0 0 0 None).
Proof. split; reflexivity. Qed.

Definition different_discriminant_declaration := signature_row 0 (A.operator_layout 0 0 37 None)
  [ascii_of_nat 68] (inl 0) None [].
Definition different_discriminant_projection := machine_row 0 (37%N, []) [ascii_of_nat 68] [].
Definition different_discriminant_context : ProjectionContext unit unit :=
  projection_context unit unit tt tt [different_discriminant_declaration] [different_discriminant_projection].

Theorem the_runtime_operator_id_is_not_the_discriminant_index :
  RowsChecked different_discriminant_context /\
  select_rows different_discriminant_context 0 = Some (different_discriminant_declaration, different_discriminant_projection) /\
  select_rows different_discriminant_context 37 = None.
Proof. repeat constructor; vm_compute; reflexivity. Qed.

Theorem different_segment_boundaries_remain_distinct_templates :
  P.templates_distinct
    (abstract_template (103%N, [[ascii_of_nat 7; ascii_of_nat 8]]))
    (abstract_template (103%N, [[ascii_of_nat 7]; [ascii_of_nat 8]])).
Proof. reflexivity. Qed.

Theorem a_nonzero_inline_field_position_is_refused_by_the_existing_check : forall width value kind,
  ~ SchemaCompatible 1 width (SchemaCollection kind None value)
    (P.ProjectInlineValueCollection (collection_code kind)) (collection_canonicalize kind).
Proof. intros width value kind [_ [Hposition Hrest]]. discriminate. Qed.

Theorem a_second_field_is_refused_by_the_existing_inline_check : forall value kind,
  ~ SchemaCompatible 0 2 (SchemaCollection kind None value)
    (P.ProjectInlineValueCollection (collection_code kind)) (collection_canonicalize kind).
Proof. intros value kind [_ [_ [Hwidth Hrest]]]. discriminate. Qed.

Theorem bytes_schema_has_a_checked_existing_projection : forall position width template,
  B.OperatorFits template ->
  FieldCompatible position width SchemaBytes
    (field_observation (P.ProjectBytes (abstract_template template)) [template] false).
Proof.
  intros position width template Hfits.
  unfold FieldCompatible. cbn [observed_projection observed_templates observed_canonicalize].
  split; [constructor; [exact Hfits|constructor]|].
  split; [reflexivity|]. split; [reflexivity|exact I].
Qed.

Example non_utf8_bytes_have_an_exact_existing_projection :
  P.compile_field 7 (P.ProjectBytes (P.machine_op 13 [42])) (C.ByteString [0; 127; 128; 255]) =
    Some (P.compiled_field [P.leaf (P.machine_op 13 [42; 0; 127; 128; 255])] [7]).
Proof. reflexivity. Qed.

Example empty_bytes_still_emit_one_auxiliary_root :
  P.compile_field 7 (P.ProjectBytes (P.machine_op 13 [42])) (C.ByteString []) =
    Some (P.compiled_field [P.leaf (P.machine_op 13 [42])] [7]).
Proof. reflexivity. Qed.

End RewriteProjectionRows.
