From Stdlib Require Import List Bool PeanoNat Lia Strings.String.
From IntegratedRewrite Require Import RewriteOperatorValueTyping.
Import ListNotations.
Module Typing := RewriteOperatorValueTyping.RewriteOperatorValueTyping.
Module Native := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.
Module U := RewriteSourceBoundTyping.RewriteSourceBoundTyping.
Module Fields := RewriteFieldOccurrences.RewriteFieldOccurrences.
Module Q := RewriteNativeLiteralTyping.Q.
Module O := RewriteNativeLiteralTyping.O.
Module G := RewriteNativeLiteralTyping.G.
Module C := RewriteNativeLiteralTyping.C.
Module F := RewriteNativeLiteralTyping.F.
Module D := RewriteNativeLiteralTyping.D.
Module T := RewriteNativeLiteralTyping.T.
Module View := RewriteNativeLiteralTyping.View.
Module B := RewriteNativeLiteralTyping.B.
Module E := RewriteNativeLiteralTyping.E.
Module S := RewriteNativeLiteralTyping.S.
Module Args := RewriteConstructorArguments.RewriteConstructorArguments.

Module RewriteFieldLeafTyping.

Lemma the_same_header_preserves_its_nominal_sort : forall (category_sorts : O.CategorySorts) row node expected,
  Q.HeaderMatches row (C.node_op node) ->
  category_sorts (G.layout_category (Q.signature_layout row)) = Some expected ->
  category_sorts (C.core_category (C.node_op node)) = Some expected.
Proof. intros category_sorts row node expected [Hcategory _] Hsort. now rewrite <- Hcategory. Qed.

Section Source.
Context {Source Category Variant Entry Grammar Bindings : Type}.
Variable categories : Source -> list Category.
Variable category_name : Category -> string.
Variable category_tag : Category -> nat.
Variable roster : Source -> Category -> list Variant.
Variable layout : Source -> Category -> list Entry.
Variable source_kind : Variant -> B.SourceKind.
Variable variant_label : Variant -> string.
Variable entry_variant : Entry -> Variant.
Variable constructor_tag : Entry -> nat.
Variable accepted_discriminant : Entry -> option nat.
Variable grammar_category : Source -> string -> option nat.
Variable production_lookup : Source -> string -> string -> option (nat * nat).
Variable generated_constructor : Source -> Category -> Entry -> option nat.
Variable qualified_label : Source -> Category -> Variant -> RewriteProducerBinding.B.Bytes.
Variable artifact_fields : Source -> Category -> Entry -> option (list Q.SchemaView).
Variable artifact_payload : Source -> Category -> Entry -> option (option nat).
Variable signature : Source -> list Q.SignatureRow.
Variable context : Source -> Q.ProjectionContext Grammar Bindings.
Variable nodes : Source -> list Q.SourceNode.
Variable codecs : Source -> G.CodecEnvironment.
Variable category_sort : Source -> O.CategorySorts.
Variable native_type : Source -> Category -> option string.
Variable boolean_atom_schema : Source -> nat -> bool.
Variable source_boolean : Source -> nat -> option bool.
Variable reflected_boolean_text : Source -> nat -> option string.
Variable reflected_children : Source -> nat -> list nat.
Variable reflected_owner : Source -> nat -> option S.SourceOwner.
Variable reflected_category : Source -> nat -> option nat.
Variable reflected_constructor : Source -> nat -> string -> option nat.
Variable installed_fingerprint : Source -> string.
Variable reflected_fingerprint : Source -> nat -> option string.
Variable value_context : Source -> View.SourceContext.
Variable installed_sort : Source -> nat -> option (string * E.AdmittedSortShape).
Variable carrier_view : Source -> nat -> option Native.LiteralCarrier.


Definition SelectedVariable := @U.VariableAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort (fun source => View.context_sorts (value_context source)).

Definition SelectedBoolean := @Native.BooleanLiteralAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort native_type boolean_atom_schema source_boolean reflected_boolean_text
  reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint reflected_fingerprint
  value_context installed_sort carrier_view.

Variable limits : O.ScopeLimits.
Variable maximum_depth : nat.
Variable ambient : list F.Binding.
Variable ambient_lookup : O.AmbientLookup.

Inductive LeafAt source frames : nat -> F.Value -> nat -> Prop :=
| variable_leaf : forall ci ordinal ri category variant entry row projection root canonical_source variable reference expected,
    SelectedVariable source ci ordinal ri category variant entry row projection root canonical_source variable reference expected
      limits maximum_depth frames ambient ambient_lookup ->
    LeafAt source frames root (F.Bound reference) expected
| boolean_leaf : forall ci ordinal ri category variant entry row projection root canonical_source
    schema coefficient value text owner operator expected,
    SelectedBoolean source ci ordinal ri category variant entry row projection root canonical_source
      schema coefficient value text owner operator expected ->
    NoDup (map F.binder_identity (O.lexical_scope frames ambient)) ->
    LeafAt source frames root (F.Atom operator) expected.

Theorem a_source_leaf_retains_its_actual_root_and_nominal_sort : forall source frames root value expected,
  LeafAt source frames root value expected ->
  exists target, nth_error (nodes source) root = Some target /\
    category_sort source (C.core_category (C.node_op (snd target))) = Some expected.
Proof.
  intros source frames root value expected Hleaf. destruct Hleaf.
  - destruct H as [_ _ _ _ _ _ _ [Hselected] _ Hsort].
    destruct Hselected as [Hnode _ _ Hheader].
    eexists. split; [exact Hnode|]. eapply the_same_header_preserves_its_nominal_sort; eauto.
  - destruct H.
    eexists. split; [eassumption|].
    eapply the_same_header_preserves_its_nominal_sort; eauto.
Qed.

Theorem source_leaf_typing_follows_from_the_actual_producer : forall source frames root value expected,
  LeafAt source frames root value expected ->
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient) value expected.
Proof.
  intros source frames root value expected Hleaf. destruct Hleaf.
  - apply U.a_source_variable_retains_its_actual_reference_field_and_registered_sort with
      (contract := Typing.OperatorNodeContract (value_context source))
      (literals := View.literal_sorts (value_context source)) in H.
    exact (proj2 (proj2 H)).
  - pose proof H as Hliteral.
    eapply Native.the_source_boolean_derives_registered_typing with
      (scope := O.lexical_scope frames ambient) in Hliteral; [|exact []|exact H0].
    eapply Typing.legacy_constructor_typing_transports_to_exact_operator_labels;
      [destruct H; assumption|exact Hliteral|constructor].
Qed.

Theorem missing_canonical_roots_cannot_supply_source_leaves : forall source frames root value expected,
  nth_error (nodes source) root = None -> ~ LeafAt source frames root value expected.
Proof.
  intros source frames root value expected Hmissing Hleaf.
  destruct (a_source_leaf_retains_its_actual_root_and_nominal_sort _ _ _ _ _ Hleaf) as [target [Htarget _]].
  congruence.
Qed.

Record FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended
    (observations : list (F.Value * nat)) : Prop := {
  leaves_carrier : Fields.FieldCarrierAt (context source) (nodes source) (codecs source) (category_sort source)
    (View.context_sorts (value_context source)) limits frames ambient binders parent position canonical_source
    row_index row projection schema field typed extended;
  leaves_source_observations : Forall2
    (fun reference observation => LeafAt source extended reference (fst observation) (snd observation))
    (C.field_refs field) observations
}.

Theorem complete_field_leaf_observations_preserve_the_exact_carrier :
  forall source frames binders parent position canonical_source row_index row projection schema field typed extended observations,
  FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended observations ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field.
Proof.
  intros. destruct H as [[Hselected] _].
  eapply Fields.a_selected_typed_field_recovers_the_complete_original_field; exact Hselected.
Qed.

Theorem every_field_leaf_keeps_its_actual_target_category_frames_and_type :
  forall source frames binders parent position canonical_source row_index row projection schema field typed extended observations
    occurrence value expected,
  FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended observations ->
  nth_error observations occurrence = Some (value, expected) ->
  exists reference category,
    Fields.FieldOccurrenceAt (context source) (nodes source) (codecs source) (category_sort source)
      (View.context_sorts (value_context source)) limits frames ambient binders parent position canonical_source
      row_index row projection schema field typed occurrence reference category extended /\
    reference < parent /\
    LeafAt source extended reference value expected /\ category_sort source category = Some expected /\
    T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
      (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient) value expected.
Proof.
  intros source frames binders parent position canonical_source row_index row projection schema field typed extended observations
    occurrence value expected [Hcarrier Hleaves] Hobservation.
  destruct (Fields.every_right_occurrence_has_its_exact_left_observation _ _ _ _ _ Hleaves occurrence (value, expected) Hobservation)
    as [reference [Hreference Hleaf]].
  cbn in Hleaf.
  destruct (Fields.every_original_reference_has_its_exact_category_and_frame_transition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hcarrier Hreference) as [category [Hoccurrence Htarget]].
  pose proof Hoccurrence as Hphysical.
  apply Fields.each_field_occurrence_retains_its_actual_backward_source_target in Hphysical.
  destruct Hphysical as [target [declaration [Hbefore [Htarget_node [_ [_ [_ Hcategory]]]]]]].
  destruct (a_source_leaf_retains_its_actual_root_and_nominal_sort _ _ _ _ _ Hleaf) as [actual [Hactual Hsort]].
  assert (actual = target) by congruence. subst actual.
  exists reference, category. split; [exact Hoccurrence|]. split; [exact Hbefore|].
  split; [exact Hleaf|]. split.
  - now rewrite Hcategory in Hsort.
  - eapply source_leaf_typing_follows_from_the_actual_producer; exact Hleaf.
Qed.

Theorem all_field_leaf_values_have_registered_types_in_their_exact_frames :
  forall source frames binders parent position canonical_source row_index row projection schema field typed extended observations,
  FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended observations ->
  Forall (fun observation =>
    T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
      (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient) (fst observation) (snd observation)) observations.
Proof.
  intros source frames binders parent position canonical_source row_index row projection schema field typed extended observations
    [Hcarrier Hleaves]. induction Hleaves; constructor; auto.
  eapply source_leaf_typing_follows_from_the_actual_producer; exact H.
Qed.

Theorem complete_field_leaf_observations_keep_every_reference_position :
  forall source frames binders parent position canonical_source row_index row projection schema field typed extended observations,
  FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended observations ->
  List.length (C.field_refs field) = List.length observations /\
  List.length (RewriteFieldOccurrences.A.reference_categories schema field) = List.length observations.
Proof.
  intros source frames binders parent position canonical_source row_index row projection schema field typed extended observations
    [[Hselected] Hleaves].
  apply Forall2_length in Hleaves. split; [exact Hleaves|].
  rewrite <- Hleaves. eapply Fields.selected_field_categories_cover_every_reference_occurrence; exact Hselected.
Qed.

Theorem a_changed_target_category_sort_refuses_the_source_leaf :
  forall source frames root target value expected actual,
  nth_error (nodes source) root = Some target ->
  category_sort source (C.core_category (C.node_op (snd target))) = Some actual ->
  actual <> expected -> ~ LeafAt source frames root value expected.
Proof.
  intros source frames root target value expected actual Htarget Hsort Hdifferent Hleaf.
  destruct (a_source_leaf_retains_its_actual_root_and_nominal_sort _ _ _ _ _ Hleaf) as [found [Hfound Hexpected]].
  assert (found = target) by congruence. subst found. congruence.
Qed.

Theorem repeated_source_references_retain_both_leaf_occurrences :
  forall source frames binders parent position canonical_source row_index row projection schema field typed extended
    reference value expected,
  Fields.FieldCarrierAt (context source) (nodes source) (codecs source) (category_sort source)
    (View.context_sorts (value_context source)) limits frames ambient binders parent position canonical_source
    row_index row projection schema field typed extended ->
  C.field_refs field = [reference; reference] ->
  LeafAt source extended reference value expected ->
  FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended
    [(value, expected); (value, expected)].
Proof. intros. constructor; [assumption|]. rewrite H0. repeat constructor; assumption. Qed.

Theorem missing_one_repeated_occurrence_refuses_the_complete_field :
  forall source frames binders parent position canonical_source row_index row projection schema field typed extended reference observation,
  C.field_refs field = [reference; reference] ->
  ~ FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended [observation].
Proof.
  intros source frames binders parent position canonical_source row_index row projection schema field typed extended reference observation Hrefs Hfield.
  apply complete_field_leaf_observations_keep_every_reference_position in Hfield.
  destruct Hfield as [Hlength _]. rewrite Hrefs in Hlength. discriminate.
Qed.

Theorem zero_reference_fields_still_require_the_complete_carrier :
  forall source frames binders parent position canonical_source row_index row projection schema field typed extended,
  C.field_refs field = [] ->
  (FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema field typed extended [] <->
   Fields.FieldCarrierAt (context source) (nodes source) (codecs source) (category_sort source)
     (View.context_sorts (value_context source)) limits frames ambient binders parent position canonical_source
     row_index row projection schema field typed extended).
Proof. intros. split; [intros [Hcarrier _]; exact Hcarrier|].
  intros Hcarrier. constructor; [exact Hcarrier|]. rewrite H. constructor. Qed.

Theorem an_opaque_field_with_no_children_does_not_acquire_closed_support :
  forall source frames binders parent position canonical_source row_index row projection schema codec bytes typed extended observe literal name,
  FieldLeavesAt source frames binders parent position canonical_source row_index row projection schema (C.OpaqueField codec bytes) typed extended [] ->
  observe literal = None ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some (C.OpaqueField codec bytes) /\
  T.check_fresh observe name (F.Atom literal) = false.
Proof. intros. split; [eapply complete_field_leaf_observations_preserve_the_exact_carrier; eauto|].
  unfold T.check_fresh. cbn. now rewrite H0. Qed.

Theorem a_bound_source_leaf_cannot_use_missing_lexical_frames :
  forall source root target reference expected depth slot,
  nth_error (nodes source) root = Some target ->
  C.node_fields (snd target) = [C.VariableField (C.BoundVariable depth slot)] ->
  ~ LeafAt source [] root (F.Bound reference) expected.
Proof.
  intros source root target reference expected depth slot Htarget Hfields Hleaf.
  inversion Hleaf; subst.
  match goal with Hvariable : SelectedVariable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct Hvariable as [_ _ _ _ _ _ Hactual_fields [Hselected] [_ [_ Hview]] _ _] end.
  destruct Hselected as [Hactual _].
  assert (canonical_source = target) by congruence. subst canonical_source.
  rewrite Hfields in Hactual_fields. injection Hactual_fields as <-.
  inversion Hview; subst.
  match goal with Hmissing : nth_error [] ?index = Some _ |- _ => destruct index; discriminate Hmissing end.
Qed.

End Source.
Import Args Native.

Definition FixtureLeafAt value := @LeafAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => native_fixture_nodes value) (fun _ => native_fixture_codecs)
  composed_category_sort (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some value else None)
  (fun _ root => if Nat.eqb root 1 then Some (boolean_reflected_label value) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => native_fixture_context value) (fun _ => native_fixture_installed_sort)
  (fun _ tag => if Nat.eqb tag 0 then Some BooleanCarrier else None)
  (O.scope_limits 8 8) 8 [] (fun _ => None).

Definition FixtureFieldLeavesAt value := @FieldLeavesAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => native_fixture_nodes value) (fun _ => native_fixture_codecs)
  composed_category_sort (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some value else None)
  (fun _ root => if Nat.eqb root 1 then Some (boolean_reflected_label value) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => native_fixture_context value) (fun _ => native_fixture_installed_sort)
  (fun _ tag => if Nat.eqb tag 0 then Some BooleanCarrier else None)
  (O.scope_limits 8 8) 8 [] (fun _ => None).

Example the_actual_name_root_supplies_its_source_leaf : forall boolean,
  FixtureLeafAt boolean tt composed_frames 0 (F.Bound (F.binding 20 20)) 20.
Proof.
  intros boolean. eapply variable_leaf.
  exact (native_fixture_name_uses_the_actual_name_producer boolean).
Qed.

Example both_actual_booleans_supply_source_leaves_under_the_scope_frame : forall boolean,
  FixtureLeafAt boolean tt composed_extended 1 (F.Atom 61) 10.
Proof.
  intros boolean. eapply boolean_leaf.
  - exact (the_actual_literal_producer_supplies_both_boolean_values boolean).
  - change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
Qed.

Example the_actual_name_field_retains_its_source_leaf : forall boolean,
  FixtureFieldLeavesAt boolean tt composed_frames [] 2 0 (0, composed_ordinary_node) 0
    (B.fixture_row 0) (U.fixture_projection 0) (Q.SchemaChild 8) (C.ChildRef 0) (G.TypedChild 0)
    composed_frames [(F.Bound (F.binding 20 20), 20)].
Proof.
  intros boolean. constructor.
  - constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
        reflexivity.
      * repeat split; reflexivity.
      * split; [split; exact I|]. constructor; [|constructor]. split; [lia|].
        exists (7, composed_name_node), composed_name_row. repeat split; reflexivity.
    + exact (native_fixture_references_are_strictly_backward boolean).
    + exact composed_rows_have_unique_grammar_operator_pairs.
    + constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
  - constructor; [apply the_actual_name_root_supplies_its_source_leaf|constructor].
Qed.

Example the_actual_scope_field_retains_its_native_body_and_extended_frame : forall boolean,
  FixtureFieldLeavesAt boolean tt composed_frames [F.binding 10 20] 2 1 (0, composed_ordinary_node) 0
    (B.fixture_row 0) (U.fixture_projection 0) (Q.SchemaScope (O.scope_schema 8 7 1 (Some 1)))
    (C.ScopeRef 8 1 1) (G.TypedScope 8 1 1) composed_extended [(F.Atom 61, 10)].
Proof.
  intros boolean. constructor.
  - pose proof (native_fixture_scope_retains_its_actual_name_and_literal_body boolean) as Hscope.
    destruct Hscope as [_ _ _ _ _ [Hcarrier _]]. exact Hcarrier.
  - constructor; [apply both_actual_booleans_supply_source_leaves_under_the_scope_frame|constructor].
Qed.

Example actual_field_composition_derives_the_name_and_native_body_types : forall boolean,
  T.RegisteredTyped composed_sorts (Typing.OperatorNodeContract (native_fixture_context boolean))
    (View.literal_sorts (native_fixture_context boolean)) (O.lexical_scope composed_frames [])
    (F.Bound (F.binding 20 20)) 20 /\
  T.RegisteredTyped composed_sorts (Typing.OperatorNodeContract (native_fixture_context boolean))
    (View.literal_sorts (native_fixture_context boolean)) (O.lexical_scope composed_extended [])
    (F.Atom 61) 10.
Proof.
  intros boolean.
  pose proof (the_actual_name_field_retains_its_source_leaf boolean) as Hname.
  pose proof (the_actual_scope_field_retains_its_native_body_and_extended_frame boolean) as Hbody.
  apply all_field_leaf_values_have_registered_types_in_their_exact_frames in Hname.
  apply all_field_leaf_values_have_registered_types_in_their_exact_frames in Hbody.
  inversion Hname; inversion Hbody; subst. split; assumption.
Qed.

Example the_source_scope_wraps_the_actual_typed_boolean_body : forall boolean,
  T.RegisteredTyped composed_sorts (Typing.OperatorNodeContract (native_fixture_context boolean))
    (View.literal_sorts (native_fixture_context boolean)) (O.lexical_scope composed_frames [])
    (F.Bind [F.binding 10 20] (F.Atom 61)) 30.
Proof.
  intros boolean.
  pose proof (native_fixture_scope_retains_its_actual_name_and_literal_body boolean) as Hscope.
  destruct Hscope as [_ _ _ _ _ [[_ _ _ Hframes] _]].
  inversion Hframes as [schema0 field0 Hordinary|schema0 domain0 arity0 body0 extended0 Hview]; subst.
  eapply U.the_exact_unary_scope_context_types_its_bound_value; try eassumption; try reflexivity.
  exact (proj2 (actual_field_composition_derives_the_name_and_native_body_types boolean)).
Qed.

Example a_missing_root_does_not_supply_a_fixture_leaf : forall boolean frames value expected,
  ~ FixtureLeafAt boolean tt frames 3 value expected.
Proof. intros. eapply missing_canonical_roots_cannot_supply_source_leaves. reflexivity. Qed.
Example the_name_root_cannot_supply_the_boolean_body : forall boolean,
  ~ FixtureLeafAt boolean tt composed_extended 0 (F.Atom 61) 10.
Proof. intros. eapply a_changed_target_category_sort_refuses_the_source_leaf;
  [reflexivity|reflexivity|discriminate]. Qed.

Example the_name_reference_requires_its_actual_lexical_frame : forall boolean,
  ~ FixtureLeafAt boolean tt [] 0 (F.Bound (F.binding 20 20)) 20.
Proof. intros. eapply a_bound_source_leaf_cannot_use_missing_lexical_frames;
  [reflexivity|reflexivity]. Qed.

End RewriteFieldLeafTyping.
