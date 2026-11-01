From Stdlib Require Import List Bool PeanoNat Lia Strings.String NArith.
From IntegratedRewrite Require Import RewriteFieldOccurrences.
Import ListNotations.
Module B := RewriteProducerBinding.RewriteProducerBinding.
Module Fields := RewriteFieldOccurrences.RewriteFieldOccurrences.
Module Q := RewriteFieldOccurrences.Q.
Module O := RewriteFieldOccurrences.O.
Module G := RewriteFieldOccurrences.G.
Module C := RewriteFieldOccurrences.C.
Module F := RewriteFieldOccurrences.F.
Module D := RewriteFieldOccurrences.D.
Module T := RewriteFieldOccurrences.T.
Module Bytes := RewriteProducerBinding.B.
Module P := RewriteFieldOccurrences.P.
Module Bridge := RewriteBinderFieldBridge.RewriteBinderFieldBridge.
Module R := RewriteProducerBinding.R.

Module RewriteSourceBoundTyping.

Theorem an_expected_unary_function_sort_is_registered : forall sorts function_sort domain codomain,
  D.unary_view sorts function_sort 1 = Some (domain, codomain) -> T.RegisteredSort sorts function_sort.
Proof.
  intros sorts function_sort domain codomain Hview. unfold D.unary_view in Hview.
  destruct (D.lookup function_sort sorts) as [descriptor|] eqn:Hlookup; [exists descriptor; exact Hlookup|discriminate].
Qed.

Theorem raw_unary_bounds_and_the_actual_scope_fix_one_binder :
  forall raw_kind category_sorts sorts arena schema limits frames ambient roster domain arity body extended,
  Bridge.BinderBounds raw_kind R.SingleBinder schema ->
  O.ScopeView category_sorts sorts arena schema limits frames ambient roster (C.ScopeRef domain arity body) body extended ->
  exists reference, roster = [reference].
Proof.
  intros raw_kind category_sorts sorts arena schema limits frames ambient roster domain arity body extended Hbounds Hview.
  pose proof (O.a_scope_view_preserves_its_exact_body_and_single_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Hview) as [_ [_ Harity]].
  pose proof (O.scope_admission_checks_schema_and_resource_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ Hview) as [_ [Hmin [Hmax _]]].
  inversion Hbounds; subst. cbn in Hmin, Hmax. specialize (Hmax 1 eq_refl).
  destruct roster as [|reference [|extra rest]]; cbn in Hmin, Hmax; try lia.
  exists reference. reflexivity.
Qed.

Theorem the_exact_unary_scope_context_types_its_bound_value :
  forall category_sorts sorts arena schema limits frames ambient reference domain arity body extended
    function_sort domain_sort body_sort body_value contract literals,
  O.ScopeView category_sorts sorts arena schema limits frames ambient [reference] (C.ScopeRef domain arity body) body extended ->
  D.unary_view sorts function_sort 1 = Some (domain_sort, body_sort) ->
  category_sorts (O.scope_domain schema) = Some domain_sort ->
  category_sorts (O.scope_body_category schema) = Some body_sort ->
  T.RegisteredTyped sorts contract literals (O.lexical_scope extended ambient) body_value body_sort ->
  T.RegisteredTyped sorts contract literals (O.lexical_scope frames ambient) (F.Bind [reference] body_value) function_sort.
Proof.
  intros category_sorts sorts arena schema limits frames ambient reference domain arity body extended
    function_sort domain_sort body_sort body_value contract literals Hview Hfunction Hdomain_sort Hbody_sort Htyped.
  pose proof (O.a_scope_body_uses_exactly_the_extended_lexical_context _ _ _ _ _ _ _ _ _ _ _ Hview) as [Hscope Hunique].
  assert (Hdomain : T.RegisteredSort sorts domain_sort /\ F.binder_category reference = domain_sort).
  { inversion Hview; subst.
    match goal with Hlookup : category_sorts (O.scope_domain schema) = Some ?actual |- _ =>
      assert (actual = domain_sort) by congruence; subst actual end.
    split; [assumption|].
    match goal with Hroster : Forall _ [reference] |- _ => inversion Hroster; assumption end. }
  destruct Hdomain as [Hregistered Hcategory]. rewrite Hscope in Hunique, Htyped.
  eapply T.RegisteredBind with (domain := domain_sort) (codomain := body_sort).
  - exact Hunique.
  - eapply an_expected_unary_function_sort_is_registered; exact Hfunction.
  - exact Hregistered.
  - eapply T.registered_typing_requires_known_result_sorts; exact Htyped.
  - exact Hfunction.
  - exact Hcategory.
  - exact Htyped.
Qed.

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
Variable qualified_label : Source -> Category -> Variant -> Bytes.Bytes.
Variable artifact_fields : Source -> Category -> Entry -> option (list Q.SchemaView).
Variable artifact_payload : Source -> Category -> Entry -> option (option nat).
Variable signature : Source -> list Q.SignatureRow.
Variable context : Source -> Q.ProjectionContext Grammar Bindings.
Variable nodes : Source -> list Q.SourceNode.
Variable codecs : Source -> G.CodecEnvironment.
Variable category_sort : Source -> O.CategorySorts.
Variable sorts : Source -> D.Sorts.

Definition SelectedBoundRow := @B.BoundRow Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature.

Record VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup : Prop := {
  variable_source_row : SelectedBoundRow source ci ordinal ri category variant entry row;
  variable_context_signature : Q.context_signature (context source) = signature source;
  variable_raw_kind : source_kind variant = B.Var;
  variable_complete_schema : Q.signature_fields row = [Q.SchemaVariable (G.layout_category (Q.signature_layout row))];
  variable_absent_schema_payload : Q.signature_payload_schema row = None;
  variable_absent_main_payload : C.core_payload (C.node_op (snd canonical_source)) = None;
  variable_complete_fields : C.node_fields (snd canonical_source) = [C.VariableField variable];
  variable_field_carrier : Fields.FieldCarrierAt (context source) (nodes source) (codecs source) (category_sort source) (sorts source)
    limits frames ambient [] parent 0 canonical_source ri row projection
    (Q.SchemaVariable (G.layout_category (Q.signature_layout row))) (C.VariableField variable) (G.TypedVariable variable) frames;
  variable_reference_view : O.CheckedReferenceView (category_sort source) (sorts source) maximum_depth frames ambient ambient_lookup
    (G.layout_category (Q.signature_layout row)) variable reference;
  variable_expected_sort : category_sort source (G.layout_category (Q.signature_layout row)) = Some expected;
  variable_whole_decode : G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) =
    Some (G.typed_node (G.typed_op (G.layout_category (Q.signature_layout row))
      (G.layout_constructor (Q.signature_layout row)) (G.layout_discriminant (Q.signature_layout row)) None) [G.TypedVariable variable])
}.

Theorem a_source_variable_retains_its_actual_reference_field_and_registered_sort :
  forall source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup contract literals,
  VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup ->
  O.ReferenceAt (category_sort source) (sorts source) maximum_depth frames ambient ambient_lookup (map snd (nodes source))
    (Q.reference_schema_lookup (Q.context_signature (context source))) parent 0 reference /\
  F.binder_category reference = expected /\
  T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient) (F.Bound reference) expected.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup contract literals
    [Hbound Hsignature Hkind Hcomplete_schema Hschema_payload Hmain_payload Hcomplete_fields Hcarrier Hview Hexpected].
  destruct Hcarrier as [Hselected Harena Hunique Hframes].
  destruct Hselected as [Hnode Hindex Hrow Hheader Hfield Hschema Hadmission Hdecode].
  assert (Hcanonical : nth_error (map snd (nodes source)) parent = Some (snd canonical_source)).
  { rewrite List.nth_error_map. exact (f_equal (option_map (@snd nat (C.Node C.CoreOp))) Hnode). }
  assert (Hreference : O.ReferenceAt (category_sort source) (sorts source) maximum_depth frames ambient ambient_lookup
    (map snd (nodes source)) (Q.reference_schema_lookup (Q.context_signature (context source))) parent 0 reference).
  { eapply Q.selected_variable_schema_supplies_the_existing_reference_relation; eauto. }
  assert (Hcategory : F.binder_category reference = expected).
  { destruct Hview as [_ [_ Hview]]. inversion Hview; subst; congruence. }
  split; [exact Hreference|]. split; [exact Hcategory|]. rewrite <- Hcategory.
  eapply O.an_object_reference_at_its_declared_field_has_registered_typing; exact Hreference.
Qed.

Theorem source_variable_interpretation_cannot_use_another_raw_role :
  forall source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup,
  source_kind variant <> B.Var ->
  ~ VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup.
Proof. intros. intros Hvariable. destruct Hvariable. contradiction. Qed.

Theorem a_variable_field_inside_a_larger_constructor_is_not_a_source_variable :
  forall source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup,
  C.node_fields (snd canonical_source) <> [C.VariableField variable] ->
  ~ VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup.
Proof. intros. intros Hvariable. destruct Hvariable. contradiction. Qed.

Theorem a_source_variable_cannot_choose_an_unregistered_category_sort :
  forall source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup,
  category_sort source (G.layout_category (Q.signature_layout row)) = None ->
  ~ VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup.
Proof. intros. intros Hvariable. destruct Hvariable. congruence. Qed.

Theorem a_source_variable_cannot_use_an_absent_frame_slot :
  forall source ci ordinal ri category variant entry row projection parent canonical_source depth slot selected reference expected
    limits maximum_depth frames ambient ambient_lookup,
  nth_error frames depth = Some selected -> nth_error (O.frame_roster selected) slot = None ->
  ~ VariableAt source ci ordinal ri category variant entry row projection parent canonical_source (C.BoundVariable depth slot) reference expected
    limits maximum_depth frames ambient ambient_lookup.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source depth slot selected reference expected
    limits maximum_depth frames ambient ambient_lookup Hframe Hmissing Hvariable.
  destruct Hvariable as [_ _ _ _ _ _ _ _ [_ [_ Hview]]].
  eapply O.a_missing_frame_slot_cannot_supply_an_object_reference; eauto.
Qed.

Theorem fixed_source_variable_coordinates_determine_the_reference_and_nominal_sort :
  forall source ci ordinal ri category variant entry row projection parent canonical_source variable left left_sort right right_sort
    limits maximum_depth frames ambient ambient_lookup,
  VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable left left_sort
    limits maximum_depth frames ambient ambient_lookup ->
  VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable right right_sort
    limits maximum_depth frames ambient ambient_lookup -> left = right /\ left_sort = right_sort.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source variable left left_sort right right_sort
    limits maximum_depth frames ambient ambient_lookup Hleft Hright.
  destruct Hleft as [_ _ _ _ _ _ _ _ [_ [_ Hlview]] Hlsort].
  destruct Hright as [_ _ _ _ _ _ _ _ [_ [_ Hrview]] Hrsort].
  split; [eapply O.a_checked_reference_is_determined_by_its_environment; eauto|congruence].
Qed.

Context {Field : Type}.
Variable reconstruction_plan : Source -> Category -> Entry -> option R.ConstructorPlan.
Variable descriptors : Source -> list R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.

Definition SelectedSourceBinder := @Bridge.SourceBinder Source Category Variant Entry Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  reconstruction_plan signature descriptors raw_scope_names raw_prefix_fields entry_prefix_fields source_field_action source_field_schema
  all_fields_invertible.

Record UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended : Prop := {
  unary_source_binder : SelectedSourceBinder source ci ordinal ri category variant entry row descriptor
    domain_name body_name actions schemas body_tag schema R.SingleBinder;
  unary_context_signature : Q.context_signature (context source) = signature source;
  unary_raw_kind : source_kind variant = B.Binder;
  unary_complete_fields : C.node_fields (snd canonical_source) = prefix_fields ++ [C.ScopeRef domain arity body];
  unary_prefix_length : List.length prefix_fields = List.length actions;
  unary_body_occurrence : Fields.FieldOccurrenceAt (context source) (nodes source) (codecs source) (category_sort source) (sorts source)
    limits frames ambient binders parent (List.length actions) canonical_source ri row projection
    (Q.SchemaScope schema) (C.ScopeRef domain arity body) (G.TypedScope domain arity body) 0 body (O.scope_body_category schema) extended;
  unary_expected_function : D.unary_view (sorts source) function_sort 1 = Some (domain_sort, body_sort);
  unary_domain_sort : category_sort source (O.scope_domain schema) = Some domain_sort;
  unary_body_sort : category_sort source (O.scope_body_category schema) = Some body_sort;
  unary_whole_decode : exists typed_prefix typed_operator,
    G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) =
      Some (G.typed_node typed_operator (typed_prefix ++ [G.TypedScope domain arity body])) /\
    List.length typed_prefix = List.length actions
}.

Theorem a_source_bound_unary_scope_types_only_its_actual_recursive_body :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended body_value contract literals
    (interpret : list O.Frame -> nat -> F.Value -> nat -> Prop),
  UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope child_frames ambient) value expected) ->
  interpret extended body body_value body_sort ->
  exists reference, binders = [reference] /\ body < parent /\
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient)
      (F.Bind [reference] body_value) function_sort.
Proof.
  intros source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended body_value contract literals interpret
    [Hsource Hsignature Hkind Hfields Hprefix Hoccurrence Hfunction Hdomain Hbody_sort] Hrecursive Hinterpreted.
  pose proof Hoccurrence as [[Hselected Harena Hunique Hframes] Hrefs].
  assert (Hview : O.ScopeView (category_sort source) (sorts source) (map snd (nodes source)) schema limits frames ambient binders
    (C.ScopeRef domain arity body) body extended).
  { inversion Hframes; subst.
    - exfalso. match goal with H : Fields.NonScope _ |- _ => eapply H; reflexivity end.
    - assumption. }
  destruct Hsource as [_ _ _ _ _ _ _ _ _ _ _ _ Hbounds].
  destruct (raw_unary_bounds_and_the_actual_scope_fix_one_binder _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hview)
    as [reference Hbinders].
  assert (Hbefore : body < parent).
  { eapply O.a_scope_at_an_admitted_field_uses_a_backward_body_reference.
    eapply Fields.selected_scope_occurrences_reuse_the_original_scope_at_relation. exact (proj1 Hoccurrence). }
  exists reference. split; [exact Hbinders|]. split; [exact Hbefore|]. subst binders.
  eapply the_exact_unary_scope_context_types_its_bound_value; eauto.
Qed.

Theorem source_unary_scope_interpretation_cannot_use_another_raw_role :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended,
  source_kind variant <> B.Binder ->
  ~ UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended.
Proof. intros. intros Hscope. destruct Hscope. contradiction. Qed.

Theorem a_source_unary_scope_cannot_change_its_expected_function_contract :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended,
  D.unary_view (sorts source) function_sort 1 <> Some (domain_sort, body_sort) ->
  ~ UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended.
Proof. intros. intros Hscope. destruct Hscope. contradiction. Qed.

Theorem a_source_unary_scope_cannot_change_its_domain_sort :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended,
  category_sort source (O.scope_domain schema) <> Some domain_sort ->
  ~ UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended.
Proof. intros. intros Hscope. destruct Hscope. contradiction. Qed.

Theorem a_source_unary_scope_cannot_change_its_body_sort :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended,
  category_sort source (O.scope_body_category schema) <> Some body_sort ->
  ~ UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended.
Proof. intros. intros Hscope. destruct Hscope. contradiction. Qed.

Theorem a_source_unary_scope_cannot_discard_a_failed_whole_node_decode :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended,
  G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) = None ->
  ~ UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended.
Proof.
  intros. intros Hscope. destruct Hscope as [_ _ _ _ _ _ _ _ _ [typed_prefix [typed_operator [Hdecode _]]]].
  congruence.
Qed.

End Source.

Definition fixture_scope_observation := Q.field_observation
  (P.ProjectScope 8 (Q.abstract_template Q.example_scope_template)) [Q.example_scope_template] false.
Definition fixture_child_observation := Q.field_observation P.ProjectChild [] false.
Definition fixture_sequence_template : Bytes.OperatorObservation := (102%N, []).
Definition fixture_projection entry := Q.machine_row (B.fixture_stable entry)
  (N.of_nat (B.fixture_stable entry), []) (B.fixture_qualified entry)
  (match entry with
   | 0 => [fixture_child_observation; fixture_scope_observation]
   | 2 => [Q.field_observation (P.ProjectVariable (Q.abstract_template Q.example_variable_template)) [Q.example_variable_template] false]
   | 4 | 5 => [fixture_scope_observation]
   | 6 => [fixture_child_observation; fixture_child_observation]
   | 7 => [fixture_child_observation;
       Q.field_observation (P.ProjectSequence (Q.abstract_template fixture_sequence_template)) [fixture_sequence_template] false]
   | _ => []
   end).
Definition fixture_context : Q.ProjectionContext unit unit := Q.projection_context unit unit tt tt
  (map B.fixture_row B.fixture_accepted) (map fixture_projection B.fixture_accepted).
Definition fixture_variable_node variable := C.node (C.core_op 7 43 1 None) [C.VariableField variable].
Definition fixture_binder_node := C.node (C.core_op 7 45 3 None) [C.ScopeRef 8 1 0].
Definition fixture_nodes variable := [(1, fixture_variable_node variable); (3, fixture_binder_node)].
Definition fixture_category_sort (_ : unit) category :=
  if Nat.eqb category 7 then Some 0 else if Nat.eqb category 8 then Some 1 else None.
Definition fixture_sorts : D.Sorts := [(0, D.Syntax); (1, D.Syntax); (2, D.Function 1 0 false)].
Definition fixture_outer_frame := O.frame 7 [F.binding 20 0].
Definition fixture_inner_frame := O.frame 8 [F.binding 10 1].

Lemma the_fixture_uses_one_completely_checked_signature_and_projection_roster : Q.RowsChecked fixture_context.
Proof. repeat constructor; vm_compute; reflexivity. Qed.

Lemma the_fixture_signature_has_unique_grammar_operator_pairs : Q.UniqueOperatorPairs (Q.context_signature fixture_context).
Proof.
  unfold Q.UniqueOperatorPairs. cbn.
  repeat constructor; cbn; intuition discriminate.
Qed.

Lemma every_fixture_variable_and_scope_reference_is_backward : forall variable,
  C.well_formed_arena (map snd (fixture_nodes variable)).
Proof.
  intros variable [|[|index]] fields Hfields; cbn in Hfields.
  - injection Hfields as <-. constructor.
  - injection Hfields as <-. constructor; [lia|constructor].
  - destruct index; discriminate.
Qed.

Definition FixtureVariableAt variable codecs := @VariableAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  (fun _ _ => B.fixture_roster) (fun _ _ => B.fixture_roster) B.fixture_kind B.fixture_label
  (fun entry => entry) (fun entry => entry) B.fixture_discriminant B.fixture_grammar_category B.fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => B.fixture_qualified entry)
  (fun _ _ entry => Some (B.fixture_fields entry)) (fun _ _ entry => Some (B.fixture_payload entry))
  (fun _ => map B.fixture_row B.fixture_accepted) (fun _ => fixture_context) (fun _ => fixture_nodes variable)
  (fun _ => codecs) fixture_category_sort (fun _ => fixture_sorts).

Example the_actual_variable_producer_types_a_body_under_its_two_exact_frames : forall codecs,
  FixtureVariableAt (C.BoundVariable 1 0) codecs tt 0 2 1 0 2 2 (B.fixture_row 2) (fixture_projection 2)
    0 (1, fixture_variable_node (C.BoundVariable 1 0)) (C.BoundVariable 1 0) (F.binding 20 0) 0
    (O.scope_limits 8 8) 8 [fixture_inner_frame; fixture_outer_frame] [] (fun _ => None).
Proof.
  intros codecs. constructor; try reflexivity.
  - exact (proj1 B.generated_variable_and_literal_are_selected_by_their_raw_kinds).
  - constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _
          the_fixture_uses_one_completely_checked_signature_and_projection_roster)). reflexivity.
      * repeat split; reflexivity.
      * split; [|constructor]. split; [exact I|].
        unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits.
        split; vm_compute; reflexivity.
    + apply every_fixture_variable_and_scope_reference_is_backward.
    + exact the_fixture_signature_has_unique_grammar_operator_pairs.
    + constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
  - split.
    + intros left right left_reference right_reference Hleft. discriminate Hleft.
    + split.
      * change (NoDup [20; 10]). repeat constructor; cbn; intuition discriminate.
      * eapply O.reference_bound with (selected := fixture_outer_frame).
        -- lia.
        -- reflexivity.
        -- reflexivity.
        -- reflexivity.
        -- reflexivity.
        -- exists D.Syntax. reflexivity.
Qed.

Definition FixtureUnaryScopeAt variable codecs := @UnaryScopeAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  (fun _ _ => B.fixture_roster) (fun _ _ => B.fixture_roster) B.fixture_kind B.fixture_label
  (fun entry => entry) (fun entry => entry) B.fixture_discriminant B.fixture_grammar_category B.fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => B.fixture_qualified entry)
  (fun _ _ entry => Some (B.fixture_fields entry)) (fun _ _ entry => Some (B.fixture_payload entry))
  (fun _ => map B.fixture_row B.fixture_accepted) (fun _ => fixture_context) (fun _ => fixture_nodes variable)
  (fun _ => codecs) fixture_category_sort (fun _ => fixture_sorts) (nat * bool)%type
  (fun _ _ entry => Some (B.fixture_plan entry))
  (fun _ => map (fun entry => R.ConstructorSlot (B.fixture_descriptor entry)) B.fixture_accepted)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields
  Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true).

Example the_actual_unary_producer_uses_its_body_under_the_exact_extended_frames : forall codecs,
  FixtureUnaryScopeAt (C.BoundVariable 1 0) codecs tt 0 4 3 0 4 4 (B.fixture_row 4) (fixture_projection 4)
    (B.fixture_descriptor 4) 1 (3, fixture_binder_node) "Name"%string "Proc"%string [] [] 0
    (O.scope_schema 8 7 1 (Some 1)) [] 8 1 0 [F.binding 10 1] 2 1 0
    (O.scope_limits 8 8) [fixture_outer_frame] [] [fixture_inner_frame; fixture_outer_frame].
Proof.
  intros codecs. constructor; try reflexivity.
  - exact (proj1 Bridge.the_generated_unary_binder_retains_its_empty_prefix_and_actual_hol_provenance).
  - split; [|split; reflexivity]. constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _
          the_fixture_uses_one_completely_checked_signature_and_projection_roster)). reflexivity.
      * repeat split; reflexivity.
      * split.
        -- split.
           ++ split; [reflexivity|]. split; [cbn; lia|].
              intros maximum Hmaximum. injection Hmaximum as <-. lia.
           ++ unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.U32Fits, Bytes.WordFits.
              vm_compute. reflexivity.
        -- constructor; [|constructor]. split; [lia|].
           exists (1, fixture_variable_node (C.BoundVariable 1 0)), (B.fixture_row 2).
           repeat split; reflexivity.
    + apply every_fixture_variable_and_scope_reference_is_backward.
    + exact the_fixture_signature_has_unique_grammar_operator_pairs.
    + constructor. eapply O.scope_checked with
        (body_node := fixture_variable_node (C.BoundVariable 1 0)) (domain_sort := 1) (body_sort := 0);
        try reflexivity.
      * exists D.Syntax. reflexivity.
      * exists D.Syntax. reflexivity.
      * intros maximum Hmaximum. injection Hmaximum as <-. lia.
      * cbn. lia.
      * cbn. lia.
      * constructor; [reflexivity|constructor].
      * change (NoDup [20; 10]). repeat constructor; cbn; intuition discriminate.
  - exists [], (G.typed_op 7 45 3 None). split; reflexivity.
Qed.

Definition FixtureVariableInterpretation codecs frames root value expected :=
  exists reference, value = F.Bound reference /\
    FixtureVariableAt (C.BoundVariable 1 0) codecs tt 0 2 1 0 2 2 (B.fixture_row 2) (fixture_projection 2)
      root (1, fixture_variable_node (C.BoundVariable 1 0)) (C.BoundVariable 1 0) reference expected
      (O.scope_limits 8 8) 8 frames [] (fun _ => None).

Example the_actual_unary_scope_and_variable_body_compose_at_the_declared_function_sort : forall (codecs : G.CodecEnvironment) contract literals,
  T.RegisteredTyped fixture_sorts contract literals (O.lexical_scope [fixture_outer_frame] [])
    (F.Bind [F.binding 10 1] (F.Bound (F.binding 20 0))) 2.
Proof.
  intros codecs contract literals.
  pose proof (the_actual_unary_producer_uses_its_body_under_the_exact_extended_frames codecs) as Hscope.
  assert (Hrecursive : forall child_frames child value expected,
    child < 1 -> FixtureVariableInterpretation codecs child_frames child value expected ->
    T.RegisteredTyped fixture_sorts contract literals (O.lexical_scope child_frames []) value expected).
  { intros child_frames child value expected Hbefore [reference [Hvalue Hvariable]]. subst value.
    eapply a_source_variable_retains_its_actual_reference_field_and_registered_sort in Hvariable.
    exact (proj2 (proj2 Hvariable)). }
  assert (Hbody : FixtureVariableInterpretation codecs [fixture_inner_frame; fixture_outer_frame] 0 (F.Bound (F.binding 20 0)) 0).
  { exists (F.binding 20 0). split; [reflexivity|].
    apply the_actual_variable_producer_types_a_body_under_its_two_exact_frames. }
  eapply a_source_bound_unary_scope_types_only_its_actual_recursive_body with
    (interpret := FixtureVariableInterpretation codecs) (body_value := F.Bound (F.binding 20 0))
    (contract := contract) (literals := literals) in Hscope.
  - destruct Hscope as [reference [Hroster [Hbefore Htyped]]]. injection Hroster as <-. exact Htyped.
  - exact Hrecursive.
  - exact Hbody.
Qed.

Example the_unary_producer_cannot_interpret_an_unrelated_body_reference : forall codecs body,
  body <> 0 ->
  ~ FixtureUnaryScopeAt (C.BoundVariable 1 0) codecs tt 0 4 3 0 4 4 (B.fixture_row 4) (fixture_projection 4)
    (B.fixture_descriptor 4) 1 (3, fixture_binder_node) "Name"%string "Proc"%string [] [] 0
    (O.scope_schema 8 7 1 (Some 1)) [] 8 1 body [F.binding 10 1] 2 1 0
    (O.scope_limits 8 8) [fixture_outer_frame] [] [fixture_inner_frame; fixture_outer_frame].
Proof.
  intros codecs body Hother [_ _ _ Hfields]. cbn in Hfields. injection Hfields as Hequal. congruence.
Qed.

Example the_same_raw_binder_kind_does_not_grant_standalone_hol_provenance :
  B.fixture_kind 0 = B.fixture_kind 4 /\
  B.FixtureHolBound tt 0 4 3 0 4 4 (B.fixture_row 4) B.fixture_prefix B.fixture_hol 4 0 8 /\
  ~ B.SuffixAt B.fixture_prefix B.fixture_hol 0 0.
Proof.
  split; [reflexivity|]. split.
  - exact B.the_generated_unary_fixture_is_bound_to_its_actual_callbacks_and_signature_row.
  - apply B.an_earlier_equal_variant_does_not_acquire_suffix_provenance. cbn. lia.
Qed.

End RewriteSourceBoundTyping.
