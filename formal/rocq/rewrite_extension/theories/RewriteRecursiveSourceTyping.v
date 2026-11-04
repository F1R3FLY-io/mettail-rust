From Stdlib Require Import List Bool PeanoNat Lia Strings.String Wf_nat.
From IntegratedRewrite Require Import RewriteFieldLeafTyping RewriteExpectedSourceTyping
  RewriteRuleContextBoundary RewriteInstalledValueAdoption.
Import ListNotations.
Module Typing := RewriteOperatorValueTyping.RewriteOperatorValueTyping.
Module Native := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.
Module X := RewriteExpectedSourceTyping.RewriteExpectedSourceTyping.
Module Scope := RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.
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

Module Leaf := RewriteFieldLeafTyping.RewriteFieldLeafTyping.
Module H := RewriteConstructorArguments.H.
Module R := RewriteConstructorArguments.R.
Module Params := RewriteConstructorArguments.Params.
Module Types := RewriteConstructorArguments.Types.
Module Bytes := RewriteProducerBinding.B.
Module P := RewriteOperatorValueTyping.P.

Module Boundary := RewriteRuleContextBoundary.RewriteRuleContextBoundary.
Module Adoption := RewriteInstalledValueAdoption.RewriteInstalledValueAdoption.
Module EG := RewriteInstalledValueAdoption.EG.

Module RewriteRecursiveSourceTyping.
Import Args.

Section Source.
Context {Source Category Variant Entry Grammar Bindings Field : Type}.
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
Variable reconstruction_plan : Source -> Category -> Entry -> option R.ConstructorPlan.
Variable descriptors : Source -> list R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.
Variable installed_bindings : Source -> list H.ConstructorBinding.
Variable installed_signature : Source -> nat -> option E.AdmittedSignature.
Variable installed_sort : Source -> nat -> option (string * E.AdmittedSortShape).
Variable recorded_grammar_label : Source -> nat -> option string.
Variable parameter_store : Source -> Params.SourceStore.
Variable parameter_context : Source -> Category -> Entry -> nat.
Variable source_slots : Source -> Category -> Entry -> list Slot.
Variable source_slot_schema : Source -> Category -> Entry -> Slot -> Q.SchemaView.
Variable source_type : Source -> nat -> Types.SourceType.
Variable source_name : Source -> nat -> string.
Variable source_type_name : Source -> nat -> string.
Variable resolve_sort : Source -> string -> option nat.
Variable theory_binders : Source -> list TheoryBinderObservation.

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
Variable carrier_view : Source -> nat -> option Native.LiteralCarrier.


Definition sorts source := View.context_sorts (value_context source).
Definition installed_constructors source := View.context_constructors (value_context source).
Definition SelectedUnaryScope := @U.UnaryScopeAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort sorts Field reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible.

Definition SourceConstructor := @Args.ConstructorAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort sorts reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings installed_constructors
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders.

Context {State : Type}.
Variable authored : Source -> Category -> list Variant.
Variable initial : Source -> Category -> State.
Variable implicit_callback : Source -> Category -> State -> bool * State.
Variable variable_callback : Source -> Category -> State -> Variant * State.
Variable native_callback : Source -> Category -> list Variant -> State -> option Variant * State.
Variable hol_callback : Source -> Category -> State -> list Variant * State.
Variable raw_pair : Variant -> option (nat * nat).
Variable plain_field sequence_field : nat -> Field.
Variable raw_result : Source -> Category -> nat.
Variable declared_domains : Source -> list nat.
Variable admitted_domain : Source -> Category -> nat -> bool.

Definition SelectedHol := @B.BoundHolUnary Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature
  State Field authored initial implicit_callback variable_callback native_callback hol_callback raw_prefix_fields raw_pair
  plain_field sequence_field raw_result declared_domains admitted_domain.

Definition CanonicalHolPair source category variant :=
  exists domain_name body_name domain body,
    raw_scope_names variant = Some (domain_name, body_name) /\ body_name = category_name category /\
    grammar_category source domain_name = Some domain /\ grammar_category source body_name = Some body /\
    raw_pair variant = Some (domain, body).

Variable limits : O.ScopeLimits.
Variable maximum_depth : nat.
Variable ambient : list F.Binding.
Variable ambient_lookup : O.AmbientLookup.
Variable ambient_carriers : Source -> Scope.AmbientCarriers.

Definition ExpectedVariable := @X.VariableAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort sorts ambient_carriers.

Definition ExpectedScope := @X.UnaryScopeAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs sorts Field reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible.

Definition SourceLeaf := @Leaf.LeafAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort native_type boolean_atom_schema source_boolean reflected_boolean_text
  reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint reflected_fingerprint
  value_context installed_sort carrier_view limits maximum_depth ambient ambient_lookup.

Definition SourceArgument := @Args.SourceArgumentAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort sorts reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible
  source_type source_name source_type_name resolve_sort theory_binders.

Theorem source_argument_observations_transfer_only_at_their_actual_earlier_roots :
  forall source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain frames before after argument position value expected,
  SourceArgument source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient before argument position value expected ->
  (forall child_frames child child_value child_sort, child < parent ->
    before child_frames child child_value child_sort -> after child_frames child child_value child_sort) ->
  SourceArgument source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient after argument position value expected.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain frames before after argument position value expected Hargument Htransfer.
  destruct Hargument as
    [argument position original name ty type_name child_category child child_frames value expected
      Hleaf Htype Hname Hcategory Hsort Hcategory_sort Hdomain Hassociation Hoccurrence Hchild
    |argument position original name ty domain_type body_type child_category child child_frames value function_sort domain_sort body_sort
      Hleaf Htype Hfunction_sort Hdomain_sort Hbody_sort Hfunction Hdomain Hassociation Hoccurrence Hchild
    |argument position original binder body_name ty metadata domain_type body_type domain_name result_name
      descriptor actions schemas body_tag schema prefix_fields raw_domain arity body binders function_sort domain_sort body_sort
      extended body_value Hmetadata Hassociation Hposition Hscope Hbody].
  - pose proof Hoccurrence as Htarget.
    apply Fields.each_field_occurrence_retains_its_actual_backward_source_target in Htarget.
    destruct Htarget as [target [declaration [Hbefore Hrest]]].
    eapply required_child_argument; eauto.
  - pose proof Hoccurrence as Htarget.
    apply Fields.each_field_occurrence_retains_its_actual_backward_source_target in Htarget.
    destruct Htarget as [target [declaration [Hbefore Hrest]]].
    eapply stored_function_argument; eauto.
  - assert (Hbefore : body < parent).
    { destruct Hscope as [_ _ _ _ _ Hoccurrence].
      apply Fields.each_field_occurrence_retains_its_actual_backward_source_target in Hoccurrence.
      destruct Hoccurrence as [target [declaration [Hbefore Hrest]]]. exact Hbefore. }
    eapply unary_binder_argument; eauto.
Qed.

Theorem complete_constructor_observations_transfer_without_changing_any_field :
  forall source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields frames before after,
  SourceConstructor source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient before ->
  (forall child_frames child child_value child_sort, child < parent ->
    before child_frames child child_value child_sort -> after child_frames child child_value child_sort) ->
  SourceConstructor source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient after.
Proof.
  intros source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields frames before after Hconstructor Htransfer.
  destruct Hconstructor. constructor; try assumption.
  intros argument position value expected Hassociation Hvalue Hexpected.
  eapply source_argument_observations_transfer_only_at_their_actual_earlier_roots;
    [eapply constructor_every_occurrence0; eauto|exact Htransfer].
Qed.

Theorem actual_constructor_arguments_keep_their_order_for_any_node_contract :
  forall source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields frames interpret contract literals,
  SourceConstructor source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope child_frames ambient) value expected) ->
  Forall2 (T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient))
    arguments (H.semantic_domain binding).
Proof.
  intros source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields frames interpret contract literals Hconstructor Hrecursive.
  destruct Hconstructor as [Hbinding Hsignature Hnode Hindex Hrow Hheader Hparameters Hslots Hmetadata Hfields Hdecode Htypedfields
    Hvalues Hdomains Hoccurrences Hresult Hunique Hscope].
  destruct Hvalues as [[Hforward Hreverse] [Harguments [Hstored Hall]]].
  apply complete_indexed_typing_preserves_semantic_argument_order; [lia|].
  intros argument value expected Hvalue Hexpected.
  assert (Hbound : argument < List.length arguments).
  { apply nth_error_Some. rewrite Hvalue. discriminate. }
  destruct (nth_error leaves argument) as [leaf|] eqn:Hleaf.
  - destruct (Hforward argument leaf Hleaf) as [position Hassociation].
    eapply each_source_argument_derives_typing_from_its_actual_child_or_scope;
      [eapply Hoccurrences; eauto|exact Hrecursive].
  - apply nth_error_None in Hleaf. lia.
Qed.

Theorem the_exact_constructor_operator_types_the_complete_decoded_source_node :
  forall source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields frames interpret operator,
  SourceConstructor source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret ->
  View.context_operators (value_context source) operator = Some (P.ConstructorOperator (H.semantic_constructor binding)) ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) (Typing.OperatorNodeContract (value_context source))
      (View.literal_sorts (value_context source)) (O.lexical_scope child_frames ambient) value expected) ->
  T.RegisteredTyped (sorts source) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient)
    (F.Node operator arguments) (H.semantic_result binding) /\
  G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) =
    Some (G.typed_node typed_operator typed_fields).
Proof.
  intros source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields frames interpret operator Hconstructor Hoperator Hrecursive.
  assert (Harguments : Forall2 (T.RegisteredTyped (sorts source)
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope frames ambient)) arguments (H.semantic_domain binding)).
  { eapply actual_constructor_arguments_keep_their_order_for_any_node_contract; eauto. }
  destruct Hconstructor as [Hbinding Hsignature Hnode Hindex Hrow Hheader Hparameters Hslots Hmetadata Hfields Hdecode Htypedfields
    Hvalues Hdomains Hoccurrences Hresult Hunique Hscope].
  destruct Hbinding as [Hbound [Hcategory [sig [sort_name [shape [joined [production [recorded
    [Hsig [Hsort [Hjoin [Hproduction [Hrecorded [Hassembly [Hchecked [Hin Hview]]]]]]]]]]]]]]]].
  apply D.constructor_projection_is_exact in Hview; [|exact Hunique].
  destruct Hview as [Hcontract Hrest]. split; [|exact Hdecode].
  eapply T.RegisteredNode; [exact Hscope|exists D.Syntax; exact Hresult| | |exact Harguments].
  - clear -Harguments. induction Harguments; constructor; auto.
    eapply T.registered_typing_requires_known_result_sorts. exact H.
  - eapply Typing.operator_constructor; [exact Hoperator|].
    apply T.existing_constructor_projection_supplies_exact_node_contract; [exact Hunique|].
    split; [exact Hcontract|reflexivity].
Qed.

Inductive SourceValueAt source : list O.Frame -> nat -> F.Value -> nat -> Prop :=
| source_leaf : forall frames root value expected,
    SourceLeaf source frames root value expected ->
    SourceValueAt source frames root value expected
| source_constructor : forall ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields frames operator,
    SourceConstructor source ci ordinal ri category variant entry row projection binding parent canonical_source
      leaves slots arguments stored typed_operator typed_fields limits frames ambient (SourceValueAt source) ->
    View.context_operators (value_context source) operator = Some (P.ConstructorOperator (H.semantic_constructor binding)) ->
    SourceValueAt source frames parent (F.Node operator arguments) (H.semantic_result binding)
| source_hol : forall ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body binders function_sort domain_sort body_sort frames extended body_value,
    SelectedHol source ci ordinal ri category variant entry row prefix hol final pair_index selected_domain ->
    CanonicalHolPair source category variant ->
    SelectedUnaryScope source ci ordinal ri category variant entry row projection descriptor parent canonical_source
      domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
      function_sort domain_sort body_sort limits frames ambient extended ->
    SourceValueAt source extended body body_value body_sort ->
    SourceValueAt source frames parent (F.Bind binders body_value) function_sort
| source_expected_variable : forall ci ordinal ri category variant entry row projection root canonical_source
    variable reference expected frames,
    ExpectedVariable source ci ordinal ri category variant entry row projection root canonical_source
      variable reference expected limits maximum_depth frames ambient ambient_lookup ->
    SourceValueAt source frames root (F.Bound reference) expected
| source_expected_hol : forall ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body reference function_sort domain_sort body_sort frames extended body_value,
    SelectedHol source ci ordinal ri category variant entry row prefix hol final pair_index selected_domain ->
    CanonicalHolPair source category variant ->
    ExpectedScope source ci ordinal ri category variant entry row projection descriptor parent canonical_source
      domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
      function_sort domain_sort body_sort limits frames ambient extended ->
    SourceValueAt source extended body body_value body_sort ->
    SourceValueAt source frames parent (F.Bind [reference] body_value) function_sort.

Theorem recursive_source_observations_derive_registered_typing : forall source frames root value expected,
  SourceValueAt source frames root value expected ->
  T.RegisteredTyped (sorts source) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient) value expected.
Proof.
  intros source frames root. revert frames.
  induction root using lt_wf_ind. intros frames value expected Hsource.
  destruct Hsource as
    [frames root value expected Hleaf
    |ci ordinal ri category variant entry row projection binding root canonical_source
      leaves slots arguments stored typed_operator typed_fields frames operator Hconstructor Hoperator
    |ci ordinal ri category variant entry row projection descriptor root canonical_source
      prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
      domain arity body binders function_sort domain_sort body_sort frames extended body_value Hhol Hpair Hscope Hbody
    |ci ordinal ri category variant entry row projection root canonical_source variable reference expected frames Hvariable
    |ci ordinal ri category variant entry row projection descriptor root canonical_source
      prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
      domain arity body reference function_sort domain_sort body_sort frames extended body_value Hhol Hpair Hscope Hbody].
  - eapply Leaf.source_leaf_typing_follows_from_the_actual_producer. exact Hleaf.
  - eapply the_exact_constructor_operator_types_the_complete_decoded_source_node
      with (operator := operator) in Hconstructor; [exact (proj1 Hconstructor)|exact Hoperator|].
    intros child_frames child child_value child_sort Hbefore Hchild. eapply H; eauto.
  - eapply Args.the_actual_generated_hol_entry_derives_standalone_function_typing with
      (interpret := SourceValueAt source) (body_value := body_value)
      (contract := Typing.OperatorNodeContract (value_context source))
      (literals := View.literal_sorts (value_context source)) in Hscope;
      [|exact Hhol|exact Hpair| |exact Hbody].
    + destruct Hscope as (reference & Hbinders & Ha & Hp & Hf & Hd & Hb & Htyped).
      now rewrite Hbinders.
    + intros child_frames child child_value child_sort Hbefore Hchild. eapply H; eauto.
  - apply X.selected_source_variable_retains_its_root_binding_and_expected_sort with
      (contract := Typing.OperatorNodeContract (value_context source))
      (literals := View.literal_sorts (value_context source)) in Hvariable.
    exact (proj2 (proj2 Hvariable)).
  - eapply X.selected_source_scope_derives_typing_from_its_earlier_body with
      (interpret := SourceValueAt source) (body_value := body_value)
      (contract := Typing.OperatorNodeContract (value_context source))
      (literals := View.literal_sorts (value_context source)) in Hscope.
    + exact Hscope.
    + intros child_frames child child_value child_sort Hbefore Hchild. eapply H; eauto.
    + exact Hbody.
Qed.

Theorem recursive_source_observations_retain_an_actual_canonical_root : forall source frames root value expected,
  SourceValueAt source frames root value expected ->
  exists target, nth_error (nodes source) root = Some target.
Proof.
  intros source frames root value expected Hsource. destruct Hsource.
  - apply Leaf.a_source_leaf_retains_its_actual_root_and_nominal_sort in H.
    destruct H as [target [Hroot _]]. eauto.
  - destruct H. eauto.
  - destruct H1 as [_ _ _ _ _ [[Hselected _ _ _] _]].
    destruct Hselected. eauto.
  - destruct H as [_ _ _ _ _ _ _ [[Hroot]]]. eauto.
  - apply X.selected_scope_uses_its_actual_earlier_body in H1.
    destruct H1 as [Hroot _]. eauto.
Qed.

Theorem an_exact_matched_occurrence_derives_its_source_type_and_dependency_contract :
  forall (Key Declaration ObjectDeclaration : Type)
    declarations declaration_name declaration_identity declaration_sort declaration_role declaration_variable_role
    lexical_declarations object_binding physical_category declaration_frames position declaration
    compare_key canonical_class_key graph_head concrete source frames root canonical_source
    signature_row projection typed assigned (invocation : Boundary.MatchReadbackInvocation EG.EGraph)
    theory rule row image_row rows image_rows image_variables roots chunks emitted classes binder_roster observe value,
  @Boundary.CompiledDeclarationAt Source Declaration ObjectDeclaration
    declarations declaration_name declaration_identity declaration_sort declaration_role declaration_variable_role
    lexical_declarations object_binding declaration_frames
    source (S.rule_arena rule) position declaration row ->
  nth_error rows position = Some row ->
  Boundary.ImageContextAt (S.rule_arena rule) rows image_rows image_variables ->
  nth_error image_rows position = Some image_row ->
  ambient = @Boundary.source_ambient_bindings Source ObjectDeclaration lexical_declarations object_binding source ->
  ambient_carriers source = @Boundary.source_carriers Source ObjectDeclaration
    lexical_declarations object_binding physical_category source ->
  Boundary.RuleAssignmentAt (View.context_owner (value_context source))
    (Boundary.invocation_owner _ invocation) theory (Boundary.invocation_reference _ invocation)
    rule row (Boundary.invocation_lookup _ invocation) assigned ->
  Boundary.invocation_selected_occurrence _ invocation (Boundary.row_slot row) = Some root ->
  @Adoption.StructuralAdoptionAt S.SourceOwner Grammar Bindings Key
    compare_key canonical_class_key graph_head concrete
    (Boundary.invocation_owner _ invocation) (View.context_owner (value_context source))
    (context source) (context source) (nodes source) (codecs source) (category_sort source) (sorts source)
    limits frames ambient binder_roster roots chunks emitted (Boundary.invocation_graph _ invocation) classes
    root canonical_source signature_row projection typed assigned ->
  SourceValueAt source frames root value (T.entry_sort (Boundary.row_context image_row)) ->
  T.check_dependency_bound observe (Boundary.row_context image_row) value = true ->
  exists machine,
    Boundary.invocation_selected_occurrence _ invocation (Boundary.row_slot row) = Some root /\
    Boundary.invocation_lookup _ invocation (Boundary.row_slot row) = Some assigned /\
    nth_error roots root = Some machine /\ nth_error classes machine = Some assigned /\
    T.RegisteredTyped (sorts source) (Typing.OperatorNodeContract (value_context source))
      (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient)
      value (declaration_sort source declaration) /\
    T.DependenciesAllowed observe
      (@Boundary.declaration_context Source Declaration ObjectDeclaration
        declaration_name declaration_identity declaration_sort declaration_role
        lexical_declarations object_binding declaration_frames source declaration) value.
Proof.
  intros Key Declaration ObjectDeclaration declarations declaration_name declaration_identity
    declaration_sort declaration_role declaration_variable_role lexical_declarations object_binding
    physical_category declaration_frames position declaration compare_key canonical_class_key graph_head
    concrete source frames root canonical_source signature_row projection typed assigned invocation theory rule
    row image_row rows image_rows image_variables roots chunks emitted classes binder_roster observe value
    Hcompiled Hrow Himage Himage_row Hambient Hcarriers Hassignment Hselected Hadoption Hsource Hcheck.
  destruct Himage as [Hrows Himage_variables].
  assert (image_row = row) by congruence. subst image_row.
  destruct Hassignment as [Howner Htheory Hrule Hvariable Hsort Hlookup].
  destruct Hcompiled as [Hdeclaration Hposition Hslot Hcompiled_variable Hcontext Hcompiled_slot].
  apply Adoption.adoption_composes_source_machine_and_class_coordinates in Hadoption.
  destruct Hadoption as [machine [Hroot Hclass]].
  exists machine. split; [exact Hselected|]. split; [exact Hlookup|].
  split; [exact Hroot|]. split; [exact Hclass|]. split.
  - rewrite Hcontext in Hsource. cbn in Hsource.
    eapply recursive_source_observations_derive_registered_typing. exact Hsource.
  - rewrite Hcontext in Hcheck. now apply T.dependency_allowance_check_is_exact.
Qed.

Theorem missing_roots_cannot_supply_recursive_source_values : forall source frames root value expected,
  nth_error (nodes source) root = None -> ~ SourceValueAt source frames root value expected.
Proof.
  intros source frames root value expected Hmissing Hsource.
  destruct (recursive_source_observations_retain_an_actual_canonical_root _ _ _ _ _ Hsource)
    as [target Htarget]. congruence.
Qed.

Theorem recursive_constructor_values_require_the_exact_constructor_operator :
  forall source frames root operator arguments expected,
  SourceValueAt source frames root (F.Node operator arguments) expected ->
  exists constructor, View.context_operators (value_context source) operator = Some (P.ConstructorOperator constructor).
Proof.
  intros source frames root operator arguments expected Hsource. inversion Hsource; subst.
  - inversion H.
  - eauto.
Qed.

Theorem unknown_operator_ids_cannot_label_recursive_constructor_values :
  forall source frames root operator arguments expected,
  View.context_operators (value_context source) operator = None ->
  ~ SourceValueAt source frames root (F.Node operator arguments) expected.
Proof.
  intros source frames root operator arguments expected Hunknown Hsource.
  apply recursive_constructor_values_require_the_exact_constructor_operator in Hsource.
  destruct Hsource as [constructor Hoperator]. congruence.
Qed.

Theorem product_operator_ids_cannot_label_recursive_constructor_values :
  forall source frames root operator arguments expected product,
  View.context_operators (value_context source) operator = Some (P.ProductOperator product) ->
  ~ SourceValueAt source frames root (F.Node operator arguments) expected.
Proof.
  intros source frames root operator arguments expected product Hproduct Hsource.
  apply recursive_constructor_values_require_the_exact_constructor_operator in Hsource.
  destruct Hsource as [constructor Hoperator]. congruence.
Qed.

Theorem recursively_observed_hol_application_reuses_existing_substitution :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body selected function_sort domain_sort body_sort frames extended
    body_value observe argument argument_object body_object,
  SelectedHol source ci ordinal ri category variant entry row prefix hol final pair_index selected_domain ->
  CanonicalHolPair source category variant ->
  SelectedUnaryScope source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body [selected]
    function_sort domain_sort body_sort limits frames ambient extended ->
  SourceValueAt source extended body body_value body_sort ->
  T.RegisteredTyped (sorts source) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient) argument domain_sort ->
  T.ReplacementRostersFit argument (O.lexical_scope frames ambient) body_value ->
  T.encode_unary observe (T.unary_frames (rev (O.lexical_scope frames ambient))) argument = Some argument_object ->
  T.encode_unary observe (T.unary_frames (selected :: rev (O.lexical_scope frames ambient))) body_value = Some body_object ->
  T.RegisteredTyped (sorts source) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient)
    (T.replace_lexical selected argument body_value) body_sort /\
  T.encode_unary observe (T.unary_frames (rev (O.lexical_scope frames ambient)))
    (T.replace_lexical selected argument body_value) = Some (DeBruijnSubstTRS.odbeta argument_object body_object).
Proof.
  intros source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body selected function_sort domain_sort body_sort frames extended
    body_value observe argument argument_object body_object Hhol Hpair Hscope Hbody Hargument Hfits Harg_encoding Hbody_encoding.
  eapply Args.source_derived_hol_application_reuses_existing_capture_avoiding_substitution
    with (interpret := SourceValueAt source); eauto.
  intros child_frames child value expected Hbefore Hsource.
  eapply recursive_source_observations_derive_registered_typing. exact Hsource.
Qed.

End Source.

Module Product := RewriteProductOccurrence.RewriteProductOccurrence.
Module Bridge := RewriteConstructorArguments.Bridge.
Import Native.

Definition recursive_fixture_operators boolean operator :=
  if Nat.eqb operator 61 then Some (P.LiteralOperator 10 (S.BooleanLiteral boolean))
  else if Nat.eqb operator 99 then Some (P.ConstructorOperator 99) else None.

Definition recursive_fixture_context boolean := View.Build_SourceContext native_fixture_owner composed_sorts
  [(99, ([20; 30], 10))] (recursive_fixture_operators boolean) (NativeAdmission native_fixture_carrier).

Definition FixtureValueAt boolean source_nodes := @SourceValueAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => source_nodes) (fun _ => native_fixture_codecs)
  composed_category_sort composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true)
  (fun _ => [B.fixture_installed_binding])
  (fun _ constructor => if Nat.eqb constructor 99 then Some B.fixture_installed_signature else None)
  (fun _ => native_fixture_installed_sort)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => composed_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then composed_slots else [])
  composed_slot_schema composed_source_type composed_source_name composed_type_name composed_resolve_sort (fun _ => [composed_binder_metadata])
  (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some boolean else None)
  (fun _ root => if Nat.eqb root 1 then Some (boolean_reflected_label boolean) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => recursive_fixture_context boolean)
  (fun _ tag => if Nat.eqb tag 0 then Some BooleanCarrier else None)
  nat (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (B.fixture_hol, S state))
  B.fixture_pair B.fixture_plain B.fixture_sequence
  (fun _ _ => 7) (fun _ => [8]) (fun _ _ domain => Nat.eqb domain 8)
  (O.scope_limits 8 8) 8 [] (fun _ => None) (fun _ => []).

Lemma the_extended_fixture_retains_its_original_native_admission : forall boolean,
  Product.TargetBooleanAt boolean (recursive_fixture_context boolean) tt 0 3 2 0 3 3
    (B.fixture_row 3) (U.fixture_projection 3) 1 (2, native_fixture_node boolean)
    0 (boolean_index boolean) boolean (RewriteNativeLiteralTyping.N.encode_boolean boolean) native_fixture_owner 61 10.
Proof.
  intros boolean. apply Product.existing_boolean_observations_transfer_to_an_exact_target_context; try reflexivity.
  - split; cbn; repeat constructor; cbn; intuition discriminate.
Qed.

Lemma native_fixture_children_enter_the_recursive_source_closure : forall boolean frames root value expected,
  NativeFixtureInterpretation boolean frames root value expected ->
  FixtureValueAt boolean (native_fixture_nodes boolean) tt frames root value expected.
Proof.
  intros boolean frames root value expected Hinterpretation. destruct Hinterpretation.
  - eapply source_leaf. eapply Leaf.variable_leaf. exact H.
  - eapply source_leaf. eapply Leaf.boolean_leaf.
    + exact (the_extended_fixture_retains_its_original_native_admission boolean).
    + exact H0.
Qed.

Example both_boolean_constructors_enter_the_recursive_source_closure : forall boolean,
  FixtureValueAt boolean (native_fixture_nodes boolean) tt composed_frames 2
    (F.Node 99 native_fixture_values) 10.
Proof.
  intros boolean. eapply source_constructor with (binding := B.fixture_installed_binding); [|reflexivity].
  eapply complete_constructor_observations_transfer_without_changing_any_field.
  - exact (the_complete_constructor_accepts_both_native_boolean_bodies boolean).
  - intros child_frames child value expected Hbefore Hchild.
    eapply native_fixture_children_enter_the_recursive_source_closure. exact Hchild.
Qed.

Example both_complete_native_constructors_derive_typing_without_a_child_oracle : forall boolean,
  T.RegisteredTyped composed_sorts (Typing.OperatorNodeContract (recursive_fixture_context boolean))
    (View.literal_sorts (recursive_fixture_context boolean)) (O.lexical_scope composed_frames [])
    (F.Node 99 native_fixture_values) 10.
Proof.
  intros boolean.
  pose proof (both_boolean_constructors_enter_the_recursive_source_closure boolean) as Hsource.
  apply recursive_source_observations_derive_registered_typing in Hsource. exact Hsource.
Qed.

Example the_genuine_hol_source_enters_the_same_recursive_closure :
  FixtureValueAt false composed_nodes tt composed_frames 3
    (F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10))) 30.
Proof.
  eapply source_hol.
  - exact composed_hol_entry_retains_its_actual_callback_provenance.
  - exists "Name"%string, "Proc"%string, 8, 7. repeat split; reflexivity.
  - exact (composed_hol_scope_retains_its_empty_prefix_and_actual_proc_body native_fixture_codecs).
  - eapply source_leaf. eapply Leaf.variable_leaf.
    exact (composed_proc_variable_uses_the_outer_proc_under_the_local_name_binder native_fixture_codecs).
Qed.

Example the_genuine_hol_result_retains_its_function_sort_and_body_category :
  T.RegisteredTyped composed_sorts (Typing.OperatorNodeContract (recursive_fixture_context false))
    (View.literal_sorts (recursive_fixture_context false)) (O.lexical_scope composed_frames [])
    (F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10))) 30 /\
  composed_category_sort tt (C.core_category (C.node_op composed_hol_node)) = Some 10 /\ 30 <> 10.
Proof.
  split.
  - pose proof the_genuine_hol_source_enters_the_same_recursive_closure as Hsource.
    apply recursive_source_observations_derive_registered_typing in Hsource. exact Hsource.
  - split; [reflexivity|discriminate].
Qed.

Example a_missing_native_root_cannot_be_replaced_by_a_typed_value : forall boolean frames value expected,
  ~ FixtureValueAt boolean (native_fixture_nodes boolean) tt frames 3 value expected.
Proof. intros. eapply missing_roots_cannot_supply_recursive_source_values. reflexivity. Qed.

Example the_literal_operator_cannot_label_the_ordinary_constructor : forall boolean arguments,
  ~ FixtureValueAt boolean (native_fixture_nodes boolean) tt composed_frames 2 (F.Node 61 arguments) 10.
Proof.
  intros boolean arguments Hsource.
  apply recursive_constructor_values_require_the_exact_constructor_operator in Hsource.
  destruct Hsource as [constructor Hoperator]. discriminate Hoperator.
Qed.

End RewriteRecursiveSourceTyping.
