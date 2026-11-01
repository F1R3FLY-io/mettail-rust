From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteProductOccurrence.
Import ListNotations.
Module Product := RewriteProductOccurrence.RewriteProductOccurrence.
Module View := RewriteProductOccurrence.View.
Module P := RewriteProductOccurrence.P.
Module S := P.S.
Module K := P.K.
Module T := RewriteProductOccurrence.T.
Module F := RewriteProductOccurrence.F.
Module D := RewriteProductOccurrence.D.
Module Native := RewriteProductOccurrence.Native.

Module RewriteOperatorValueTyping.

Definition runtime_collection_kind kind :=
  match kind with
  | D.ListKind => K.AdmissionList
  | D.BagKind => K.AdmissionBag
  | D.SetKind => K.AdmissionSet
  | D.MapKind => K.AdmissionMap
  | D.PathMapKind => K.AdmissionPathMap
  end.

Definition KeyedElement sorts key element := exists value,
  D.lookup element sorts = Some (D.Product [key; value]).

Definition KeyRequirement sorts kind key element :=
  match kind, key with
  | D.MapKind, Some key | D.PathMapKind, Some key => KeyedElement sorts key element
  | D.MapKind, None | D.PathMapKind, None => False
  | _, None => True
  | _, Some _ => False
  end.

Definition PathMapArguments mode key pair arguments :=
  match K.runtime_pathmap_child_contract mode key pair with
  | K.RuntimePathMapFixed expected => arguments = expected
  | K.RuntimePathMapHomogeneous element => Forall (eq element) arguments
  | K.RuntimePathMapRemainderOnly => False
  end.

Record CollectionArguments context sort element kind mode arguments : Prop := {
  collection_descriptor : exists declared key,
    D.lookup sort (View.context_sorts context) = Some (D.Collection declared key element) /\
    runtime_collection_kind declared = kind /\
    KeyRequirement (View.context_sorts context) declared key element /\
    match declared, key with
    | D.PathMapKind, Some key => PathMapArguments mode key element arguments
    | D.PathMapKind, None => False
    | _, _ => mode = None /\ Forall (eq element) arguments
    end
}.

Inductive OperatorNodeContract context : T.NodeContract :=
| operator_constructor : forall operator constructor arguments result,
    View.context_operators context operator = Some (P.ConstructorOperator constructor) ->
    D.constructor_view (View.context_constructors context) constructor (length arguments) (Some result) = Some (arguments, result) ->
    OperatorNodeContract context operator arguments result
| operator_product : forall operator sort factors,
    View.context_operators context operator = Some (P.ProductOperator sort) ->
    D.product_view (View.context_sorts context) sort (length factors) = Some factors ->
    OperatorNodeContract context operator factors sort
| operator_collection : forall operator sort element kind mode arguments,
    View.context_operators context operator = Some (P.CollectionOperator sort element kind) ->
    CollectionArguments context sort element kind mode arguments ->
    OperatorNodeContract context operator arguments sort.

Theorem operator_contract_refuses_unknown_operator_ids : forall context operator arguments result,
  View.context_operators context operator = None -> ~ OperatorNodeContract context operator arguments result.
Proof. intros context operator arguments result Hmissing Hcontract. inversion Hcontract; congruence. Qed.

Theorem operator_contract_does_not_reclassify_literal_atoms_as_nodes : forall context operator sort literal arguments result,
  View.context_operators context operator = Some (P.LiteralOperator sort literal) ->
  ~ OperatorNodeContract context operator arguments result.
Proof. intros context operator sort literal arguments result Hliteral Hcontract. inversion Hcontract; congruence. Qed.

Theorem product_contract_preserves_the_exact_result_and_factors : forall context operator sort arguments result,
  View.context_operators context operator = Some (P.ProductOperator sort) ->
  OperatorNodeContract context operator arguments result ->
  result = sort /\ D.product_view (View.context_sorts context) sort (length arguments) = Some arguments.
Proof.
  intros context operator sort arguments result Hoperator Hcontract. inversion Hcontract; subst; try congruence.
  match goal with H : View.context_operators context operator = Some (P.ProductOperator _) |- _ =>
    rewrite Hoperator in H; injection H as <- end. auto.
Qed.

Theorem neutral_pathmap_contracts_have_no_payload_arguments : forall key pair arguments,
  PathMapArguments (Some K.RuntimePathMapNeutral) key pair arguments -> arguments = [].
Proof. intros. exact H. Qed.

Theorem absent_pathmap_modes_cannot_supply_completed_payload_typing : forall key pair arguments,
  ~ PathMapArguments None key pair arguments.
Proof. intros key pair arguments H. exact H. Qed.

Theorem set_and_map_pathmap_contracts_retain_their_distinct_element_sorts : forall key pair arguments,
  (PathMapArguments (Some K.RuntimePathMapSet) key pair arguments <-> Forall (eq key) arguments) /\
  (PathMapArguments (Some K.RuntimePathMapMap) key pair arguments <-> Forall (eq pair) arguments).
Proof. intros. split; reflexivity. Qed.

Theorem keyed_collection_elements_remain_binary_products : forall sorts key element,
  KeyedElement sorts key element -> exists value,
    D.lookup element sorts = Some (D.Product [key; value]).
Proof. intros. exact H. Qed.

Inductive LabelTransport context : F.Value -> F.Value -> Prop :=
| transport_atom : forall literal, LabelTransport context (F.Atom literal) (F.Atom literal)
| transport_bound : forall reference, LabelTransport context (F.Bound reference) (F.Bound reference)
| transport_node : forall constructor operator before after,
    View.context_operators context operator = Some (P.ConstructorOperator constructor) ->
    Forall2 (LabelTransport context) before after ->
    LabelTransport context (F.Node constructor before) (F.Node operator after)
| transport_bind : forall binders before after,
    LabelTransport context before after ->
    LabelTransport context (F.Bind binders before) (F.Bind binders after).

Theorem constructor_label_transport_retains_the_exact_selected_operator :
  forall context constructor before operator after,
  LabelTransport context (F.Node constructor before) (F.Node operator after) ->
  View.context_operators context operator = Some (P.ConstructorOperator constructor) /\
  Forall2 (LabelTransport context) before after.
Proof. intros. inversion H; subst. auto. Qed.

Theorem a_mismatched_constructor_lookup_refuses_label_transport :
  forall context constructor before operator after observed,
  View.context_operators context operator = Some observed -> observed <> P.ConstructorOperator constructor ->
  ~ LabelTransport context (F.Node constructor before) (F.Node operator after).
Proof. intros context constructor before operator after observed Hlookup Hwrong Htransport.
  apply constructor_label_transport_retains_the_exact_selected_operator in Htransport. destruct Htransport. congruence. Qed.

Lemma related_child_rosters_preserve_dependencies : forall context observe before after,
  Forall (fun value => forall translated, LabelTransport context value translated ->
    T.dependencies observe value = T.dependencies observe translated) before ->
  Forall2 (LabelTransport context) before after ->
  map (T.dependencies observe) before = map (T.dependencies observe) after.
Proof.
  intros context observe before after Hall Htransport. induction Htransport.
  - reflexivity.
  - inversion Hall; subst. simpl. f_equal; auto.
Qed.

Theorem constructor_label_transport_preserves_complete_dependency_support : forall context observe before after,
  LabelTransport context before after -> T.dependencies observe before = T.dependencies observe after.
Proof.
  intros context observe before.
  induction before as [literal|reference|constructor children IH|binders body IH] using T.Value_deep_induction;
    intros after Htransport; inversion Htransport; subst; simpl; try reflexivity.
  - f_equal. eapply related_child_rosters_preserve_dependencies; eauto.
  - match goal with Hbody : LabelTransport context body _ |- _ => now rewrite (IH _ Hbody) end.
Qed.

Lemma transport_ordered_typed_children : forall context literals scope before arguments after,
  Forall (fun value => forall translated sort,
    T.RegisteredTyped (View.context_sorts context) (View.node_contract context) literals scope value sort ->
    LabelTransport context value translated ->
    T.RegisteredTyped (View.context_sorts context) (OperatorNodeContract context) literals scope translated sort) before ->
  Forall2 (T.RegisteredTyped (View.context_sorts context) (View.node_contract context) literals scope) before arguments ->
  Forall2 (LabelTransport context) before after ->
  Forall2 (T.RegisteredTyped (View.context_sorts context) (OperatorNodeContract context) literals scope) after arguments.
Proof.
  intros context literals scope before arguments after Hall Htyped.
  revert after Hall. induction Htyped; intros after Hall Htransport; inversion Htransport; subst.
  - constructor.
  - inversion Hall; subst. constructor; eauto.
Qed.

Theorem legacy_constructor_typing_transports_to_exact_operator_labels :
  forall context literals before scope sort after,
  View.CheckedRegistry context ->
  T.RegisteredTyped (View.context_sorts context) (View.node_contract context) literals scope before sort ->
  LabelTransport context before after ->
  T.RegisteredTyped (View.context_sorts context) (OperatorNodeContract context) literals scope after sort.
Proof.
  intros context literals before.
  induction before as [literal|reference|constructor children IH|binders body IH] using T.Value_deep_induction;
    intros scope sort after Hregistry Htyped Htransport; inversion Htyped; subst; inversion Htransport; subst.
  - apply T.RegisteredAtom; assumption.
  - apply T.RegisteredBound; assumption.
  - eapply T.RegisteredNode; try eassumption.
    + eapply operator_constructor; [eassumption|].
      apply T.existing_constructor_projection_supplies_exact_node_contract; [exact (proj2 Hregistry)|].
      split; [assumption|reflexivity].
    + eapply transport_ordered_typed_children; [|eassumption|eassumption].
      apply Forall_forall. intros child Hin translated child_sort Hchild Htranslated.
      eapply (proj1 (Forall_forall _ _) IH child Hin); eauto.
  - eapply T.RegisteredBind with (domain := F.binder_category reference) (codomain := codomain);
      try eassumption; [reflexivity|]. eapply IH; eauto.
Qed.

Inductive SourceLabels context environment : S.Value -> F.Value -> Prop :=
| source_labels_slot : forall slot next value,
    K.lookup_scoped slot environment = Some next -> SourceLabels context environment next value ->
    SourceLabels context environment (K.LogicVariable slot) value
| source_labels_constructor : forall operator constructor arguments values,
    View.context_operators context operator = Some (P.ConstructorOperator constructor) ->
    Forall2 (SourceLabels context environment) arguments values ->
    SourceLabels context environment (K.LogicApplication operator arguments) (F.Node operator values)
| source_labels_literal : forall operator sort payload,
    View.context_operators context operator = Some (P.LiteralOperator sort payload) ->
    SourceLabels context environment (K.LogicApplication operator []) (F.Atom operator).

Theorem legacy_source_views_supply_the_exact_recursive_operator_choices : forall context environment,
  (forall source before sort, View.ValueView context environment source before sort ->
    exists after, SourceLabels context environment source after /\ LabelTransport context before after) /\
  (forall sources before sorts, View.ArgumentViews context environment sources before sorts ->
    exists after, Forall2 (SourceLabels context environment) sources after /\
      Forall2 (LabelTransport context) before after).
Proof.
  intros context environment. apply View.ValueView_mutual.
  - intros slot next before sort Hlookup Hview [after [Hsource Htransport]].
    exists after. split; [eapply source_labels_slot; eauto|exact Htransport].
  - intros operator constructor arguments before domains result Hoperator Hdescriptor Hresult Hdomains Hviews
      [after [Hsource Htransport]].
    exists (F.Node operator after). split; [eapply source_labels_constructor|eapply transport_node]; eauto.
  - intros operator sort payload Hoperator Hsort Hadmission.
    exists (F.Atom operator). split; [eapply source_labels_literal; eauto|constructor].
  - exists []. split; constructor.
  - intros source before sort sources befores sorts Hview [after [Hsource Htransport]] Hviews [afters [Hsources Htransports]].
    exists (after :: afters). split; constructor; assumption.
Qed.

Theorem source_guided_transport_cannot_choose_a_different_operator_alias :
  forall context environment operator arguments label values,
  SourceLabels context environment (K.LogicApplication operator arguments) (F.Node label values) ->
  label = operator /\ Forall2 (SourceLabels context environment) arguments values.
Proof. intros. inversion H; subst. auto. Qed.

Theorem source_guided_literal_transport_keeps_the_exact_atom_identity :
  forall context environment operator arguments literal,
  SourceLabels context environment (K.LogicApplication operator arguments) (F.Atom literal) ->
  literal = operator /\ arguments = [].
Proof. intros. inversion H; subst. auto. Qed.

Theorem registered_child_typing_supplies_every_registered_factor_sort :
  forall sorts contract literals scope values factors,
  Forall2 (T.RegisteredTyped sorts contract literals scope) values factors ->
  Forall (T.RegisteredSort sorts) factors.
Proof.
  intros sorts contract literals scope values factors Htyped. induction Htyped; constructor; auto.
  eapply T.registered_typing_requires_known_result_sorts; eauto.
Qed.

Theorem registered_products_reuse_the_existing_node_typing_rule :
  forall context literals scope operator sort factors values,
  View.CheckedRegistry context -> NoDup (map F.binder_identity scope) ->
  View.context_operators context operator = Some (P.ProductOperator sort) ->
  D.product_view (View.context_sorts context) sort (length values) = Some factors ->
  Forall2 (T.RegisteredTyped (View.context_sorts context) (OperatorNodeContract context) literals scope) values factors ->
  T.RegisteredTyped (View.context_sorts context) (OperatorNodeContract context) literals scope (F.Node operator values) sort.
Proof.
  intros context literals scope operator sort factors values Hregistry Hscope Hoperator Hdescriptor Hchildren.
  pose proof (proj1 (D.product_projection_is_exact _ _ _ _ (proj1 Hregistry)) Hdescriptor) as [Hrow Hlength].
  eapply T.RegisteredNode with (arguments := factors).
  - exact Hscope.
  - exists (D.Product factors). apply D.registered_lookup_is_exact; [exact (proj1 Hregistry)|exact Hrow].
  - eapply registered_child_typing_supplies_every_registered_factor_sort; eauto.
  - eapply operator_product; [exact Hoperator|]. rewrite <- Hlength. exact Hdescriptor.
  - exact Hchildren.
Qed.

Theorem checked_product_occurrences_supply_registered_aggregate_typing :
  forall context owner graph graph_head environment output symbol operator classes arguments before sort factors scope after,
  Product.ProductAt context owner graph graph_head environment output symbol operator classes arguments before sort factors ->
  NoDup (map F.binder_identity scope) -> Forall2 (LabelTransport context) before after ->
  T.RegisteredTyped (View.context_sorts context) (OperatorNodeContract context) (View.literal_sorts context)
    scope (F.Node operator after) sort.
Proof.
  intros context owner graph graph_head environment output symbol operator classes arguments before sort factors scope after
    Hproduct Hscope Htransport.
  pose proof (Product.a_product_occurrence_derives_each_registered_factor_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct Hscope) as Hbefore.
  pose proof (Product.a_product_occurrence_preserves_all_four_ordered_rosters _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct)
    as [_ [Harguments Hfactors]].
  assert (Hregistry : View.CheckedRegistry context) by (destruct Hproduct; assumption).
  assert (Hoperator : View.context_operators context operator = Some (P.ProductOperator sort)) by (destruct Hproduct; assumption).
  assert (Hdescriptor : D.product_view (View.context_sorts context) sort (length arguments) = Some factors)
    by (destruct Hproduct; assumption).
  eapply registered_products_reuse_the_existing_node_typing_rule; try eassumption.
  - apply Forall2_length in Htransport. rewrite <- Htransport, <- Harguments. exact Hdescriptor.
  - eapply transport_ordered_typed_children; [|exact Hbefore|exact Htransport].
    apply Forall_forall. intros child Hin translated child_sort Hchild Htranslated.
    eapply legacy_constructor_typing_transports_to_exact_operator_labels; eauto.
Qed.

Theorem source_guided_product_occurrences_supply_registered_aggregate_typing :
  forall context owner graph graph_head environment output symbol operator classes arguments before sort factors scope observe,
  Product.ProductAt context owner graph graph_head environment output symbol operator classes arguments before sort factors ->
  NoDup (map F.binder_identity scope) -> exists after,
    Forall2 (SourceLabels context environment) arguments after /\
    Forall2 (LabelTransport context) before after /\
    T.RegisteredTyped (View.context_sorts context) (OperatorNodeContract context) (View.literal_sorts context)
      scope (F.Node operator after) sort /\
    Product.product_support observe before = Product.product_support observe after.
Proof.
  intros context owner graph graph_head environment output symbol operator classes arguments before sort factors scope observe Hproduct Hscope.
  pose proof (Product.product_argument_views _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct) as Hviews.
  destruct (proj2 (legacy_source_views_supply_the_exact_recursive_operator_choices context environment) _ _ _ Hviews)
    as [after [Hlabels Htransport]].
  exists after. split; [exact Hlabels|]. split; [exact Htransport|]. split.
  - eapply checked_product_occurrences_supply_registered_aggregate_typing; eauto.
  - unfold Product.product_support. f_equal. eapply related_child_rosters_preserve_dependencies; [|exact Htransport].
    apply Forall_forall. intros. eapply constructor_label_transport_preserves_complete_dependency_support; eauto.
Qed.

Example both_native_unary_products_have_registered_aggregate_types : forall (value : bool) scope,
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (View.context_sorts Product.product_fixture_context)
    (OperatorNodeContract Product.product_fixture_context) (View.literal_sorts Product.product_fixture_context)
    scope (F.Node 63 [F.Atom (if value then 61 else 62)]) 31.
Proof.
  intros value scope Hscope. eapply checked_product_occurrences_supply_registered_aggregate_typing.
  - exact (Product.unary_product_occurrences_use_both_actual_native_values value []).
  - exact Hscope.
  - repeat constructor.
Qed.

Example the_native_triple_has_its_registered_aggregate_type : forall scope,
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (View.context_sorts Product.product_fixture_context)
    (OperatorNodeContract Product.product_fixture_context) (View.literal_sorts Product.product_fixture_context)
    scope (F.Node 64 [F.Atom 61; F.Atom 62; F.Atom 61]) 32.
Proof.
  intros scope Hscope. eapply checked_product_occurrences_supply_registered_aggregate_typing.
  - exact (Product.the_three_factor_product_retains_values_order_and_repetition []).
  - exact Hscope.
  - repeat constructor.
Qed.

Definition nested_fixture_context := View.Build_SourceContext Native.native_fixture_owner
  (Product.product_fixture_sorts ++ [(33, D.Product [31; 32])])
  [(99, ([20; 30], 10))]
  (fun operator => if Nat.eqb operator 65 then Some (P.ProductOperator 33)
    else Product.product_fixture_operators operator)
  (Native.NativeAdmission Native.native_fixture_carrier).

Lemma nested_fixture_registry_is_unique : View.CheckedRegistry nested_fixture_context.
Proof. split; cbn; repeat constructor; cbn; intuition discriminate. Qed.

Theorem nested_fixture_literals_reuse_the_actual_native_source : forall (value : bool) environment,
  View.SourceValueView nested_fixture_context Native.native_fixture_owner environment
    (K.LogicApplication (if value then 61 else 62) []) (F.Atom (if value then 61 else 62)) 10.
Proof.
  intros value environment.
  assert (Hliteral : Product.TargetBooleanAt value nested_fixture_context tt 0 3 2 0 3 3
    (Product.NB.fixture_row 3) (Product.NU.fixture_projection 3)
    1 (2, Native.native_fixture_node value) 0 (Native.boolean_index value) value
    (Product.Reflect.encode_boolean value) Native.native_fixture_owner (if value then 61 else 62) 10).
  { apply Product.existing_boolean_observations_transfer_to_an_exact_target_context.
    - reflexivity.
    - apply nested_fixture_registry_is_unique.
    - reflexivity.
    - reflexivity.
    - destruct value; reflexivity. }
  apply Native.the_source_boolean_derives_its_owner_bound_literal_view with (environment := environment) in Hliteral.
  exact Hliteral.
Qed.

Lemma nested_fixture_literals_have_registered_operator_types : forall (value : bool) scope,
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (View.context_sorts nested_fixture_context) (OperatorNodeContract nested_fixture_context)
    (View.literal_sorts nested_fixture_context) scope (F.Atom (if value then 61 else 62)) 10.
Proof.
  intros value scope Hscope.
  pose proof (nested_fixture_literals_reuse_the_actual_native_source value []) as Hview.
  pose proof (View.owner_checked_value_view_has_one_registered_result _ _ _ _ _ _ _ Hview Hscope) as Htyped.
  eapply legacy_constructor_typing_transports_to_exact_operator_labels; [apply nested_fixture_registry_is_unique|exact Htyped|constructor].
Qed.

Example nested_products_reuse_the_same_registered_typing_rule : forall scope,
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (View.context_sorts nested_fixture_context) (OperatorNodeContract nested_fixture_context)
    (View.literal_sorts nested_fixture_context) scope
    (F.Node 65 [F.Node 63 [F.Atom 61]; F.Node 64 [F.Atom 61; F.Atom 62; F.Atom 61]]) 33.
Proof.
  intros scope Hscope.
  eapply registered_products_reuse_the_existing_node_typing_rule with (factors := [31; 32]);
    try exact Hscope; try apply nested_fixture_registry_is_unique; try reflexivity.
  constructor.
  - eapply registered_products_reuse_the_existing_node_typing_rule with (factors := [10]);
      try exact Hscope; try apply nested_fixture_registry_is_unique; try reflexivity.
    constructor; [apply (nested_fixture_literals_have_registered_operator_types true); exact Hscope|constructor].
  - constructor; [|constructor].
    eapply registered_products_reuse_the_existing_node_typing_rule with (factors := [10; 10; 10]);
      try exact Hscope; try apply nested_fixture_registry_is_unique; try reflexivity.
    constructor; [apply (nested_fixture_literals_have_registered_operator_types true); exact Hscope|].
    constructor; [apply (nested_fixture_literals_have_registered_operator_types false); exact Hscope|].
    constructor; [apply (nested_fixture_literals_have_registered_operator_types true); exact Hscope|constructor].
Qed.

Definition alias_fixture_context := View.Build_SourceContext Native.native_fixture_owner Product.product_fixture_sorts
  [(99, ([], 10))]
  (fun operator => if Nat.eqb operator 77 || Nat.eqb operator 78 then Some (P.ConstructorOperator 99)
    else if Nat.eqb operator 99 then Some (P.ProductOperator 32) else None)
  (Native.NativeAdmission Native.native_fixture_carrier).

Example generic_label_transport_retains_explicit_alias_choice :
  LabelTransport alias_fixture_context (F.Node 99 []) (F.Node 77 []) /\
  LabelTransport alias_fixture_context (F.Node 99 []) (F.Node 78 []).
Proof. split; apply transport_node; [reflexivity|constructor|reflexivity|constructor]. Qed.

Example source_guided_transport_preserves_the_original_alias : forall environment,
  SourceLabels alias_fixture_context environment (K.LogicApplication 77 []) (F.Node 77 []) /\
  ~ SourceLabels alias_fixture_context environment (K.LogicApplication 77 []) (F.Node 78 []).
Proof.
  intros environment. split.
  - eapply source_labels_constructor with (constructor := 99); [reflexivity|constructor].
  - intros H. apply source_guided_transport_cannot_choose_a_different_operator_alias in H.
    destruct H. discriminate.
Qed.

Example constructor_ids_do_not_become_operator_ids_implicitly :
  View.node_contract alias_fixture_context 99 [] 10 /\
  OperatorNodeContract alias_fixture_context 77 [] 10 /\
  ~ OperatorNodeContract alias_fixture_context 99 [] 10.
Proof.
  split; [now left|]. split.
  - eapply operator_constructor with (constructor := 99); reflexivity.
  - intros H.
    pose proof (product_contract_preserves_the_exact_result_and_factors alias_fixture_context 99 32 [] 10 eq_refl H) as [Hresult _].
    discriminate.
Qed.

End RewriteOperatorValueTyping.
