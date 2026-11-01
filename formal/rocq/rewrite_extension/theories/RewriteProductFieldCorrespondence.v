From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteProductOccurrence RewriteOperatorValueTyping.
Import ListNotations.
Module Product := RewriteProductOccurrence.RewriteProductOccurrence.
Module Build := RewriteProductOccurrence.Build.
Module View := RewriteProductOccurrence.View.
Module Typing := RewriteOperatorValueTyping.RewriteOperatorValueTyping.
Module P := RewriteProductOccurrence.P.
Module S := P.S.
Module K := P.K.
Module F := RewriteProductOccurrence.F.
Module T := RewriteProductOccurrence.T.
Module D := RewriteProductOccurrence.D.
Module EG := RewriteProductOccurrence.EG.

Module RewriteProductFieldCorrespondence.

Section Factors.
Context (construction_sorts : P.SortTable) (operations : P.PhysicalOperations)
  (arena : S.Arena) (activation : nat) (environment : S.Environment)
  (context : View.SourceContext) (owner : S.SourceOwner)
  (graph : EG.EGraph) (graph_head : EG.Symbol -> option RewriteProductOccurrence.Bytes.OperatorObservation).

Record FactorAt parent reference class argument value factor : Prop := {
  factor_source : Build.PriorFactor arena parent reference factor;
  factor_construction : P.SourceInstantiation construction_sorts operations arena activation reference environment argument;
  factor_occurrence : Product.Occurrence graph (Product.SymbolView context owner graph_head) class argument;
  factor_view : View.ValueView context environment argument value factor
}.

Inductive FactorsAt parent : list nat -> list nat -> list S.Value -> list F.Value -> list nat -> Prop :=
| factors_nil : FactorsAt parent [] [] [] [] []
| factors_cons : forall reference class argument value factor references classes arguments values factors,
    FactorAt parent reference class argument value factor ->
    FactorsAt parent references classes arguments values factors ->
    FactorsAt parent (reference :: references) (class :: classes) (argument :: arguments)
      (value :: values) (factor :: factors).

Theorem existing_source_and_occurrence_views_derive_the_complete_factor_join :
  forall parent references classes arguments values factors,
  Forall2 (Build.PriorFactor arena parent) references factors ->
  Forall2 (fun reference argument => P.SourceInstantiation construction_sorts operations arena activation
    reference environment argument) references arguments ->
  Forall2 (Product.Occurrence graph (Product.SymbolView context owner graph_head)) classes arguments ->
  View.ArgumentViews context environment arguments values factors ->
  FactorsAt parent references classes arguments values factors.
Proof.
  intros parent references classes arguments values factors Hprior Hconstructed Hoccurrences Hviews.
  revert references classes Hprior Hconstructed Hoccurrences.
  induction Hviews; intros references classes Hprior Hconstructed Hoccurrences.
  - inversion Hprior; subst. inversion Hoccurrences; subst. constructor.
  - inversion Hprior; subst. inversion Hconstructed; subst. inversion Hoccurrences; subst.
    constructor; [constructor; assumption|eapply IHHviews; eassumption].
Qed.

Theorem complete_factor_joins_recover_every_original_observation :
  forall parent references classes arguments values factors,
  FactorsAt parent references classes arguments values factors ->
  Forall2 (Build.PriorFactor arena parent) references factors /\
  Forall2 (fun reference argument => P.SourceInstantiation construction_sorts operations arena activation
    reference environment argument) references arguments /\
  Forall2 (Product.Occurrence graph (Product.SymbolView context owner graph_head)) classes arguments /\
  View.ArgumentViews context environment arguments values factors.
Proof.
  intros parent references classes arguments values factors Hjoin. induction Hjoin.
  - repeat split; constructor.
  - destruct H as [Hsource Hconstruction Hoccurrence Hview].
    destruct IHHjoin as [Hsources [Hconstructions [Hoccurrences Hviews]]].
    split; [constructor; assumption|]. split; [constructor; assumption|].
    split; constructor; assumption.
Qed.

Theorem the_complete_factor_join_is_exactly_the_existing_observations :
  forall parent references classes arguments values factors,
  FactorsAt parent references classes arguments values factors <->
  Forall2 (Build.PriorFactor arena parent) references factors /\
  Forall2 (fun reference argument => P.SourceInstantiation construction_sorts operations arena activation
    reference environment argument) references arguments /\
  Forall2 (Product.Occurrence graph (Product.SymbolView context owner graph_head)) classes arguments /\
  View.ArgumentViews context environment arguments values factors.
Proof.
  intros. split; [apply complete_factor_joins_recover_every_original_observation|].
  intros [Hsources [Hconstructions [Hoccurrences Hviews]]].
  now apply existing_source_and_occurrence_views_derive_the_complete_factor_join.
Qed.

Theorem complete_factor_joins_retain_all_five_lengths :
  forall parent references classes arguments values factors,
  FactorsAt parent references classes arguments values factors ->
  length references = length classes /\ length classes = length arguments /\
  length arguments = length values /\ length values = length factors.
Proof. intros. induction H; cbn; intuition lia. Qed.

Theorem each_joined_position_retains_its_exact_source_value_class_and_sort :
  forall parent references classes arguments values factors,
  FactorsAt parent references classes arguments values factors ->
  forall index reference, nth_error references index = Some reference ->
  exists class argument value factor,
    nth_error classes index = Some class /\ nth_error arguments index = Some argument /\
    nth_error values index = Some value /\ nth_error factors index = Some factor /\
    FactorAt parent reference class argument value factor.
Proof.
  intros parent references classes arguments values factors Hjoin.
  induction Hjoin; intros [|index] selected Hselected; cbn in Hselected; try discriminate.
  - injection Hselected as <-. eexists _, _, _, _.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|eassumption].
  - exact (IHHjoin index selected Hselected).
Qed.

Theorem one_joined_factor_cannot_change_its_view_or_factor_type :
  forall parent reference class argument first first_sort second second_sort,
  FactorAt parent reference class argument first first_sort ->
  FactorAt parent reference class argument second second_sort ->
  first = second /\ first_sort = second_sort.
Proof.
  intros parent reference class argument first first_sort second second_sort Hfirst Hsecond.
  eapply (proj1 (View.checked_value_view_is_deterministic context environment));
    [exact (factor_view _ _ _ _ _ _ Hfirst)|exact (factor_view _ _ _ _ _ _ Hsecond)].
Qed.

Theorem joined_factors_refuse_a_forward_source_reference :
  forall parent reference class argument value factor,
  parent <= reference -> ~ FactorAt parent reference class argument value factor.
Proof. intros parent reference class argument value factor Hforward [[Hprior _] _ _ _]. lia. Qed.

Theorem joined_factors_refuse_a_wrong_source_sort :
  forall parent reference class argument value factor node,
  nth_error (S.terms arena) reference = Some node -> S.node_sort node <> factor ->
  ~ FactorAt parent reference class argument value factor.
Proof.
  intros parent reference class argument value factor node Hnode Hwrong [[_ [actual [Hactual Hsort]]] _ _ _].
  assert (actual = node) by congruence. subst actual. contradiction.
Qed.

Theorem complete_source_product_join_derives_registered_aggregate_typing :
  forall runtime_sorts root sort references factors arguments output output_class symbol operator classes values scope observe,
  Build.SourceProductAt runtime_sorts construction_sorts arena root sort references factors ->
  Forall2 (fun reference value => P.SourceInstantiation construction_sorts operations arena activation
    reference environment value) references arguments ->
  Build.ProductCanonicalIdentity operations sort ->
  Product.InsertionAt operations context owner graph graph_head sort arguments output output_class symbol operator classes ->
  View.CheckedRegistry context ->
  D.product_view (View.context_sorts context) sort (length arguments) = Some factors ->
  View.ArgumentViews context environment arguments values factors ->
  NoDup (map F.binder_identity scope) ->
  FactorsAt root references classes arguments values factors /\
  P.SourceInstantiation construction_sorts operations arena activation root environment output /\
  Product.Occurrence graph (Product.SymbolView context owner graph_head) output_class output /\
  Product.Occurrence graph (Product.SymbolView context owner graph_head) output_class
    (K.LogicApplication operator arguments) /\
  exists after,
    Forall2 (Typing.SourceLabels context environment) arguments after /\
    Forall2 (Typing.LabelTransport context) values after /\
    T.RegisteredTyped (View.context_sorts context) (Typing.OperatorNodeContract context)
      (View.literal_sorts context) scope (F.Node operator after) sort /\
    Product.product_support observe values = Product.product_support observe after.
Proof.
  intros runtime_sorts root sort references factors arguments output output_class symbol operator classes values scope observe
    Hsource Hchildren Hcanonical Hinsertion Hregistry Hdescriptor Hviews Hscope.
  pose proof (Product.an_insertion_receipt_and_independent_views_supply_the_product_observation
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinsertion Hregistry Hdescriptor Hviews) as Hproduct.
  split.
  - eapply existing_source_and_occurrence_views_derive_the_complete_factor_join.
    + exact (Build.product_children _ _ _ _ _ _ _ Hsource).
    + exact Hchildren.
    + exact (Product.insertion_child_occurrences _ _ _ _ _ _ _ _ _ _ _ _ Hinsertion).
    + exact Hviews.
  - destruct (Product.admitted_source_construction_and_exact_insertion_preserve_both_class_occurrences
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsource Hchildren Hcanonical Hinsertion Hregistry Hdescriptor Hviews)
      as [Hconstructed [Houtput [Hselected Hsignature]]].
    split; [exact Hconstructed|]. split; [exact Houtput|]. split; [exact Hselected|].
    eapply Typing.source_guided_product_occurrences_supply_registered_aggregate_typing; eauto.
Qed.

End Factors.

Definition fixture_operations : P.PhysicalOperations :=
  {| P.splice_children := fun _ _ _ => False;
     P.collection_elements := fun _ _ _ _ => False;
     P.product_factors := fun _ _ _ => False;
     P.canonical_children := fun _ _ before after => after = before;
     P.insert_node := fun operator arguments output =>
       match operator with
       | P.LiteralOperator 10 (S.BooleanLiteral value) =>
           arguments = [] /\ output = K.LogicApplication (if value then 61 else 62) []
       | P.ProductOperator 31 => output = K.LogicApplication 63 arguments
       | P.ProductOperator 32 => output = Product.reversed_triple_value
       | _ => False
       end |}.

Lemma fixture_native_construction_is_inhabited : forall (value : bool) activation environment,
  P.SourceInstantiation Product.product_fixture_construction_sorts fixture_operations Product.product_fixture_arena
    activation (if value then 0 else 1) environment (K.LogicApplication (if value then 61 else 62) []).
Proof. intros. apply (Product.the_native_source_leaf_uses_existing_literal_construction value); cbn; auto. Qed.

Example both_unary_products_have_complete_source_factor_joins : forall (value : bool) activation environment,
  FactorsAt Product.product_fixture_construction_sorts fixture_operations Product.product_fixture_arena activation environment
    Product.product_fixture_context RewriteProductOccurrence.Native.native_fixture_owner
    Product.product_fixture_graph Product.product_fixture_heads (if value then 2 else 3)
    [if value then 0 else 1] [if value then 0 else 1]
    [K.LogicApplication (if value then 61 else 62) []] [F.Atom (if value then 61 else 62)] [10].
Proof.
  intros value activation environment.
  pose proof (Product.both_unary_native_product_sources_are_admitted value) as Hsource.
  pose proof (Product.unary_product_occurrences_use_both_actual_native_values value environment) as Hproduct.
  eapply existing_source_and_occurrence_views_derive_the_complete_factor_join.
  - exact (Build.product_children _ _ _ _ _ _ _ Hsource).
  - constructor; [apply fixture_native_construction_is_inhabited|constructor].
  - exact (Product.product_argument_occurrences _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct).
  - exact (Product.product_argument_views _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct).
Qed.

Lemma fixture_three_factor_construction_is_inhabited : forall activation environment,
  Forall2 (fun reference value => P.SourceInstantiation Product.product_fixture_construction_sorts fixture_operations
    Product.product_fixture_arena activation reference environment value)
    [0; 1; 0] [Product.true_value; Product.false_value; Product.true_value].
Proof.
  intros. constructor; [apply (fixture_native_construction_is_inhabited true)|].
  constructor; [apply (fixture_native_construction_is_inhabited false)|].
  constructor; [apply (fixture_native_construction_is_inhabited true)|constructor].
Qed.

Example the_repeated_three_factor_source_has_a_complete_ordered_join : forall activation environment,
  FactorsAt Product.product_fixture_construction_sorts fixture_operations Product.product_fixture_arena activation environment
    Product.product_fixture_context RewriteProductOccurrence.Native.native_fixture_owner
    Product.product_fixture_graph Product.product_fixture_heads 4
    [0; 1; 0] [0; 1; 0] [Product.true_value; Product.false_value; Product.true_value]
    [F.Atom 61; F.Atom 62; F.Atom 61] [10; 10; 10].
Proof.
  intros activation environment.
  pose proof (Product.the_three_factor_product_retains_values_order_and_repetition environment) as Hproduct.
  eapply existing_source_and_occurrence_views_derive_the_complete_factor_join.
  - exact (Build.product_children _ _ _ _ _ _ _ Product.the_three_factor_native_product_source_is_admitted).
  - apply fixture_three_factor_construction_is_inhabited.
  - exact (Product.product_argument_occurrences _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct).
  - exact (Product.product_argument_views _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct).
Qed.

Example the_complete_join_keeps_distinct_returned_and_source_guided_occurrences : forall activation environment,
  P.SourceInstantiation Product.product_fixture_construction_sorts fixture_operations Product.product_fixture_arena
    activation 4 environment Product.reversed_triple_value /\
  Product.Occurrence Product.product_fixture_graph Product.product_fixture_symbol_view 4 Product.reversed_triple_value /\
  Product.Occurrence Product.product_fixture_graph Product.product_fixture_symbol_view 4 Product.triple_value /\
  exists after,
    Forall2 (Typing.SourceLabels Product.product_fixture_context environment)
      [Product.true_value; Product.false_value; Product.true_value] after /\
    T.RegisteredTyped Product.product_fixture_sorts (Typing.OperatorNodeContract Product.product_fixture_context)
      (View.literal_sorts Product.product_fixture_context) [] (F.Node 64 after) 32 /\
    Product.triple_value <> Product.reversed_triple_value.
Proof.
  intros activation environment.
  pose proof (Product.the_three_factor_product_retains_values_order_and_repetition environment) as Hproduct.
  assert (Hreceipt : Product.InsertionAt fixture_operations Product.product_fixture_context
    RewriteProductOccurrence.Native.native_fixture_owner Product.product_fixture_graph Product.product_fixture_heads
    32 [Product.true_value; Product.false_value; Product.true_value] Product.reversed_triple_value 4 164 64 [0; 1; 0]).
  { apply Product.the_local_insertion_receipt_accepts_a_different_selected_output. reflexivity. }
  destruct (complete_source_product_join_derives_registered_aggregate_typing
    Product.product_fixture_construction_sorts fixture_operations Product.product_fixture_arena activation environment
    Product.product_fixture_context RewriteProductOccurrence.Native.native_fixture_owner
    Product.product_fixture_graph Product.product_fixture_heads Product.product_fixture_runtime_sorts
    4 32 [0; 1; 0] [10; 10; 10] [Product.true_value; Product.false_value; Product.true_value]
    Product.reversed_triple_value 4 164 64 [0; 1; 0] [F.Atom 61; F.Atom 62; F.Atom 61] [] (fun _ => Some [])
    Product.the_three_factor_native_product_source_is_admitted
    (fixture_three_factor_construction_is_inhabited activation environment)
    ltac:(intros before after; reflexivity) Hreceipt Product.product_fixture_registry_is_unique eq_refl
    (Product.product_argument_views _ _ _ _ _ _ _ _ _ _ _ _ _ Hproduct) ltac:(constructor))
    as [Hjoin [Hconstructed [Houtput [Hselected [after [Hlabels [Htransport [Htyped Hsupport]]]]]]]].
  split; [exact Hconstructed|]. split; [exact Houtput|]. split; [exact Hselected|].
  exists after. split; [exact Hlabels|]. split; [exact Htyped|discriminate].
Qed.

Example one_same_sort_position_cannot_substitute_another_native_value : forall activation environment,
  ~ FactorAt Product.product_fixture_construction_sorts fixture_operations Product.product_fixture_arena activation environment
    Product.product_fixture_context RewriteProductOccurrence.Native.native_fixture_owner
    Product.product_fixture_graph Product.product_fixture_heads 4 0 0 Product.true_value (F.Atom 62) 10.
Proof.
  intros activation environment Hchanged.
  assert (Htrue : View.ValueView Product.product_fixture_context environment Product.true_value (F.Atom 61) 10).
  { exact (proj2 (proj2 (Product.both_source_booleans_derive_the_target_literal_views true environment))). }
  destruct Hchanged as [_ _ _ Hview].
  pose proof (proj1 (View.checked_value_view_is_deterministic Product.product_fixture_context environment)
    _ _ _ Htrue _ _ Hview) as [Hvalue _]. discriminate.
Qed.

Theorem an_empty_source_product_cannot_supply_the_join : forall runtime_sorts construction_sorts arena root sort references,
  ~ Build.SourceProductAt runtime_sorts construction_sorts arena root sort references [].
Proof. intros runtime_sorts construction_sorts arena root sort references Hsource.
  apply (Build.source_admission_rejects_empty_products runtime_sorts sort).
  exact (Build.product_declaration _ _ _ _ _ _ _ Hsource). Qed.

Theorem keyed_product_sources_keep_their_binary_contract : forall runtime_sorts sort key factors,
  Build.KeyedPair runtime_sorts sort key -> nth_error runtime_sorts sort = Some (K.RuntimeProduct factors) ->
  length factors = 2 /\ nth_error factors 0 = Some key.
Proof. exact Build.keyed_pair_admission_remains_binary. Qed.

End RewriteProductFieldCorrespondence.
