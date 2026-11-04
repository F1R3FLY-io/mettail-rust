From Stdlib Require Import List Bool PeanoNat Lia NArith ZArith Strings.Ascii Strings.String Sorting.Permutation.
From IntegratedRewrite Require Import RewriteInstalledValueAdoption RewriteKeyedFieldCorrespondence.
Import ListNotations.
Module Adoption := RewriteInstalledValueAdoption.RewriteInstalledValueAdoption.
Module Keyed := RewriteKeyedFieldCorrespondence.RewriteKeyedFieldCorrespondence.
Module Unkeyed := RewriteKeyedFieldCorrespondence.Unkeyed.
Module Product := RewriteKeyedFieldCorrespondence.Product.
Module Factors := RewriteKeyedFieldCorrespondence.Factors.
Module P := RewriteProductOccurrence.P.
Module S := P.S.
Module K := P.K.
Module Q := RewriteKeyedFieldCorrespondence.Q.
Module C := RewriteKeyedFieldCorrespondence.C.
Module G := RewriteKeyedFieldCorrespondence.G.
Module O := RewriteKeyedFieldCorrespondence.O.
Module F := RewriteKeyedFieldCorrespondence.F.
Module T := RewriteKeyedFieldCorrespondence.T.
Module D := RewriteKeyedFieldCorrespondence.D.
Module View := RewriteKeyedFieldCorrespondence.View.
Module Typing := RewriteKeyedFieldCorrespondence.Typing.
Module EG := RewriteProductOccurrence.EG.
Module Bytes := RewriteProductOccurrence.Bytes.
Module M := RewriteProductOccurrence.Material.
Module Fields := RewriteKeyedFieldCorrespondence.Fields.
Module Args := RewriteKeyedFieldCorrespondence.Args.
Module H := RewriteKeyedFieldCorrespondence.H.
Module Params := RewriteKeyedFieldCorrespondence.Params.
Module Calls := RewriteInstalledValueAdoption.Calls.
Module Publish := RewriteInstalledValueAdoption.K.

Module B := RewriteUnkeyedFieldCorrespondence.B.
Module E := RewriteUnkeyedFieldCorrespondence.E.
Module R := RewriteUnkeyedFieldCorrespondence.R.
Module Types := RewriteUnkeyedFieldCorrespondence.Types.
Module NativeBase := RewriteUnkeyedFieldCorrespondence.NativeBase.
Module Atom := RewriteUnkeyedFieldCorrespondence.Atom.

Module RewriteAggregateAdoption.

Definition collection_code kind := match kind with
  | K.AdmissionBag => 0 | K.AdmissionSet => 1 | K.AdmissionList => 2
  | K.AdmissionMap => 3 | K.AdmissionPathMap => 4 end.

Definition collection_head sort element kind : Bytes.OperatorObservation :=
  (4294967295%N, [Product.theory_domain;
    ascii_of_nat 3 :: M.little_bytes 4 (N.of_nat sort) ++
      M.little_bytes 4 (N.of_nat element) ++ [ascii_of_nat (collection_code kind)]]).

Inductive AggregateHead : P.Operator -> Bytes.OperatorObservation -> Prop :=
| product_head : forall sort, Bytes.U32Fits sort ->
    AggregateHead (P.ProductOperator sort) (Product.product_head sort)
| collection_head_at : forall sort element kind,
    Bytes.U32Fits sort -> Bytes.U32Fits element ->
    AggregateHead (P.CollectionOperator sort element kind) (collection_head sort element kind).

Theorem collection_kinds_have_distinct_complete_head_bytes : forall sort element first second,
  collection_head sort element first = collection_head sort element second -> first = second.
Proof.
  intros sort element first second Hequal.
  apply (f_equal (fun head => last (nth 1 (snd head) []) (ascii_of_nat 255))) in Hequal.
  unfold collection_head in Hequal. cbn in Hequal.
  repeat rewrite last_app in Hequal.
  destruct first, second; cbn in Hequal; try reflexivity; discriminate.
Qed.

Inductive PayloadLayout graph graph_head : P.Operator -> option K.RuntimePathMapMode ->
    list nat -> list nat -> Prop :=
| plain_product : forall sort children,
    PayloadLayout graph graph_head (P.ProductOperator sort) None children children
| plain_collection : forall sort element kind children,
    kind <> K.AdmissionPathMap ->
    PayloadLayout graph graph_head (P.CollectionOperator sort element kind) None children children
| pathmap_collection : forall sort element mode children physical observed original marker,
    Keyed.CompletedModeAt graph graph_head sort (Some mode) observed original mode marker children physical ->
    PayloadLayout graph graph_head (P.CollectionOperator sort element K.AdmissionPathMap)
      (Some mode) children physical.

Theorem unmarked_payloads_have_no_extra_children : forall graph heads operator payload physical,
  PayloadLayout graph heads operator None payload physical -> physical = payload.
Proof. intros graph heads operator payload physical Hlayout. inversion Hlayout; reflexivity. Qed.

Theorem pathmap_payloads_retain_the_exact_marker_and_all_children :
  forall graph heads sort element mode payload physical,
  PayloadLayout graph heads (P.CollectionOperator sort element K.AdmissionPathMap)
    (Some mode) payload physical ->
  exists marker, Keyed.MarkerAt graph heads sort mode marker /\
    physical = EG.find (EG.uf graph) marker :: payload /\
    Forall (fun child => forall other, ~ Keyed.MarkerAt graph heads sort other child) payload.
Proof.
  intros graph heads sort element mode payload physical Hlayout. inversion Hlayout; subst.
  match goal with H : Keyed.CompletedModeAt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [_ _ Hmarker Hphysical Hpayload]; exists marker; auto end.
Qed.

Theorem missing_mode_refuses_pathmap_layout : forall graph heads sort element payload physical,
  ~ PayloadLayout graph heads (P.CollectionOperator sort element K.AdmissionPathMap) None payload physical.
Proof. intros graph heads sort element payload physical Hlayout. inversion Hlayout; subst; contradiction. Qed.

Section Insertion.
Variable operations : P.PhysicalOperations.
Variable context : View.SourceContext.
Variable owner : S.SourceOwner.
Variable graph : EG.EGraph.
Variable graph_head : EG.Symbol -> option Bytes.OperatorObservation.
Variable symbols : EG.Symbol -> nat -> Prop.

Record AggregateInsertionAt declared operator arguments output root symbol payload physical mode : Prop := {
  aggregate_owner : owner = View.context_owner context;
  aggregate_operator : View.context_operators context operator = Some declared;
  aggregate_exact_head : exists head, graph_head symbol = Some head /\
    AggregateHead declared head /\ Bytes.OperatorFits head;
  aggregate_inserted : exists inserted,
    P.insert_node operations declared inserted output /\
    Forall2 (Product.Occurrence graph symbols) physical inserted /\
    (mode = None -> inserted = arguments);
  aggregate_output_occurrence : Product.Occurrence graph symbols root output;
  aggregate_member : Product.NodeMember graph root symbol physical;
  aggregate_payload : Forall2 (Product.Occurrence graph symbols) payload arguments;
  aggregate_layout : PayloadLayout graph graph_head declared mode payload physical
}.

Theorem adoption_keeps_the_selected_operator_even_with_aliases :
  forall declared operator arguments output root symbol payload physical mode,
  AggregateInsertionAt declared operator arguments output root symbol payload physical mode ->
  View.context_operators context operator = Some declared.
Proof. intros. exact (aggregate_operator _ _ _ _ _ _ _ _ _ H). Qed.

Theorem adoption_keeps_actual_node_membership_and_ordered_payload_occurrences :
  forall declared operator arguments output root symbol payload physical mode,
  AggregateInsertionAt declared operator arguments output root symbol payload physical mode ->
  Product.NodeMember graph root symbol physical /\
  Forall2 (Product.Occurrence graph symbols) payload arguments /\
  List.length payload = List.length arguments.
Proof.
  intros declared operator arguments output root symbol payload physical mode Hinsert.
  split; [exact (aggregate_member _ _ _ _ _ _ _ _ _ Hinsert)|].
  split; [exact (aggregate_payload _ _ _ _ _ _ _ _ _ Hinsert)|].
  pose proof (aggregate_payload _ _ _ _ _ _ _ _ _ Hinsert) as Hlength.
  now apply Forall2_length in Hlength.
Qed.

Theorem ordinary_aggregate_insertion_derives_the_selected_symbolic_occurrence :
  forall declared operator arguments output root symbol payload physical,
  AggregateInsertionAt declared operator arguments output root symbol payload physical None ->
  symbols symbol operator ->
  Product.Occurrence graph symbols root (K.LogicApplication operator arguments).
Proof.
  intros declared operator arguments output root symbol payload physical Hinsert Hsymbol.
  pose proof (unmarked_payloads_have_no_extra_children _ _ _ _ _
    (aggregate_layout _ _ _ _ _ _ _ _ _ Hinsert)) as ->.
  econstructor; [exact Hsymbol|exact (aggregate_member _ _ _ _ _ _ _ _ _ Hinsert)|
    exact (aggregate_payload _ _ _ _ _ _ _ _ _ Hinsert)].
Qed.

Theorem a_wrong_complete_head_refuses_aggregate_insertion :
  forall declared operator arguments output root symbol payload physical mode head,
  graph_head symbol = Some head -> ~ AggregateHead declared head ->
  ~ AggregateInsertionAt declared operator arguments output root symbol payload physical mode.
Proof.
  intros declared operator arguments output root symbol payload physical mode head Hhead Hwrong Hinsert.
  destruct (aggregate_exact_head _ _ _ _ _ _ _ _ _ Hinsert) as [actual [Hactual [Hmatch _]]].
  assert (actual = head) by congruence. now subst actual.
Qed.

Theorem a_foreign_owner_refuses_aggregate_insertion :
  forall declared operator arguments output root symbol payload physical mode,
  owner <> View.context_owner context ->
  ~ AggregateInsertionAt declared operator arguments output root symbol payload physical mode.
Proof. intros declared operator arguments output root symbol payload physical mode Hforeign Hinsert.
  apply Hforeign. exact (aggregate_owner _ _ _ _ _ _ _ _ _ Hinsert). Qed.

Theorem a_missing_payload_occurrence_refuses_aggregate_insertion :
  forall declared operator arguments output root symbol payload physical mode,
  List.length payload <> List.length arguments ->
  ~ AggregateInsertionAt declared operator arguments output root symbol payload physical mode.
Proof. intros declared operator arguments output root symbol payload physical mode Hlength Hinsert.
  apply Hlength. pose proof (aggregate_payload _ _ _ _ _ _ _ _ _ Hinsert) as Hequal.
  now apply Forall2_length in Hequal. Qed.

Record PublishedAggregateAt declared operator arguments output root symbol payload physical mode
    tasks values stage publication input : Prop := {
  published_aggregate_insertion : AggregateInsertionAt declared operator arguments output root symbol payload physical mode;
  published_aggregate_completed : RewriteInstalledValueAdoption.Traversal.completed_root tasks values = Some root;
  published_aggregate_stage : stage = Calls.Value (Publish.Proven input);
  published_aggregate_admission : Adoption.InputAdmissionAt graph publication root input;
  published_aggregate_source_node : publication root =
    Some {| Publish.publication_label := symbol; Publish.publication_children := physical |}
}.

Theorem published_aggregates_return_only_the_admitted_semantic_graph :
  forall declared operator arguments output root symbol payload physical mode tasks values stage publication input,
  PublishedAggregateAt declared operator arguments output root symbol payload physical mode
    tasks values stage publication input ->
  Adoption.finish_adoption tasks values stage = Some input /\
  exists children, Adoption.input_graph input (Adoption.input_root input) =
    Some {| Publish.publication_label := symbol; Publish.publication_children := children |} /\
    List.length children = List.length physical.
Proof.
  intros declared operator arguments output root symbol payload physical mode tasks values stage publication input
    [Hinsert Hcomplete Hstage Hadmit Hsource]. split.
  - unfold Adoption.finish_adoption. now rewrite Hcomplete, Hstage.
  - destruct (Adoption.an_admitted_input_has_the_same_physical_root_head_and_ordered_children
      _ _ _ _ Hadmit) as [original [children [Horiginal [Hmember [Hnode Hlength]]]]].
    rewrite Hsource in Horiginal. injection Horiginal as <-. exists children. auto.
Qed.

Theorem a_failed_stage_cannot_publish_an_aggregate :
  forall declared operator arguments output root symbol payload physical mode tasks values stage publication input,
  (forall candidate, stage <> Calls.Value (Publish.Proven candidate)) ->
  ~ PublishedAggregateAt declared operator arguments output root symbol payload physical mode
    tasks values stage publication input.
Proof. intros declared operator arguments output root symbol payload physical mode tasks values stage publication input Hfailed Hpublish.
  apply (Hfailed input). exact (published_aggregate_stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpublish). Qed.
End Insertion.

Theorem ordered_child_typing_derives_aggregate_node_typing : forall context scope operator values arguments result,
  NoDup (map F.binder_identity scope) ->
  T.RegisteredSort (View.context_sorts context) result ->
  Typing.OperatorNodeContract context operator arguments result ->
  Forall2 (T.RegisteredTyped (View.context_sorts context) (Typing.OperatorNodeContract context)
    (View.literal_sorts context) scope) values arguments ->
  T.RegisteredTyped (View.context_sorts context) (Typing.OperatorNodeContract context)
    (View.literal_sorts context) scope (F.Node operator values) result.
Proof.
  intros context scope operator values arguments result Hscope Hresult Hcontract Hchildren.
  assert (Hknown : Forall (T.RegisteredSort (View.context_sorts context)) arguments).
  { clear Hcontract. induction Hchildren; constructor.
    - eapply T.registered_typing_requires_known_result_sorts. exact H.
    - exact IHHchildren. }
  eapply T.RegisteredNode; eassumption.
Qed.

Theorem selected_product_operator_derives_the_exact_factor_contract : forall context operator result factors,
  View.context_operators context operator = Some (P.ProductOperator result) ->
  D.product_view (View.context_sorts context) result (List.length factors) = Some factors ->
  Typing.OperatorNodeContract context operator factors result.
Proof. intros. eapply Typing.operator_product; eassumption. Qed.

Theorem selected_collection_operator_derives_the_exact_mode_contract : forall context operator result element kind mode arguments,
  View.context_operators context operator = Some (P.CollectionOperator result element kind) ->
  Typing.CollectionArguments context result element kind mode arguments ->
  Typing.OperatorNodeContract context operator arguments result.
Proof. intros. eapply Typing.operator_collection; eassumption. Qed.

Inductive FieldCollectionView (category_sorts : O.CategorySorts) (sorts : D.Sorts) :
    Q.SchemaView -> C.Field -> nat -> nat -> D.CollectionKind -> option K.RuntimePathMapMode -> nat -> Prop :=
| field_unkeyed_collection : forall category kind references result element,
    Unkeyed.UnkeyedDeclared kind -> category_sorts category = Some element ->
    D.lookup result sorts = Some (D.Collection kind None element) ->
    FieldCollectionView category_sorts sorts
      (Q.SchemaCollection (Typing.runtime_collection_kind kind) None category)
      (Unkeyed.collection_field (Typing.runtime_collection_kind kind) references)
      result element kind None element
| field_keyed_collection : forall key_category value_category kind entries result key value pair,
    (kind = D.MapKind \/ kind = D.PathMapKind) ->
    category_sorts key_category = Some key -> category_sorts value_category = Some value ->
    D.lookup result sorts = Some (D.Collection kind (Some key) pair) ->
    D.lookup pair sorts = Some (D.Product [key; value]) ->
    FieldCollectionView category_sorts sorts
      (Q.SchemaCollection (Typing.runtime_collection_kind kind) (Some key_category) value_category)
      (Keyed.collection_field (Typing.runtime_collection_kind kind) entries)
      result pair kind (match kind with D.PathMapKind => Some K.RuntimePathMapMap | _ => None end) pair
| field_pathmap : forall key_category value_category mode keys entries result key value pair,
    category_sorts key_category = Some key -> category_sorts value_category = Some value ->
    D.lookup result sorts = Some (D.Collection D.PathMapKind (Some key) pair) ->
    D.lookup pair sorts = Some (D.Product [key; value]) ->
    FieldCollectionView category_sorts sorts (Q.SchemaPathMap key_category value_category)
      (match mode with
       | K.RuntimePathMapNeutral => Keyed.neutral_field
       | K.RuntimePathMapSet => Keyed.set_field keys
       | K.RuntimePathMapMap => Keyed.map_field entries end)
      result pair D.PathMapKind (Some mode)
      (match mode with K.RuntimePathMapSet => key | _ => pair end).

Definition ModePayloadSorts mode (element : nat) arguments :=
  match mode with
  | Some K.RuntimePathMapNeutral => arguments = []
  | _ => Forall (eq element) arguments
  end.

Theorem source_collection_fields_derive_the_existing_mode_contract :
  forall context category_sorts schema field result element kind mode payload_sort arguments,
  FieldCollectionView category_sorts (View.context_sorts context) schema field result element kind mode payload_sort ->
  ModePayloadSorts mode payload_sort arguments ->
  Typing.CollectionArguments context result element (Typing.runtime_collection_kind kind) mode arguments.
Proof.
  intros context category_sorts schema field result element kind mode payload_sort arguments Hfield Harguments.
  destruct Hfield.
  - constructor. exists kind, None. split; [exact H1|]. split; [reflexivity|].
    destruct H as [Hkind|[Hkind|Hkind]]; subst kind; cbn in *; auto.
  - constructor. exists kind, (Some key). split; [exact H2|]. split; [reflexivity|].
    destruct H as [Hkind|Hkind]; subst kind; cbn in *; split; [now exists value|auto|now exists value|exact Harguments].
  - constructor. exists D.PathMapKind, (Some key). split; [exact H1|]. split; [reflexivity|].
    split; [now exists value|]. destruct mode; exact Harguments.
Qed.

Theorem collection_field_views_keep_a_registered_result_sort :
  forall category_sorts sorts schema field result element kind mode payload_sort,
  FieldCollectionView category_sorts sorts schema field result element kind mode payload_sort ->
  T.RegisteredSort sorts result.
Proof. intros. destruct H; eexists; eassumption. Qed.

Theorem explicit_pathmap_set_fields_cannot_claim_map_mode :
  forall category_sorts sorts key_category value_category keys result element payload_sort,
  ~ FieldCollectionView category_sorts sorts (Q.SchemaPathMap key_category value_category)
    (Keyed.set_field keys) result element D.PathMapKind (Some K.RuntimePathMapMap) payload_sort.
Proof. intros category_sorts sorts key_category value_category keys result element payload_sort Hfield.
  inversion Hfield; subst; discriminate. Qed.

Theorem explicit_pathmap_neutral_fields_cannot_claim_set_mode :
  forall category_sorts sorts key_category value_category result element payload_sort,
  ~ FieldCollectionView category_sorts sorts (Q.SchemaPathMap key_category value_category)
    Keyed.neutral_field result element D.PathMapKind (Some K.RuntimePathMapSet) payload_sort.
Proof. intros category_sorts sorts key_category value_category result element payload_sort Hfield.
  inversion Hfield; subst; discriminate. Qed.

Theorem neutral_mode_refuses_nonempty_payload_sorts : forall element first rest,
  ~ ModePayloadSorts (Some K.RuntimePathMapNeutral) element (first :: rest).
Proof. discriminate. Qed.


Section RuntimeNormalization.
Context {Key : Type}.
Variable key_before : Key -> Key -> Prop.
Variable graph : EG.EGraph.
Variable graph_head : EG.Symbol -> option Bytes.OperatorObservation.
Variable exact_key : nat -> option Key.
Variable observed_root_sort : nat -> option nat.
Variable sorts : D.Sorts.

Inductive RuntimeSelection : D.CollectionKind -> option K.RuntimePathMapMode ->
    list (nat * Unkeyed.ChildObservation) -> list (nat * Unkeyed.ChildObservation) -> Prop :=
| selected_list : forall original, RuntimeSelection D.ListKind None original original
| selected_bag : forall original keyed selected,
    Unkeyed.ExactKeyRoster (EG.find (EG.uf graph)) exact_key original keyed ->
    Unkeyed.KernelBagSelection key_before keyed selected ->
    RuntimeSelection D.BagKind None original (Keyed.RuntimePayload selected)
| selected_set : forall original keyed selected,
    Unkeyed.ExactKeyRoster (EG.find (EG.uf graph)) exact_key original keyed ->
    Unkeyed.KernelSetSelection key_before keyed selected ->
    Unkeyed.SelectedAgreement (map (@Unkeyed.kernel_key_view Key) keyed) ->
    RuntimeSelection D.SetKind None original (Keyed.RuntimePayload selected)
| selected_pairs : forall original keyed selected kind mode pair key value,
    (kind = D.MapKind /\ mode = None \/ kind = D.PathMapKind /\ mode = Some K.RuntimePathMapMap) ->
    Keyed.ExactPairKeyRoster graph graph_head observed_root_sort exact_key sorts pair key value original keyed ->
    Keyed.UniqueKeySelection key_before keyed selected ->
    RuntimeSelection kind mode original (Keyed.RuntimePayload selected)
| selected_keys : forall original keyed selected,
    Unkeyed.ExactKeyRoster (EG.find (EG.uf graph)) exact_key original keyed ->
    Keyed.UniqueKeySelection key_before keyed selected ->
    RuntimeSelection D.PathMapKind (Some K.RuntimePathMapSet) original (Keyed.RuntimePayload selected)
| selected_neutral : RuntimeSelection D.PathMapKind (Some K.RuntimePathMapNeutral) [] [].

Theorem complete_runtime_selection_preserves_exact_child_observation_membership :
  forall kind mode original selected,
  RuntimeSelection kind mode original selected ->
  forall observation, In observation (map snd original) <-> In observation (map snd selected).
Proof.
  intros kind mode original selected Hselection observation. destruct Hselection.
  - reflexivity.
  - destruct (Unkeyed.exact_key_acquisition_preserves_every_ordered_child_observation _ _ _ _ H) as [Hvalues _].
    unfold Keyed.RuntimePayload. rewrite map_map, <- Hvalues.
    destruct H0 as [Hperm _]. split; intro Hin; eapply Permutation_in;
      [apply Permutation_map; exact Hperm|exact Hin|apply Permutation_map; apply Permutation_sym; exact Hperm|exact Hin].
  - destruct (Unkeyed.exact_key_acquisition_preserves_every_ordered_child_observation _ _ _ _ H) as [Hvalues _].
    unfold Keyed.RuntimePayload. rewrite map_map, <- Hvalues.
    pose proof (Unkeyed.complete_selected_agreement_preserves_value_membership
      _ _ H1 (Unkeyed.kernel_set_selection_supplies_the_exact_key_observation_selection _ _ _ H0) observation) as Hmember.
    now rewrite !map_map in Hmember.
  - pose proof (Keyed.every_normalized_pair_observation_comes_from_the_complete_input
      _ _ _ _ _ _ _ _ _ _ _ _ H0 H1) as Hperm.
    unfold Keyed.RuntimePayload. rewrite map_map.
    split; intro Hin; eapply Permutation_in; [exact Hperm|exact Hin|apply Permutation_sym; exact Hperm|exact Hin].
  - destruct (Unkeyed.exact_key_acquisition_preserves_every_ordered_child_observation _ _ _ _ H) as [Hvalues _].
    unfold Keyed.RuntimePayload. rewrite map_map, <- Hvalues.
    destruct H0 as [[Hperm _] _]. split; intro Hin; eapply Permutation_in;
      [apply Permutation_map; exact Hperm|exact Hin|apply Permutation_map; apply Permutation_sym; exact Hperm|exact Hin].
  - reflexivity.
Qed.

Theorem complete_runtime_selection_preserves_all_derived_child_types :
  forall kind mode original selected property,
  RuntimeSelection kind mode original selected ->
  Forall property (map snd original) -> Forall property (map snd selected).
Proof.
  intros kind mode original selected property Hselection Hall.
  apply Forall_forall. intros observation Hin. apply Forall_forall with (x := observation) in Hall; [exact Hall|].
  apply (complete_runtime_selection_preserves_exact_child_observation_membership _ _ _ _ Hselection). exact Hin.
Qed.

Theorem complete_runtime_selection_preserves_support_completion :
  forall observe kind mode original selected,
  RuntimeSelection kind mode original selected ->
  ((exists names, Unkeyed.child_support observe (map snd original) = Some names) <->
   (exists names, Unkeyed.child_support observe (map snd selected) = Some names)).
Proof. intros. apply Unkeyed.equal_selected_value_membership_preserves_support_completeness.
  eapply complete_runtime_selection_preserves_exact_child_observation_membership. exact H. Qed.

Theorem complete_runtime_selection_preserves_every_dependency :
  forall observe kind mode original selected before after,
  RuntimeSelection kind mode original selected ->
  Unkeyed.child_support observe (map snd original) = Some before ->
  Unkeyed.child_support observe (map snd selected) = Some after ->
  forall name, In name before <-> In name after.
Proof.
  intros. eapply Unkeyed.equal_selected_value_membership_preserves_complete_support_membership;
    [eapply complete_runtime_selection_preserves_exact_child_observation_membership; exact H|exact H0|exact H1].
Qed.

Theorem complete_runtime_selection_cannot_hide_unknown_support :
  forall observe kind mode original selected,
  RuntimeSelection kind mode original selected ->
  Unkeyed.child_support observe (map snd original) = None ->
  Unkeyed.child_support observe (map snd selected) = None.
Proof.
  intros observe kind mode original selected Hselection Hunknown.
  destruct (Unkeyed.child_support observe (map snd selected)) as [names|] eqn:Hselected; [|reflexivity].
  exfalso. assert (Hexists : exists names, Unkeyed.child_support observe (map snd original) = Some names).
  { apply (complete_runtime_selection_preserves_support_completion _ _ _ _ _ Hselection). eauto. }
  destruct Hexists. congruence.
Qed.
End RuntimeNormalization.

Definition RetainedArguments graph (original : list (nat * Unkeyed.ChildObservation))
    (arguments : list S.Value) selected retained :=
  Forall2 (fun chosen argument => exists index earlier,
    nth_error original index = Some earlier /\ nth_error arguments index = Some argument /\
    snd chosen = snd earlier /\ EG.equiv (EG.uf graph) (fst chosen) (fst earlier)) selected retained.

Theorem retained_arguments_cannot_choose_another_syntax_from_the_same_class :
  forall graph original arguments selected retained index chosen argument,
  RetainedArguments graph original arguments selected retained ->
  nth_error selected index = Some chosen -> nth_error retained index = Some argument ->
  exists origin earlier, nth_error original origin = Some earlier /\
    nth_error arguments origin = Some argument /\
    snd chosen = snd earlier /\ EG.equiv (EG.uf graph) (fst chosen) (fst earlier).
Proof.
  intros graph original arguments selected retained index chosen argument Hretained.
  revert index chosen argument. induction Hretained; intros [|index] chosen argument Hchosen Hargument;
    cbn in Hchosen, Hargument; try discriminate.
  - injection Hchosen as <-. injection Hargument as <-. exact H.
  - exact (IHHretained index chosen argument Hchosen Hargument).
Qed.

Theorem retained_arguments_preserve_the_actual_ordered_physical_occurrences :
  forall graph symbols original arguments selected retained,
  Forall2 (Product.Occurrence graph symbols) (map fst original) arguments ->
  RetainedArguments graph original arguments selected retained ->
  Forall2 (Product.Occurrence graph symbols) (map fst selected) retained.
Proof.
  intros graph symbols original arguments selected retained Horiginal Hretained.
  induction Hretained; cbn; constructor; [|exact IHHretained].
  destruct H as [index [earlier [Hearlier [Hargument [_ Hequiv]]]]].
  assert (Hlookup : nth_error (map fst original) index = Some (fst earlier)).
  { pose proof (f_equal (option_map (@fst nat Unkeyed.ChildObservation)) Hearlier) as Hmapped.
    rewrite <- nth_error_map in Hmapped. exact Hmapped. }
  assert (Hoccurrence : Product.Occurrence graph symbols (fst earlier) y).
  { clear - Horiginal Hlookup Hargument.
    revert index Hlookup Hargument. induction Horiginal; intros [|index] Hlookup Hargument;
      cbn in Hlookup, Hargument; try discriminate.
    - injection Hlookup as <-. injection Hargument as <-. exact H.
    - eapply IHHoriginal; eassumption. }
  eapply Product.equivalent_classes_preserve_selected_occurrences; [|exact Hoccurrence].
  unfold EG.equiv in *. now symmetry.
Qed.

Theorem retained_argument_lengths_match_every_selected_occurrence :
  forall graph original arguments selected retained,
  RetainedArguments graph original arguments selected retained ->
  List.length retained = List.length selected.
Proof. intros. symmetry. now apply Forall2_length in H. Qed.

Theorem field_modes_and_derived_payload_types_supply_collection_typing :
  forall context scope category_sorts schema field result element kind mode payload_sort operator observations,
  FieldCollectionView category_sorts (View.context_sorts context) schema field result element kind mode payload_sort ->
  View.context_operators context operator = Some (P.CollectionOperator result element (Typing.runtime_collection_kind kind)) ->
  Forall (fun observation => T.RegisteredTyped (View.context_sorts context) (Typing.OperatorNodeContract context)
    (View.literal_sorts context) scope (fst observation) (snd observation)) observations ->
  ModePayloadSorts mode payload_sort (map snd observations) ->
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (View.context_sorts context) (Typing.OperatorNodeContract context)
    (View.literal_sorts context) scope (F.Node operator (map fst observations)) result.
Proof.
  intros context scope category_sorts schema field result element kind mode payload_sort operator observations
    Hview Hoperator Hchildren Hmode Hscope.
  eapply ordered_child_typing_derives_aggregate_node_typing; [exact Hscope| | |].
  - eapply collection_field_views_keep_a_registered_result_sort. exact Hview.
  - eapply selected_collection_operator_derives_the_exact_mode_contract; [exact Hoperator|].
    eapply source_collection_fields_derive_the_existing_mode_contract; eassumption.
  - clear - Hchildren. induction Hchildren; cbn; constructor; assumption.
Qed.

Section AuthoredProducts.
Context (construction_sorts : P.SortTable) (operations : P.PhysicalOperations)
  (arena : S.Arena) (activation : nat) (environment : S.Environment)
  (context : View.SourceContext) (owner : S.SourceOwner)
  (graph : EG.EGraph) (graph_head : EG.Symbol -> option Bytes.OperatorObservation).

Theorem authored_product_construction_publishes_the_same_selected_semantic_head :
  forall runtime_sorts root sort references factors arguments output output_class symbol operator classes values scope observe
    publication input,
  RewriteProductConstruction.RewriteProductConstruction.SourceProductAt runtime_sorts construction_sorts arena root sort references factors ->
  Forall2 (fun reference value => P.SourceInstantiation construction_sorts operations arena activation
    reference environment value) references arguments ->
  RewriteProductConstruction.RewriteProductConstruction.ProductCanonicalIdentity operations sort ->
  Product.InsertionAt operations context owner graph graph_head sort arguments output output_class symbol operator classes ->
  View.CheckedRegistry context ->
  D.product_view (View.context_sorts context) sort (List.length arguments) = Some factors ->
  View.ArgumentViews context environment arguments values factors ->
  NoDup (map F.binder_identity scope) ->
  Adoption.InputAdmissionAt graph publication output_class input ->
  publication output_class = Some {| Publish.publication_label := symbol; Publish.publication_children := classes |} ->
  P.SourceInstantiation construction_sorts operations arena activation root environment output /\
  Product.Occurrence graph (Product.SymbolView context owner graph_head) output_class output /\
  Product.Occurrence graph (Product.SymbolView context owner graph_head) output_class (K.LogicApplication operator arguments) /\
  (exists after,
    Forall2 (Typing.SourceLabels context environment) arguments after /\
    Forall2 (Typing.LabelTransport context) values after /\
    T.RegisteredTyped (View.context_sorts context) (Typing.OperatorNodeContract context)
      (View.literal_sorts context) scope (F.Node operator after) sort /\
    Product.product_support observe values = Product.product_support observe after) /\
  exists children, Adoption.input_graph input (Adoption.input_root input) =
    Some {| Publish.publication_label := symbol; Publish.publication_children := children |} /\
    List.length children = List.length references.
Proof.
  intros runtime_sorts root sort references factors arguments output output_class symbol operator classes values scope observe
    publication input Hsource Hconstructed Hcanonical Hinsert Hregistry Hdescriptor Hviews Hscope Hadmit Hpublished.
  destruct (Factors.complete_source_product_join_derives_registered_aggregate_typing
    construction_sorts operations arena activation environment context owner graph graph_head
    runtime_sorts root sort references factors arguments output output_class symbol operator classes values scope observe
    Hsource Hconstructed Hcanonical Hinsert
    Hregistry Hdescriptor Hviews Hscope) as [Hfactors [Hbuilt [Houtput [Hselected Htyped]]]].
  split; [exact Hbuilt|]. split; [exact Houtput|]. split; [exact Hselected|]. split; [exact Htyped|].
  destruct (Adoption.an_admitted_input_has_the_same_physical_root_head_and_ordered_children _ _ _ _ Hadmit)
    as [node [children [Hnode [Hmember [Htarget Hlength]]]]].
  rewrite Hpublished in Hnode. injection Hnode as <-.
  exists children. split; [exact Htarget|].
  apply Factors.complete_factor_joins_retain_all_five_lengths in Hfactors.
  destruct Hfactors as [Hrefs [_ [_ _]]]. cbn in Hlength.
  rewrite Hlength. symmetry. exact Hrefs.
Qed.
End AuthoredProducts.

Definition SourceOccurrenceSelection kind count origins :=
  match kind with
  | D.ListKind => origins = seq 0 count
  | D.SetKind => NoDup origins /\ incl origins (seq 0 count)
  | _ => Permutation (seq 0 count) origins
  end.

Definition IndexedArguments graph kind (original : list (nat * Unkeyed.ChildObservation))
    (arguments : list S.Value) selected retained :=
  List.length original = List.length arguments /\
  exists origins,
    SourceOccurrenceSelection kind (List.length original) origins /\
    Forall2 (fun chosen index => exists earlier,
      nth_error original index = Some earlier /\ snd chosen = snd earlier /\
      EG.equiv (EG.uf graph) (fst chosen) (fst earlier)) selected origins /\
    Forall2 (fun index argument => nth_error arguments index = Some argument) origins retained.

Theorem indexed_selection_supplies_each_exact_retained_argument :
  forall graph kind original arguments selected retained,
  IndexedArguments graph kind original arguments selected retained ->
  RetainedArguments graph original arguments selected retained.
Proof.
  intros graph kind original arguments selected retained [_ [origins [_ [Hselected Harguments]]]].
  revert retained Harguments. induction Hselected; intros retained Harguments; inversion Harguments; subst; constructor.
  - destruct H as [earlier [Hlookup [Hsame Hequiv]]]. exists y, earlier. auto.
  - eapply IHHselected. eassumption.
Qed.

Theorem indexed_bag_and_map_selection_cannot_reuse_an_original_position :
  forall kind count origins,
  kind <> D.SetKind -> SourceOccurrenceSelection kind count origins -> NoDup origins.
Proof.
  intros kind count origins Hkind Hselected. destruct kind; cbn in Hselected; try contradiction.
  - subst origins. apply seq_NoDup.
  - eapply Permutation_NoDup; [exact Hselected|apply seq_NoDup].
  - eapply Permutation_NoDup; [exact Hselected|apply seq_NoDup].
  - eapply Permutation_NoDup; [exact Hselected|apply seq_NoDup].
Qed.

Theorem indexed_nondeduplicating_selection_retains_every_source_position :
  forall kind count origins index,
  kind <> D.SetKind -> SourceOccurrenceSelection kind count origins ->
  index < count -> In index origins.
Proof.
  intros kind count origins index Hkind Hselected Hindex.
  assert (Hin : In index (seq 0 count)) by (apply in_seq; lia).
  destruct kind; cbn in Hselected; try contradiction.
  - now subst origins.
  - eapply Permutation_in; eassumption.
  - eapply Permutation_in; eassumption.
  - eapply Permutation_in; eassumption.
Qed.

Theorem indexed_list_selection_preserves_the_complete_original_order :
  forall count origins, SourceOccurrenceSelection D.ListKind count origins -> origins = seq 0 count.
Proof. intros. exact H. Qed.

Example a_bag_cannot_replace_two_original_arguments_with_one_repeated_index :
  ~ SourceOccurrenceSelection D.BagKind 2 [0;0].
Proof.
  intros Hselected. pose proof (indexed_bag_and_map_selection_cannot_reuse_an_original_position
    D.BagKind 2 [0;0] ltac:(discriminate) Hselected) as Hunique.
  inversion Hunique; subst. apply H1. now left.
Qed.

Section CanonicalSource.
Import Args.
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
Variable carrier_view : Source -> nat -> option NativeBase.LiteralCarrier.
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
Variable limits : O.ScopeLimits.
Variable maximum_depth : nat.
Variable ambient : list F.Binding.
Variable ambient_lookup : O.AmbientLookup.
Variable ambient_carriers : Source -> RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.AmbientCarriers.
Context {NativeHandle : Type}.
Variable native_type_handle : Source -> Category -> option NativeHandle.
Variable collection_kind : Source -> Category -> option nat.
Variable native_ast : NativeHandle -> RewriteGeneratedNativeDispatch.Native.SourceType.
Variable compact_terminal : NativeHandle -> string.
Variable atom_schemas : Source -> nat -> option Atom.BuiltinSchema.
Variable source_string : Source -> nat -> option (list nat).
Variable source_integer : Source -> nat -> option Z.
Variable utf8 : list nat -> bool.
Variable payload_limit : nat.


Definition ObservedUnkeyedField := @Unkeyed.FieldChildrenAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas source_string source_integer utf8 payload_limit.
Definition ObservedKeyedField := @Keyed.FieldChildrenAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas source_string source_integer utf8 payload_limit.
Definition ObservedChild := @Unkeyed.ChildAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas source_string source_integer utf8 payload_limit.

Definition SelectedConstructor := @B.BoundConstructor Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature
  installed_bindings (fun source => View.context_constructors (value_context source))
  installed_signature installed_sort recorded_grammar_label category_sort.

Record FieldPlanAt source ci ordinal ri category variant entry row binding leaves slots argument position result : Prop := {
  plan_constructor : SelectedConstructor source ci ordinal ri category variant entry row binding;
  plan_same_signature : Q.context_signature (context source) = signature source;
  plan_parameters : Args.SourceParameters (parameter_store source) (parameter_context source category entry) false leaves;
  plan_slots : source_slots source category entry = slots;
  plan_schema_projection : Args.MetadataProjection (source_slot_schema source category entry) slots (Q.signature_fields row);
  plan_association : Args.ArgumentAssociation leaves slots argument position;
  plan_domain : nth_error (H.semantic_domain binding) argument = Some result
}.

Theorem source_field_plans_use_the_semantic_ordinal_at_the_actual_storage_position :
  forall source ci ordinal ri category variant entry row binding leaves slots argument position result,
  FieldPlanAt source ci ordinal ri category variant entry row binding leaves slots argument position result ->
  Args.ArgumentAssociation leaves slots argument position /\
  nth_error (H.semantic_domain binding) argument = Some result.
Proof. intros. destruct H. auto. Qed.

Theorem an_auxiliary_storage_slot_cannot_supply_an_aggregate_argument :
  forall source ci ordinal ri category variant entry row binding leaves slots argument position result field,
  nth_error slots position = Some field ->
  (forall original, Args.slot_source field <> Args.ParameterSlot original) ->
  ~ FieldPlanAt source ci ordinal ri category variant entry row binding leaves slots argument position result.
Proof.
  intros source ci ordinal ri category variant entry row binding leaves slots argument position result field Hfield Haux Hplan.
  eapply Args.auxiliary_capture_slots_do_not_acquire_semantic_parameter_identity; [exact Hfield|exact Haux|].
  exact (plan_association _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hplan).
Qed.

Theorem a_different_expected_sort_refuses_the_same_source_argument :
  forall source ci ordinal ri category variant entry row binding leaves slots argument position result observed,
  nth_error (H.semantic_domain binding) argument = Some observed -> observed <> result ->
  ~ FieldPlanAt source ci ordinal ri category variant entry row binding leaves slots argument position result.
Proof.
  intros source ci ordinal ri category variant entry row binding leaves slots argument position result observed Hsort Hwrong Hplan.
  pose proof (plan_domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hplan). congruence.
Qed.

Theorem actual_unkeyed_fields_derive_each_child_type_without_an_authored_arena :
  forall source frames binders parent position canonical row_index row projection schema field typed extended observations,
  ObservedUnkeyedField source frames binders parent position canonical row_index row projection schema field typed extended observations ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
  List.length observations = List.length (C.field_refs field) /\
  Forall (Unkeyed.RegisteredChild value_context ambient source extended) observations.
Proof.
  intros. eapply Unkeyed.complete_field_children_retain_the_exact_carrier_count_and_types. exact H.
Qed.

Theorem actual_keyed_fields_derive_each_child_type_without_an_authored_arena :
  forall source frames binders parent position canonical row_index row projection schema field typed extended observations,
  ObservedKeyedField source frames binders parent position canonical row_index row projection schema field typed extended observations ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
  List.length observations = List.length (C.field_refs field) /\
  Forall (Unkeyed.RegisteredChild value_context ambient source extended) observations.
Proof.
  intros. eapply Keyed.complete_field_children_retain_the_exact_carrier_count_and_types. exact H.
Qed.

Variable child_adopted : Source -> S.SourceOwner -> list O.Frame -> nat -> nat -> S.Value -> F.Value -> nat -> Prop.
Definition ObservedPair := @Keyed.SelectedPairAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas source_string source_integer utf8 payload_limit child_adopted.

Record CanonicalCollectionAt source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort observations : Prop := {
  canonical_collection_plan : FieldPlanAt source ci ordinal ri category variant entry row binding leaves slots argument position result;
  canonical_collection_children :
    ObservedUnkeyedField source frames binders parent position canonical ri row projection schema field typed extended observations \/
    ObservedKeyedField source frames binders parent position canonical ri row projection schema field typed extended observations;
  canonical_collection_whole : G.decode_typed_node (codecs source)
    (RewriteCanonicalFieldReadback.RewriteCanonicalFieldReadback.selected_layout row) (snd canonical) = Some whole;
  canonical_collection_typed_field : nth_error (G.typed_node_fields whole) position = Some typed;
  canonical_collection_view : FieldCollectionView (category_sort source) (View.context_sorts (value_context source))
    schema field result element kind mode payload_sort
}.

Theorem a_canonical_collection_retains_the_complete_source_decode :
  forall source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort observations,
  CanonicalCollectionAt source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort observations ->
  G.encode_typed_node (codecs source)
    (RewriteCanonicalFieldReadback.RewriteCanonicalFieldReadback.selected_layout row) whole = Some (snd canonical) /\
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
  Forall (Unkeyed.RegisteredChild value_context ambient source extended) observations.
Proof.
  intros source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort observations [_ Hchildren Hwhole Htyped Hview].
  split; [now apply G.canonical_node_round_trip|].
  destruct Hchildren as [Hchildren|Hchildren].
  - destruct (actual_unkeyed_fields_derive_each_child_type_without_an_authored_arena
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hchildren) as [Hcodec [_ Htypes]]. auto.
  - destruct (actual_keyed_fields_derive_each_child_type_without_an_authored_arena
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hchildren) as [Hcodec [_ Htypes]]. auto.
Qed.

Definition CompleteChildHandoff source owner frames graph symbols field physical arguments :=
  List.length physical = List.length arguments /\
  Forall2 (fun reference entry =>
      child_adopted source owner frames reference (fst (fst entry)) (snd entry)
        (fst (snd (fst entry))) (snd (snd (fst entry))) /\
      Product.Occurrence graph symbols (fst (fst entry)) (snd entry))
    (C.field_refs field) (combine physical arguments).

Theorem a_complete_child_handoff_cannot_omit_any_source_occurrence :
  forall source owner frames graph symbols field physical arguments,
  CompleteChildHandoff source owner frames graph symbols field physical arguments ->
  List.length physical = List.length (C.field_refs field) /\
  List.length arguments = List.length (C.field_refs field).
Proof.
  intros source owner frames graph symbols field physical arguments [Hlength Hsource].
  apply Forall2_length in Hsource. rewrite length_combine, Hlength, Nat.min_id in Hsource. lia.
Qed.

Theorem source_child_typing_and_exact_normalization_derive_the_collection_type :
  forall (Key : Type) key_before graph graph_head exact_key observed_root_sort
    source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort original selected operator,
  CanonicalCollectionAt source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort (map snd original) ->
  @RuntimeSelection Key key_before graph graph_head exact_key observed_root_sort
    (View.context_sorts (value_context source)) kind mode original selected ->
  View.context_operators (value_context source) operator =
    Some (P.CollectionOperator result element (Typing.runtime_collection_kind kind)) ->
  ModePayloadSorts mode payload_sort (map (fun pair => snd (snd pair)) selected) ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  T.RegisteredTyped (View.context_sorts (value_context source))
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope extended ambient) (F.Node operator (map (fun pair => fst (snd pair)) selected)) result.
Proof.
  intros Key key_before graph graph_head exact_key observed_root_sort
    source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort original selected operator Hsource Hselection Hoperator Hresults Hscope.
  pose proof Hsource as [_ _ _ _ Hview].
  apply a_canonical_collection_retains_the_complete_source_decode in Hsource.
  destruct Hsource as [_ [_ Hchildren]].
  assert (Hselected : Forall (Unkeyed.RegisteredChild value_context ambient source extended) (map snd selected)).
  { eapply complete_runtime_selection_preserves_all_derived_child_types; eassumption. }
  eapply ordered_child_typing_derives_aggregate_node_typing; [exact Hscope| | |].
  - eapply collection_field_views_keep_a_registered_result_sort. exact Hview.
  - eapply selected_collection_operator_derives_the_exact_mode_contract; [exact Hoperator|].
    eapply source_collection_fields_derive_the_existing_mode_contract; eassumption.
  - rewrite Forall_map in Hselected.
    clear - Hselected. induction Hselected; cbn; constructor; assumption.
Qed.

Theorem actual_binary_pairs_derive_payload_types_from_both_source_children :
  forall source frames owner graph graph_head pair_sort entries physical,
  Forall2 (ObservedPair source frames owner graph graph_head pair_sort) entries physical ->
  NoDup (map F.binder_identity (O.lexical_scope frames ambient)) ->
  Forall (Unkeyed.RegisteredChild value_context ambient source frames) (map snd physical) /\
  Forall (fun observation => snd observation = pair_sort) (map snd physical).
Proof.
  intros. eapply Keyed.every_selected_pair_uses_both_actual_child_types; eassumption.
Qed.

Theorem keyed_field_conversion_uses_the_actual_binary_source_entries :
  forall (Key : Type) key_before graph graph_head observed_root_sort exact_key
    source ci ordinal ri category variant entry row binding leaves slots argument
    frames binders parent position canonical projection schema field typed extended
    original selected owner pair_sort key_sort value_sort physical keyed normalized
    result kind mode operator,
  FieldPlanAt source ci ordinal ri category variant entry row binding leaves slots argument position result ->
  ObservedKeyedField source frames binders parent position canonical ri row projection schema field typed extended
    (Keyed.pair_observations (map snd original)) ->
  C.field_refs field = Keyed.pair_references (map fst original) ->
  Keyed.CanonicalPairSelection original selected ->
  Forall2 (ObservedPair source extended owner graph graph_head pair_sort) selected physical ->
  @Keyed.ExactPairKeyRoster Key graph graph_head observed_root_sort exact_key
    (View.context_sorts (value_context source)) pair_sort key_sort value_sort physical keyed ->
  Keyed.UniqueKeySelection key_before keyed normalized ->
  FieldCollectionView (category_sort source) (View.context_sorts (value_context source))
    schema field result pair_sort kind mode pair_sort ->
  (mode = None \/ mode = Some K.RuntimePathMapMap) ->
  View.context_operators (value_context source) operator =
    Some (P.CollectionOperator result pair_sort (Typing.runtime_collection_kind kind)) ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
  List.length normalized = List.length original /\
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient)
    (F.Node operator (map (fun item => fst (snd item)) normalized)) result.
Proof.
  intros Key key_before graph graph_head observed_root_sort exact_key
    source ci ordinal ri category variant entry row binding leaves slots argument
    frames binders parent position canonical projection schema field typed extended
    original selected owner pair_sort key_sort value_sort physical keyed normalized
    result kind mode operator Hplan Hfield Hrefs Hcanonical Hphysical Hkeys Hnormal Hview Hmode Hop Hscope.
  assert (Hcomplete :
    G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
    extended = frames /\
    Forall (@Keyed.EntryChildrenAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas source_string source_integer utf8 payload_limit source extended) selected /\
    Forall (Unkeyed.RegisteredChild value_context ambient source extended) (map snd normalized) /\
    Forall (fun observation => snd observation = pair_sort) (map snd normalized) /\
    List.length normalized = List.length original).
  { eapply Keyed.complete_canonical_and_runtime_pair_selection_retains_all_source_children_and_types; eassumption. }
  destruct Hcomplete as [Hcodec [_ [_ [Htypes [Hsorts Hlength]]]]].
  split; [exact Hcodec|]. split; [exact Hlength|].
  rewrite <- map_map.
  eapply field_modes_and_derived_payload_types_supply_collection_typing;
    [exact Hview|exact Hop|exact Htypes| |exact Hscope].
  destruct Hmode as [Hmode|Hmode]; subst mode; cbn.
  all: rewrite Forall_map; eapply Forall_impl; [|exact Hsorts]; intros observation Hsort; now symmetry.
Qed.

Lemma two_actual_lookups_select_the_same_paired_position : forall A B (left : list A) (right : list B) index a b,
  nth_error left index = Some a -> nth_error right index = Some b ->
  nth_error (combine left right) index = Some (a,b).
Proof.
  intros A B left. induction left as [|first rest IH]; intros [|second tail] [|index] a b Hleft Hright;
    cbn in *; try discriminate.
  - injection Hleft as <-. injection Hright as <-. reflexivity.
  - eapply IH; eassumption.
Qed.

Definition SelectedSourceHandoff source owner frames graph field selected retained :=
  Forall2 (fun chosen argument => exists index reference original_class,
    nth_error (C.field_refs field) index = Some reference /\
    child_adopted source owner frames reference original_class argument (fst (snd chosen)) (snd (snd chosen)) /\
    EG.equiv (EG.uf graph) (fst chosen) original_class) selected retained.

Theorem indexed_arguments_retain_the_same_actual_source_child_conversion :
  forall source owner frames graph symbols field original arguments selected retained kind,
  CompleteChildHandoff source owner frames graph symbols field original arguments ->
  IndexedArguments graph kind original arguments selected retained ->
  SelectedSourceHandoff source owner frames graph field selected retained.
Proof.
  intros source owner frames graph symbols field original arguments selected retained kind
    [Hlength Hsource] Hindexed.
  apply indexed_selection_supplies_each_exact_retained_argument in Hindexed.
  induction Hindexed; constructor; [|exact IHHindexed].
  destruct H as [index [earlier [Hearlier [Hargument [Hvalue Hequiv]]]]].
  pose proof (two_actual_lookups_select_the_same_paired_position _ _ _ _ _ _ _ Hearlier Hargument) as Hpair.
  destruct (Fields.every_right_occurrence_has_its_exact_left_observation _ _ _ _ _ Hsource _ _ Hpair)
    as [reference [Hreference [Hconverted Hoccurrence]]].
  exists index, reference, (fst earlier). split; [exact Hreference|].
  split; [|exact Hequiv].
  destruct x as [chosen_class chosen_value], earlier as [original_class original_value].
  cbn in Hvalue, Hconverted |- *. now subst chosen_value.
Qed.

Theorem canonical_field_adoption_and_semantic_publication_compose :
  forall (StructuralKey Key : Type) compare_key class_key structural_head concrete
    roots chunks emitted structural_graph structural_classes structural_output installed_context binder_roster
    key_before semantic_graph semantic_head exact_key observed_root_sort operations symbols owner
    source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort original selected operator original_arguments retained
    output root symbol physical tasks values stage publication input observe,
  @Adoption.StructuralAdoptionAt S.SourceOwner Grammar Bindings StructuralKey
    compare_key class_key structural_head concrete owner (View.context_owner (value_context source))
    (context source) installed_context (nodes source) (codecs source) (category_sort source)
    (View.context_sorts (value_context source)) limits frames ambient binder_roster
    roots chunks emitted structural_graph structural_classes parent canonical row projection whole structural_output ->
  CanonicalCollectionAt source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort (map snd original) ->
  CompleteChildHandoff source owner extended semantic_graph symbols field original original_arguments ->
  @RuntimeSelection Key key_before semantic_graph semantic_head exact_key observed_root_sort
    (View.context_sorts (value_context source)) kind mode original selected ->
  IndexedArguments semantic_graph kind original original_arguments selected retained ->
  ModePayloadSorts mode payload_sort (map (fun pair => snd (snd pair)) selected) ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  PublishedAggregateAt operations (value_context source) owner semantic_graph semantic_head symbols
    (P.CollectionOperator result element (Typing.runtime_collection_kind kind)) operator retained output root symbol
    (map fst selected) physical mode tasks values stage publication input ->
  G.encode_typed_node (codecs source)
    (RewriteCanonicalFieldReadback.RewriteCanonicalFieldReadback.selected_layout row) whole = Some (snd canonical) /\
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient)
    (F.Node operator (map (fun pair => fst (snd pair)) selected)) result /\
  RetainedArguments semantic_graph original original_arguments selected retained /\
  SelectedSourceHandoff source owner extended semantic_graph field selected retained /\
  ((exists names, Unkeyed.child_support observe (map snd original) = Some names) <->
   (exists names, Unkeyed.child_support observe (map snd selected) = Some names)) /\
  Adoption.finish_adoption tasks values stage = Some input /\
  exists children, Adoption.input_graph input (Adoption.input_root input) =
    Some {| Publish.publication_label := symbol; Publish.publication_children := children |} /\
    List.length children = List.length physical.
Proof.
  intros StructuralKey Key compare_key class_key structural_head concrete
    roots chunks emitted structural_graph structural_classes structural_output installed_context binder_roster
    key_before semantic_graph semantic_head exact_key observed_root_sort operations symbols owner
    source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result element kind mode payload_sort original selected operator original_arguments retained
    output root symbol physical tasks values stage publication input observe
    Hstructural Hcanonical Hhandoff Hnormal Hindexed Hmode Hscope Hpublication.
  pose proof Hpublication as [Hinsertion _ _ _ _].
  pose proof Hinsertion as [_ Hoperator _ _ _ _ _ _].
  split.
  - eapply Adoption.adoption_recovers_the_entire_original_typed_carrier. exact Hstructural.
  - split.
    + eapply source_child_typing_and_exact_normalization_derive_the_collection_type; eassumption.
    + split; [eapply indexed_selection_supplies_each_exact_retained_argument; exact Hindexed|].
      split; [eapply indexed_arguments_retain_the_same_actual_source_child_conversion; eassumption|].
      split; [eapply complete_runtime_selection_preserves_support_completion; exact Hnormal|].
      apply published_aggregates_return_only_the_admitted_semantic_graph in Hpublication.
      exact Hpublication.
Qed.

Definition ActualPair := @Keyed.PairAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas source_string source_integer utf8 payload_limit child_adopted.

Definition PairSyntaxAt source frames owner graph graph_head symbols pair_sort pair_entry
    (selected : (nat * Unkeyed.ChildObservation) * S.Value) :=
  exists symbol operator key_class value_class key_argument value_argument,
    ActualPair source frames owner graph graph_head pair_entry (fst (fst selected)) symbol operator
      key_class value_class key_argument value_argument pair_sort /\
    snd (fst selected) = (F.Node operator (Keyed.EntryValues pair_entry), pair_sort) /\
    snd selected = K.LogicApplication operator [key_argument; value_argument] /\
    symbols symbol operator /\
    Product.Occurrence graph symbols key_class key_argument /\
    Product.Occurrence graph symbols value_class value_argument.

Theorem one_pair_source_witness_supplies_both_the_observation_and_the_actual_argument :
  forall source frames owner graph graph_head symbols pair_sort pair_entry physical argument,
  PairSyntaxAt source frames owner graph graph_head symbols pair_sort pair_entry (physical,argument) ->
  ObservedPair source frames owner graph graph_head pair_sort pair_entry physical /\
  Product.Occurrence graph symbols (fst physical) argument.
Proof.
  intros source frames owner graph graph_head symbols pair_sort pair_entry physical argument
    [symbol [operator [key_class [value_class [key_argument [value_argument
      [Hpair [Hobservation [Hargument [Hsymbol [Hkey Hvalue]]]]]]]]]]].
  split.
  - exists symbol, operator, key_class, value_class, key_argument, value_argument. auto.
  - cbn in Hargument. subst argument.
    pose proof Hpair as [_ _ _ _ _ Hmember _ _].
    econstructor; [exact Hsymbol|exact Hmember|].
    constructor; [exact Hkey|]. constructor; [exact Hvalue|constructor].
Qed.

Theorem complete_pair_syntax_rosters_keep_the_same_child_conversions :
  forall source frames owner graph graph_head symbols pair_sort entries physical arguments,
  List.length physical = List.length arguments ->
  Forall2 (PairSyntaxAt source frames owner graph graph_head symbols pair_sort) entries (combine physical arguments) ->
  Forall2 (ObservedPair source frames owner graph graph_head pair_sort) entries physical /\
  Forall2 (Product.Occurrence graph symbols) (map fst physical) arguments.
Proof.
  intros source frames owner graph graph_head symbols pair_sort entries physical.
  revert entries. induction physical as [|pair physical IH]; intros entries [|argument arguments] Hlength Hsource;
    cbn in Hlength, Hsource; try discriminate.
  - inversion Hsource; subst. split; constructor.
  - inversion Hsource as [|entry tuple tail tuples Hpair Hrest]; subst.
    destruct (one_pair_source_witness_supplies_both_the_observation_and_the_actual_argument
      _ _ _ _ _ _ _ _ _ _ Hpair) as [Hselected Hoccurrence].
    destruct (IH tail arguments ltac:(lia) Hrest) as [Hselecteds Hoccurrences].
    split; cbn; constructor; assumption.
Qed.

Theorem canonical_keyed_pair_adoption_and_semantic_publication_compose :
  forall (StructuralKey Key : Type) compare_key class_key structural_head concrete
    roots chunks emitted structural_graph structural_classes structural_output installed_context binder_roster
    key_before semantic_graph semantic_head exact_key observed_root_sort operations symbols owner
    source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result pair_sort key_sort value_sort kind mode entries chosen physical_pairs keyed normalized operator
    pair_arguments retained output root symbol physical tasks values stage publication input,
  @Adoption.StructuralAdoptionAt S.SourceOwner Grammar Bindings StructuralKey
    compare_key class_key structural_head concrete owner (View.context_owner (value_context source))
    (context source) installed_context (nodes source) (codecs source) (category_sort source)
    (View.context_sorts (value_context source)) limits frames ambient binder_roster
    roots chunks emitted structural_graph structural_classes parent canonical row projection whole structural_output ->
  FieldPlanAt source ci ordinal ri category variant entry row binding leaves slots argument position result ->
  ObservedKeyedField source frames binders parent position canonical ri row projection schema field typed extended
    (Keyed.pair_observations (map snd entries)) ->
  Keyed.MapFieldSelection schema field kind mode (map fst entries) ->
  Keyed.CanonicalPairSelection entries chosen ->
  List.length physical_pairs = List.length pair_arguments ->
  Forall2 (PairSyntaxAt source extended owner semantic_graph semantic_head symbols pair_sort)
    chosen (combine physical_pairs pair_arguments) ->
  @Keyed.ExactPairKeyRoster Key semantic_graph semantic_head observed_root_sort exact_key
    (View.context_sorts (value_context source)) pair_sort key_sort value_sort physical_pairs keyed ->
  Keyed.UniqueKeySelection key_before keyed normalized ->
  FieldCollectionView (category_sort source) (View.context_sorts (value_context source))
    schema field result pair_sort kind mode pair_sort ->
  IndexedArguments semantic_graph kind physical_pairs pair_arguments (Keyed.RuntimePayload normalized) retained ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  PublishedAggregateAt operations (value_context source) owner semantic_graph semantic_head symbols
    (P.CollectionOperator result pair_sort (Typing.runtime_collection_kind kind)) operator retained output root symbol
    (map fst (Keyed.RuntimePayload normalized)) physical mode tasks values stage publication input ->
  G.encode_typed_node (codecs source)
    (RewriteCanonicalFieldReadback.RewriteCanonicalFieldReadback.selected_layout row) whole = Some (snd canonical) /\
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient)
    (F.Node operator (map (fun pair => fst (snd pair)) normalized)) result /\
  Forall2 (Product.Occurrence semantic_graph symbols) (map fst (Keyed.RuntimePayload normalized)) retained /\
  Adoption.finish_adoption tasks values stage = Some input /\
  exists children, Adoption.input_graph input (Adoption.input_root input) =
    Some {| Publish.publication_label := symbol; Publish.publication_children := children |} /\
    List.length children = List.length physical.
Proof.
  intros StructuralKey Key compare_key class_key structural_head concrete
    roots chunks emitted structural_graph structural_classes structural_output installed_context binder_roster
    key_before semantic_graph semantic_head exact_key observed_root_sort operations symbols owner
    source ci ordinal ri category variant entry row projection binding
    leaves slots argument parent position canonical schema field typed whole extended frames binders
    result pair_sort key_sort value_sort kind mode entries chosen physical_pairs keyed normalized operator
    pair_arguments retained output root symbol physical tasks values stage publication input
    Hstructural Hplan Hfield Hshape Hcanonical Hlength Hpairs Hkeys Hnormal Hview Hindexed Hscope Hpublication.
  assert (Hmode : mode = None \/ mode = Some K.RuntimePathMapMap) by (destruct Hshape; auto).
  pose proof Hshape as Hreferences.
  apply Keyed.map_field_selection_retains_the_complete_ordered_pair_references in Hreferences.
  destruct (complete_pair_syntax_rosters_keep_the_same_child_conversions
    _ _ _ _ _ _ _ _ _ _ Hlength Hpairs) as [Hselected Hoccurrences].
  pose proof Hpublication as [[_ Hoperator _ _ _ _ _ _] _ _ _ _].
  split; [eapply Adoption.adoption_recovers_the_entire_original_typed_carrier; exact Hstructural|].
  split.
  - assert (Htyped :
      G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
      List.length normalized = List.length entries /\
      T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
        (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient)
        (F.Node operator (map (fun pair => fst (snd pair)) normalized)) result).
    { eapply keyed_field_conversion_uses_the_actual_binary_source_entries; eassumption. }
    tauto.
  - split.
    + eapply retained_arguments_preserve_the_actual_ordered_physical_occurrences; [exact Hoccurrences|].
      eapply indexed_selection_supplies_each_exact_retained_argument. exact Hindexed.
    + apply published_aggregates_return_only_the_admitted_semantic_graph in Hpublication. exact Hpublication.
Qed.

End CanonicalSource.

Definition fixture_category_sorts category := if Nat.eqb category 7 then Some 10 else None.
Definition fixture_element kind := match kind with D.MapKind | D.PathMapKind => 33 | _ => 10 end.
Definition fixture_key kind := match kind with D.MapKind | D.PathMapKind => Some 10 | _ => None end.
Definition fixture_sorts kind :=
  [(10,D.Syntax); (33,D.Product [10;10]); (40,D.Collection kind (fixture_key kind) (fixture_element kind))].
Definition fixture_context kind := View.Build_SourceContext RewriteKeyedFieldCorrespondence.NativeBase.native_fixture_owner
  (fixture_sorts kind) [] (fun operator => if Nat.eqb operator 77 then
    Some (P.CollectionOperator 40 (fixture_element kind) (Typing.runtime_collection_kind kind)) else None)
  (fun _ _ => False).

Example all_unkeyed_collection_kinds_keep_empty_and_repeated_source_fields : forall kind references,
  Unkeyed.UnkeyedDeclared kind ->
  FieldCollectionView fixture_category_sorts (fixture_sorts kind)
    (Q.SchemaCollection (Typing.runtime_collection_kind kind) None 7)
    (Unkeyed.collection_field (Typing.runtime_collection_kind kind) references)
    40 10 kind None 10.
Proof.
  intros kind references Hkind. constructor; [exact Hkind|reflexivity|].
  destruct Hkind as [Hkind|[Hkind|Hkind]]; subst kind; reflexivity.
Qed.

Example both_keyed_collection_kinds_keep_actual_binary_entry_roles : forall kind entries,
  (kind = D.MapKind \/ kind = D.PathMapKind) ->
  FieldCollectionView fixture_category_sorts (fixture_sorts kind)
    (Q.SchemaCollection (Typing.runtime_collection_kind kind) (Some 7) 7)
    (Keyed.collection_field (Typing.runtime_collection_kind kind) entries)
    40 33 kind (match kind with D.PathMapKind => Some K.RuntimePathMapMap | _ => None end) 33.
Proof.
  intros kind entries Hkind. eapply field_keyed_collection with (key := 10) (value := 10);
    try reflexivity; [exact Hkind|].
  destruct Hkind as [Hkind|Hkind]; subst kind; reflexivity.
Qed.

Example all_three_pathmap_modes_keep_their_actual_source_field : forall mode keys entries,
  FieldCollectionView fixture_category_sorts (fixture_sorts D.PathMapKind) (Q.SchemaPathMap 7 7)
    (match mode with K.RuntimePathMapNeutral => Keyed.neutral_field |
      K.RuntimePathMapSet => Keyed.set_field keys | K.RuntimePathMapMap => Keyed.map_field entries end)
    40 33 D.PathMapKind (Some mode) (match mode with K.RuntimePathMapSet => 10 | _ => 33 end).
Proof. intros. eapply field_pathmap with (key := 10) (value := 10); reflexivity. Qed.

Example each_empty_unkeyed_collection_types_without_an_authored_term_arena : forall kind,
  Unkeyed.UnkeyedDeclared kind ->
  T.RegisteredTyped (fixture_sorts kind) (Typing.OperatorNodeContract (fixture_context kind))
    (View.literal_sorts (fixture_context kind)) [] (F.Node 77 []) 40.
Proof.
  intros kind Hkind.
  change (T.RegisteredTyped (View.context_sorts (fixture_context kind))
    (Typing.OperatorNodeContract (fixture_context kind))
    (View.literal_sorts (fixture_context kind)) [] (F.Node 77 (map fst ([] : list Unkeyed.ChildObservation))) 40).
  eapply field_modes_and_derived_payload_types_supply_collection_typing with
    (schema := Q.SchemaCollection (Typing.runtime_collection_kind kind) None 7)
    (field := Unkeyed.collection_field (Typing.runtime_collection_kind kind) []) (mode := None) (payload_sort := 10).
  - apply all_unkeyed_collection_kinds_keep_empty_and_repeated_source_fields. exact Hkind.
  - destruct Hkind as [Hkind|[Hkind|Hkind]]; subst kind; reflexivity.
  - constructor.
  - constructor.
  - constructor.
Qed.

Example an_exact_collection_head_cannot_be_replaced_with_a_product_head : forall sort element kind product_sort,
  collection_head sort element kind <> Product.product_head product_sort.
Proof. discriminate. Qed.

Example a_list_cannot_reorder_two_actual_source_positions :
  ~ SourceOccurrenceSelection D.ListKind 2 [1;0].
Proof. discriminate. Qed.

Example an_explicit_map_cannot_drop_one_original_pair :
  ~ SourceOccurrenceSelection D.MapKind 2 [0].
Proof. intros Hselection. apply Permutation_length in Hselection. discriminate. Qed.

Example late_failure_still_refuses_a_complete_aggregate_result : forall failure,
  @Adoption.finish_adoption Adoption.PublishedInput [] [5] (Calls.Error failure) = None.
Proof. reflexivity. Qed.

Definition publication_fixture_graph := EG.mkEGraph Product.identity_union_find (fun class =>
  match class with 0 => [(1, [])] | 1 => [(2, [0])] | _ => [] end).
Definition publication_fixture_heads symbol :=
  if Nat.eqb symbol 1 then Some (Product.boolean_head 10 true) else
  if Nat.eqb symbol 2 then Some (collection_head 40 10 K.AdmissionList) else None.
Definition publication_fixture_symbols symbol operator :=
  (symbol = 1 /\ operator = 61) \/ (symbol = 2 /\ operator = 77).
Definition publication_fixture_operations : P.PhysicalOperations := {|
  P.splice_children := fun _ _ _ => False;
  P.collection_elements := fun _ _ _ _ => False;
  P.product_factors := fun _ _ _ => False;
  P.canonical_children := fun _ _ _ _ => False;
  P.insert_node := fun declared children output =>
    declared = P.CollectionOperator 40 10 K.AdmissionList /\ output = K.LogicApplication 77 children
|}.

Lemma the_semantic_fixture_has_its_actual_leaf_and_collection_nodes :
  Product.NodeMember publication_fixture_graph 0 1 [] /\
  Product.NodeMember publication_fixture_graph 1 2 [0].
Proof. split; apply Product.an_exact_stored_node_supplies_membership; now left. Qed.

Lemma the_semantic_fixture_has_its_actual_child_and_output_occurrences :
  Product.Occurrence publication_fixture_graph publication_fixture_symbols 0 (K.LogicApplication 61 []) /\
  Product.Occurrence publication_fixture_graph publication_fixture_symbols 1
    (K.LogicApplication 77 [K.LogicApplication 61 []]).
Proof.
  destruct the_semantic_fixture_has_its_actual_leaf_and_collection_nodes as [Hleaf Hroot].
  assert (Hchild : Product.Occurrence publication_fixture_graph publication_fixture_symbols 0 (K.LogicApplication 61 [])).
  { econstructor; [left; split; reflexivity|exact Hleaf|constructor]. }
  split; [exact Hchild|]. econstructor; [right; split; reflexivity|exact Hroot|].
  constructor; [exact Hchild|constructor].
Qed.

Lemma the_semantic_fixture_publishes_exact_heads_with_distinct_target_coordinates :
  Adoption.InputAdmissionAt publication_fixture_graph Adoption.fixture_publication 1 Adoption.fixture_input.
Proof.
  constructor.
  - intros [|[|class]] node Hnode; cbn in Hnode; try discriminate; injection Hnode as <-;
      apply Product.an_exact_stored_node_supplies_membership; now left.
  - intros class Hreach. apply Adoption.the_fixture_reaches_exactly_its_two_original_classes in Hreach.
    destruct Hreach as [Hequal|Hequal]; subst class; eexists; reflexivity.
  - exists Adoption.fixture_projection. split; [reflexivity|]. split; [reflexivity|].
    intros target node Hnode. unfold Adoption.fixture_input, Adoption.input_graph, Adoption.fixture_target in Hnode.
    destruct (Nat.eqb target 7) eqn:Hseven.
    + apply Nat.eqb_eq in Hseven. subst target. exists 0. reflexivity.
    + destruct (Nat.eqb target 9) eqn:Hnine; [|discriminate].
      apply Nat.eqb_eq in Hnine. subst target. exists 1. reflexivity.
Qed.

Theorem actual_collection_insertion_and_exact_publication_have_an_inhabited_composition :
  PublishedAggregateAt publication_fixture_operations (fixture_context D.ListKind)
    NativeBase.native_fixture_owner publication_fixture_graph publication_fixture_heads publication_fixture_symbols
    (P.CollectionOperator 40 10 K.AdmissionList) 77 [K.LogicApplication 61 []]
    (K.LogicApplication 77 [K.LogicApplication 61 []]) 1 2 [0] [0] None
    [] [1] (Calls.Value (Publish.Proven Adoption.fixture_input)) Adoption.fixture_publication Adoption.fixture_input.
Proof.
  destruct the_semantic_fixture_has_its_actual_child_and_output_occurrences as [Hchild Hroot].
  constructor; try reflexivity.
  - constructor; try reflexivity.
    + exists (collection_head 40 10 K.AdmissionList). split; [reflexivity|]. split.
      * constructor; unfold Bytes.U32Fits, Bytes.WordFits; vm_compute; reflexivity.
      * split; [vm_compute; reflexivity|].
        constructor; [vm_compute; reflexivity|]. constructor; [|constructor].
        unfold Bytes.LengthFits, Bytes.WordFits. vm_compute. reflexivity.
    + exists [K.LogicApplication 61 []]. split; [split; reflexivity|].
      split; [constructor; [exact Hchild|constructor]|intros; reflexivity].
    + exact Hroot.
    + exact (proj2 the_semantic_fixture_has_its_actual_leaf_and_collection_nodes).
    + constructor; [exact Hchild|constructor].
    + constructor. discriminate.
  - exact the_semantic_fixture_publishes_exact_heads_with_distinct_target_coordinates.
Qed.

Example the_actual_collection_publication_returns_the_renumbered_root_and_child :
  Adoption.finish_adoption [] [1] (Calls.Value (Publish.Proven Adoption.fixture_input)) = Some Adoption.fixture_input /\
  Adoption.input_root Adoption.fixture_input = 9 /\
  Adoption.input_graph Adoption.fixture_input 9 =
    Some {| Publish.publication_label := 2; Publish.publication_children := [7] |}.
Proof. repeat split; reflexivity. Qed.

End RewriteAggregateAdoption.
