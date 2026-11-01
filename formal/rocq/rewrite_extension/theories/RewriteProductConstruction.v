From Stdlib Require Import List Bool PeanoNat ZArith Lia.
From RuntimeGrammar Require Import AuthoredSourceImage.
From IntegratedRewrite Require Import RewriteFamilyDescriptors RewriteFieldOccurrences.
Import ListNotations.
Module A := AuthoredSourceImage.AuthoredSourceImage.
Module P := A.T.
Module S := P.S.
Module K := P.K.
Module C := P.C.
Module D := RewriteFamilyDescriptors.RewriteFamilyDescriptors.
Module Fields := RewriteFieldOccurrences.RewriteFieldOccurrences.

Module RewriteProductConstruction.

Definition ProductDeclaration (sorts : K.RuntimeSortTable) sort factors :=
  nth_error sorts sort = Some (K.RuntimeProduct factors) /\ factors <> [] /\
  Forall (fun factor => exists shape, nth_error sorts factor = Some shape) factors.

Definition PriorFactor (arena : S.Arena) parent reference expected :=
  reference < parent /\ exists node,
    nth_error (S.terms arena) reference = Some node /\ S.node_sort node = expected.

Record SourceProductAt (sorts : K.RuntimeSortTable) (construction_sorts : P.SortTable)
    (arena : S.Arena) root sort references factors : Prop := {
  product_source_node : nth_error (S.terms arena) root = Some
    {| S.node_sort := sort; S.node_form := S.SourceProduct references |};
  product_declaration : ProductDeclaration sorts sort factors;
  product_construction_row : nth_error construction_sorts sort = Some (P.ProductSort factors);
  product_children : Forall2 (PriorFactor arena root) references factors
}.

Theorem admitted_product_uses_the_complete_kernel_contract :
  forall sorts construction_sorts arena root sort references factors,
  SourceProductAt sorts construction_sorts arena root sort references factors ->
  K.runtime_operator_signature sorts (K.RuntimeProductNode sort) = Some
    {| K.runtime_result_sort := sort; K.runtime_child_contract := K.FixedChildren factors |}.
Proof.
  intros sorts construction_sorts arena root sort references factors [_ [Hrow _] _ _].
  now apply K.product_signature_preserves_all_product_factors.
Qed.

Theorem successful_product_signature_has_exactly_one_factor_roster :
  forall sorts sort left right,
  K.runtime_operator_signature sorts (K.RuntimeProductNode sort) = Some
    {| K.runtime_result_sort := sort; K.runtime_child_contract := K.FixedChildren left |} ->
  nth_error sorts sort = Some (K.RuntimeProduct right) -> left = right.
Proof.
  intros sorts sort left right Hsignature Hrow.
  pose proof (K.product_signature_preserves_all_product_factors _ _ _ Hrow). congruence.
Qed.

Theorem nonproduct_runtime_rows_have_no_product_signature : forall sorts sort shape,
  nth_error sorts sort = Some shape ->
  (forall factors, shape <> K.RuntimeProduct factors) ->
  K.runtime_operator_signature sorts (K.RuntimeProductNode sort) = None.
Proof.
  intros sorts sort shape Hrow Hother. simpl. rewrite Hrow.
  destruct shape; try reflexivity. exfalso. eapply Hother. reflexivity.
Qed.

Theorem unknown_runtime_rows_have_no_product_signature : forall sorts sort,
  nth_error sorts sort = None ->
  K.runtime_operator_signature sorts (K.RuntimeProductNode sort) = None.
Proof. intros sorts sort Hmissing. simpl. now rewrite Hmissing. Qed.

Theorem source_admission_rejects_empty_products : forall sorts,
  forall sort, ~ ProductDeclaration sorts sort [].
Proof. intros sorts sort [_ [Hempty _]]. apply Hempty. reflexivity. Qed.

Theorem source_admission_requires_each_factor_sort : forall sorts sort factors index factor,
  ProductDeclaration sorts sort factors -> nth_error factors index = Some factor ->
  exists shape, nth_error sorts factor = Some shape.
Proof.
  intros sorts sort factors index factor [_ [_ Hregistered]] Hfactor.
  apply Forall_forall with (x := factor) in Hregistered; [exact Hregistered|].
  now apply nth_error_In in Hfactor.
Qed.

Theorem product_children_have_exact_declared_arity :
  forall sorts construction_sorts arena root sort references factors,
  SourceProductAt sorts construction_sorts arena root sort references factors ->
  length references = length factors.
Proof. intros sorts construction_sorts arena root sort references factors [_ _ _ Hchildren].
  now apply Forall2_length in Hchildren. Qed.

Theorem every_product_position_retains_its_source_reference_and_sort :
  forall sorts construction_sorts arena root sort references factors index factor,
  SourceProductAt sorts construction_sorts arena root sort references factors ->
  nth_error factors index = Some factor ->
  exists reference node,
    nth_error references index = Some reference /\ reference < root /\
    nth_error (S.terms arena) reference = Some node /\ S.node_sort node = factor.
Proof.
  intros sorts construction_sorts arena root sort references factors index factor
    [_ _ _ Hchildren] Hfactor.
  destruct (Fields.every_right_occurrence_has_its_exact_left_observation _ _ _ _ _
    Hchildren index factor Hfactor) as [reference [Hreference [Hprior [node [Hnode Hsort]]]]].
  exists reference, node. repeat split; assumption.
Qed.

Theorem fixed_product_sources_determine_references_sort_and_factors :
  forall sorts construction_sorts arena root left_sort left_refs left_factors right_sort right_refs right_factors,
  SourceProductAt sorts construction_sorts arena root left_sort left_refs left_factors ->
  SourceProductAt sorts construction_sorts arena root right_sort right_refs right_factors ->
  left_sort = right_sort /\ left_refs = right_refs /\ left_factors = right_factors.
Proof.
  intros sorts construction_sorts arena root left_sort left_refs left_factors right_sort right_refs right_factors
    [Hleft [Hlrow _] _ _] [Hright [Hrrow _] _ _].
  assert (left_sort = right_sort /\ left_refs = right_refs) by (split; congruence).
  destruct H as [-> ->]. repeat split; try reflexivity; congruence.
Qed.

Theorem product_fields_refuse_wrong_arity :
  forall sorts construction_sorts arena root sort references factors,
  length references <> length factors ->
  ~ SourceProductAt sorts construction_sorts arena root sort references factors.
Proof.
  intros sorts construction_sorts arena root sort references factors Hwrong Hadmitted.
  apply Hwrong. eapply product_children_have_exact_declared_arity; eauto.
Qed.

Theorem product_fields_refuse_wrong_child_sorts :
  forall sorts construction_sorts arena root sort references factors index reference factor node,
  nth_error references index = Some reference -> nth_error factors index = Some factor ->
  nth_error (S.terms arena) reference = Some node -> S.node_sort node <> factor ->
  ~ SourceProductAt sorts construction_sorts arena root sort references factors.
Proof.
  intros sorts construction_sorts arena root sort references factors index reference factor node
    Hreference Hfactor Hnode Hwrong Hadmitted.
  destruct (every_product_position_retains_its_source_reference_and_sort _ _ _ _ _ _ _ _ _ Hadmitted Hfactor)
    as [actual [found [Hactual [_ [Hfound Hsort]]]]].
  change (@nth_error nat references index = Some actual) in Hactual.
  rewrite Hreference in Hactual. injection Hactual as Hequal. subst actual.
  rewrite Hnode in Hfound. injection Hfound as Hequal. subst found. contradiction.
Qed.

Theorem product_fields_refuse_forward_references :
  forall sorts construction_sorts arena root sort references factors index reference factor,
  nth_error references index = Some reference -> nth_error factors index = Some factor ->
  root <= reference -> ~ SourceProductAt sorts construction_sorts arena root sort references factors.
Proof.
  intros sorts construction_sorts arena root sort references factors index reference factor
    Hreference Hfactor Hforward Hadmitted.
  destruct (every_product_position_retains_its_source_reference_and_sort _ _ _ _ _ _ _ _ _ Hadmitted Hfactor)
    as [actual [node [Hactual [Hprior _]]]].
  change (@nth_error nat references index = Some actual) in Hactual.
  rewrite Hreference in Hactual. injection Hactual as Hequal. subst actual. lia.
Qed.

Theorem source_product_supplies_the_existing_construction_case :
  forall sorts construction_sorts arena root sort references factors,
  SourceProductAt sorts construction_sorts arena root sort references factors ->
  P.SourceApply construction_sorts arena root
    (P.shape (P.ProductOperator sort) references [] None None).
Proof. intros sorts construction_sorts arena root sort references factors [Hsource _ _ _].
  now apply P.source_product. Qed.

Definition product_image sort references :=
  {| A.image_sort := sort;
     A.image_form := A.ImageApply (P.shape (P.ProductOperator sort) references [] None None) |}.

Theorem source_product_checks_against_its_exact_image_node :
  forall sorts construction_sorts arena root sort references factors,
  SourceProductAt sorts construction_sorts arena root sort references factors ->
  A.check_node construction_sorts arena root
    {| S.node_sort := sort; S.node_form := S.SourceProduct references |}
    (product_image sort references) = true.
Proof.
  intros sorts construction_sorts arena root sort references factors [Hsource Hdeclaration Hrow Hchildren].
  assert (Hsort : sort < length construction_sorts).
  { apply nth_error_Some. rewrite Hrow. discriminate. }
  assert (Hall : Forall (fun reference => reference < root) references).
  { clear Hsource Hdeclaration Hrow Hsort.
    induction Hchildren; [constructor|].
    constructor; [exact (proj1 H)|exact IHHchildren]. }
  assert (Hprior : forallb (fun reference => reference <? root) references = true).
  { apply forallb_forall. intros reference Hin.
    apply Nat.ltb_lt. now apply Forall_forall with (x := reference) in Hall. }
  unfold A.check_node, A.expected_node, product_image. cbn [S.node_sort A.expected_form S.node_form].
  rewrite (proj2 (Nat.ltb_lt _ _) Hsort).
  cbn [option_map].
  rewrite (proj2 (A.exact_eqb_spec _ _ _ _) eq_refl).
  cbn [A.check_references A.nonempty_map_sources A.image_references A.image_slots
    P.apply_arguments P.apply_slots P.apply_remainder P.shape].
  change (forallb (fun reference : nat => reference <? root) references && true = true).
  now rewrite Hprior.
Qed.

Theorem a_product_image_cannot_reorder_a_fixed_source :
  forall sorts construction_sorts arena root sort references factors changed,
  SourceProductAt sorts construction_sorts arena root sort references factors -> changed <> references ->
  A.check_node construction_sorts arena root
    {| S.node_sort := sort; S.node_form := S.SourceProduct references |}
    (product_image sort changed) = false.
Proof.
  intros sorts construction_sorts arena root sort references factors changed Hsource Hdifferent.
  pose proof (source_product_checks_against_its_exact_image_node _ _ _ _ _ _ _ Hsource) as Hexact.
  destruct (A.check_node construction_sorts arena root
    {| S.node_sort := sort; S.node_form := S.SourceProduct references |}
    (product_image sort changed)) eqn:Hchanged; [|reflexivity].
  pose proof (A.checked_node_is_unique _ _ _ _ _ _ Hexact Hchanged) as Hequal.
  unfold product_image, P.shape in Hequal. injection Hequal as Hreferences.
  exfalso. apply Hdifferent. symmetry. exact Hreferences.
Qed.

Theorem admitted_product_dispatch_preserves_the_ordered_requests :
  forall sorts construction_sorts arena root sort references factors operations activation environment rest values,
  SourceProductAt sorts construction_sorts arena root sort references factors ->
  P.TaskStep construction_sorts operations arena activation (P.Evaluate root environment :: rest) values
    (P.evaluate_requests (P.requests environment references) ++
      P.FinishApply (P.shape (P.ProductOperator sort) references [] None None)
        environment (length values) :: rest) values.
Proof.
  intros. apply P.step_expand_apply with
    (application := P.shape (P.ProductOperator sort) references [] None None).
  eapply source_product_supplies_the_existing_construction_case; eauto.
Qed.

Definition ProductCanonicalIdentity operations sort := forall before after,
  P.canonical_children operations (P.ProductOperator sort) None before after <-> after = before.

Lemma product_argument_segments_preserve_every_position :
  forall operations arena sort references values segments,
  P.ArgumentSegments operations arena (P.ProductOperator sort) references values segments ->
  segments = map C.SegmentElement values /\ length references = length values.
Proof.
  intros operations arena sort references values segments Hsegments. induction Hsegments.
  - split; reflexivity.
  - destruct IHHsegments as [-> Hlength]. split; [reflexivity|simpl; lia].
  - discriminate.
Qed.

Lemma product_argument_segments_exist_at_exact_arity :
  forall operations arena sort references values,
  length references = length values ->
  P.ArgumentSegments operations arena (P.ProductOperator sort) references values
    (map C.SegmentElement values).
Proof.
  intros operations arena sort references. induction references as [|reference references IH];
    intros [|value values] Hlength; simpl in Hlength; try discriminate.
  - constructor.
  - constructor; [reflexivity|]. apply IH. lia.
Qed.

Lemma flatten_product_elements_retains_the_exact_vector : forall values : list S.Value,
  C.flatten_segments (map C.SegmentElement values) = values.
Proof. induction values; simpl; congruence. Qed.

Theorem product_build_inserts_its_exact_ordered_arguments :
  forall operations arena activation environment sort references arguments output,
  ProductCanonicalIdentity operations sort ->
  P.BuildApply operations arena activation environment
    (P.shape (P.ProductOperator sort) references [] None None) arguments output ->
  length references = length arguments /\
  P.insert_node operations (P.ProductOperator sort) arguments output.
Proof.
  intros operations arena activation environment sort references arguments output Hidentity Hbuild.
  inversion Hbuild as [arguments' slots segments remainder canonical output' Hslots Hsegments Hremainder Hcanonical Hinsertion]; subst.
  cbn [P.apply_slots P.apply_arguments P.apply_operator P.apply_remainder P.apply_mode P.shape] in *.
  inversion Hslots; subst. inversion Hremainder; subst.
  destruct (product_argument_segments_preserve_every_position _ _ _ _ _ _ Hsegments) as [-> Hlength].
  rewrite flatten_product_elements_retains_the_exact_vector in Hcanonical.
  cbn in Hcanonical. rewrite app_nil_r in Hcanonical.
  apply Hidentity in Hcanonical. subst canonical. auto.
Qed.

Theorem exact_product_arguments_supply_existing_build_apply :
  forall operations arena activation environment sort references arguments output,
  length references = length arguments -> ProductCanonicalIdentity operations sort ->
  P.insert_node operations (P.ProductOperator sort) arguments output ->
  P.BuildApply operations arena activation environment
    (P.shape (P.ProductOperator sort) references [] None None) arguments output.
Proof.
  intros operations arena activation environment sort references arguments output Hlength Hidentity Hinsertion.
  eapply P.build_apply with (slots := []) (segments := map C.SegmentElement arguments)
    (remainder := []) (canonical := arguments).
  - constructor.
  - now apply product_argument_segments_exist_at_exact_arity.
  - constructor.
  - cbn [P.apply_operator P.apply_mode P.shape].
    rewrite flatten_product_elements_retains_the_exact_vector, app_nil_r.
    apply Hidentity. reflexivity.
  - exact Hinsertion.
Qed.

Theorem admitted_product_instantiates_through_existing_child_construction :
  forall sorts construction_sorts arena root sort references factors operations activation environment arguments output,
  SourceProductAt sorts construction_sorts arena root sort references factors ->
  Forall2 (fun reference value => P.SourceInstantiation construction_sorts operations arena activation
    reference environment value) references arguments ->
  ProductCanonicalIdentity operations sort ->
  P.insert_node operations (P.ProductOperator sort) arguments output ->
  P.SourceInstantiation construction_sorts operations arena activation root environment output.
Proof.
  intros sorts construction_sorts arena root sort references factors operations activation environment arguments output
    Hsource Hchildren Hidentity Hinsertion.
  eapply P.instantiate_apply with
    (application := P.shape (P.ProductOperator sort) references [] None None) (arguments := arguments).
  - eapply source_product_supplies_the_existing_construction_case; eauto.
  - cbn [P.apply_arguments P.shape]. unfold P.requests.
    clear Hsource Hidentity Hinsertion.
    induction Hchildren; simpl; constructor; assumption.
  - apply exact_product_arguments_supply_existing_build_apply; try assumption.
    now apply Forall2_length in Hchildren.
Qed.

Definition KeyedPair sorts pair key := exists value,
  nth_error sorts pair = Some (K.RuntimeProduct [key; value]).

Theorem keyed_pair_admission_remains_binary : forall sorts pair key factors,
  KeyedPair sorts pair key -> nth_error sorts pair = Some (K.RuntimeProduct factors) ->
  length factors = 2 /\ nth_error factors 0 = Some key.
Proof. intros sorts pair key factors [value Hpair] Hrow.
  assert (factors = [key; value]) by congruence. subst. auto. Qed.

Theorem three_factor_products_do_not_satisfy_keyed_pair_admission :
  forall sorts product first second third key,
  nth_error sorts product = Some (K.RuntimeProduct [first; second; third]) ->
  ~ KeyedPair sorts product key.
Proof. intros sorts product first second third key Hrow [value Hpair]. congruence. Qed.

Definition fixture_sorts : K.RuntimeSortTable :=
  [K.RuntimeSyntax (Some 0); K.RuntimeSyntax (Some 1); K.RuntimeSyntax (Some 2);
   K.RuntimeProduct [0; 1; 2]; K.RuntimeProduct [0]; K.RuntimeProduct [0; 0; 1]].
Definition fixture_construction_sorts : P.SortTable :=
  [P.OtherSort; P.OtherSort; P.OtherSort;
   P.ProductSort [0; 1; 2]; P.ProductSort [0]; P.ProductSort [0; 0; 1]].
Definition fixture_arena : S.Arena :=
  {| S.variables := [];
     S.terms := [
       {| S.node_sort := 0; S.node_form := S.SourceLiteral (S.BooleanLiteral true) |};
       {| S.node_sort := 0; S.node_form := S.SourceLiteral (S.BooleanLiteral false) |};
       {| S.node_sort := 1; S.node_form := S.SourceLiteral (S.IntegerLiteral 7) |};
       {| S.node_sort := 2; S.node_form := S.SourceLiteral (S.StringLiteral [65]) |};
       {| S.node_sort := 3; S.node_form := S.SourceProduct [0; 2; 3] |};
       {| S.node_sort := 4; S.node_form := S.SourceProduct [0] |};
       {| S.node_sort := 5; S.node_form := S.SourceProduct [0; 0; 2] |};
       {| S.node_sort := 5; S.node_form := S.SourceProduct [1; 0; 2] |};
       {| S.node_sort := 5; S.node_form := S.SourceProduct [0; 1; 2] |}];
     S.premises := []; S.premise_roots := [] |}.

Example unary_source_product_is_admitted :
  SourceProductAt fixture_sorts fixture_construction_sorts fixture_arena 5 4 [0] [0].
Proof.
  constructor; try reflexivity.
  - split; [reflexivity|]. split; [discriminate|]. constructor; [eexists; reflexivity|constructor].
  - constructor; [split; [lia|eexists; split; reflexivity]|constructor].
Qed.

Example three_factor_source_product_is_admitted :
  SourceProductAt fixture_sorts fixture_construction_sorts fixture_arena 4 3 [0; 2; 3] [0; 1; 2].
Proof.
  constructor; try reflexivity.
  - split; [reflexivity|]. split; [discriminate|].
    repeat constructor; eexists; reflexivity.
  - repeat constructor; try lia; eexists; split; reflexivity.
Qed.

Example repeated_product_references_remain_separate_positions :
  SourceProductAt fixture_sorts fixture_construction_sorts fixture_arena 6 5 [0; 0; 2] [0; 0; 1].
Proof.
  constructor; try reflexivity.
  - split; [reflexivity|]. split; [discriminate|]. repeat constructor; eexists; reflexivity.
  - repeat constructor; try lia; eexists; split; reflexivity.
Qed.

Example differently_ordered_same_sort_source_products_are_both_admitted :
  SourceProductAt fixture_sorts fixture_construction_sorts fixture_arena 7 5 [1; 0; 2] [0; 0; 1] /\
  SourceProductAt fixture_sorts fixture_construction_sorts fixture_arena 8 5 [0; 1; 2] [0; 0; 1].
Proof.
  split; constructor; try reflexivity.
  - split; [reflexivity|]. split; [discriminate|]. repeat constructor; eexists; reflexivity.
  - repeat constructor; try lia; eexists; split; reflexivity.
  - split; [reflexivity|]. split; [discriminate|]. repeat constructor; eexists; reflexivity.
  - repeat constructor; try lia; eexists; split; reflexivity.
Qed.

Example changed_same_sort_product_image_is_refused :
  A.check_node fixture_construction_sorts fixture_arena 8
    {| S.node_sort := 5; S.node_form := S.SourceProduct [0; 1; 2] |}
    (product_image 5 [1; 0; 2]) = false.
Proof. reflexivity. Qed.

Example kernel_shape_lookup_does_not_replace_source_admission :
  K.runtime_operator_signature [K.RuntimeProduct []] (K.RuntimeProductNode 0) =
    Some {| K.runtime_result_sort := 0; K.runtime_child_contract := K.FixedChildren [] |} /\
  ~ ProductDeclaration [K.RuntimeProduct []] 0 [].
Proof. split; [reflexivity|apply source_admission_rejects_empty_products]. Qed.

End RewriteProductConstruction.
