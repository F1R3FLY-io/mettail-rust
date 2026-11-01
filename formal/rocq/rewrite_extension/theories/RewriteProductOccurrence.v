From Stdlib Require Import Strings.Ascii Strings.String NArith List Bool PeanoNat Lia.
From Dovetail.EGraph Require Import EGraphCongruence.
From IntegratedRewrite Require Import RewriteProductConstruction RewriteNativeLiteralTyping.
Import ListNotations.
Module EG := EGraphCongruence.
Module Build := RewriteProductConstruction.RewriteProductConstruction.
Module Native := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.
Module View := RewriteSourceValueView.RewriteSourceValueView.
Module P := RewriteSourceValueView.P.
Module S := P.S.
Module K := P.K.
Module T := RewriteSourceValueView.T.
Module F := RewriteSourceValueView.F.
Module D := RewriteSourceValueView.D.
Module Bytes := RewriteProjectionBytes.RewriteProjectionBytes.
Module Material := RewriteProjectionBytes.M.

Module RewriteProductOccurrence.

Definition representatives graph := map (EG.find (EG.uf graph)).

Definition NodeMember graph output symbol supplied := exists stored,
  In (symbol, stored) (EG.nodes graph (EG.find (EG.uf graph) output)) /\
  representatives graph stored = representatives graph supplied.

Theorem representative_vectors_retain_exact_length : forall graph left right,
  representatives graph left = representatives graph right -> length left = length right.
Proof.
  intros graph left right Hequal.
  apply (f_equal (@length nat)) in Hequal.
  unfold representatives in Hequal. now rewrite !length_map in Hequal.
Qed.

Theorem representative_vectors_retain_each_position : forall graph left right index a b,
  representatives graph left = representatives graph right ->
  nth_error left index = Some a -> nth_error right index = Some b ->
  EG.equiv (EG.uf graph) a b.
Proof.
  intros graph left right index a b Hequal Hleft Hright.
  apply (f_equal (fun values => nth_error values index)) in Hequal.
  unfold representatives in Hequal. rewrite !nth_error_map, Hleft, Hright in Hequal.
  injection Hequal. intros. assumption.
Qed.

Theorem equal_representative_vectors_supply_existing_argument_congruence : forall graph left right,
  representatives graph left = representatives graph right -> EG.args_equiv (EG.uf graph) left right.
Proof.
  intros graph left right Hequal. split.
  - eapply representative_vectors_retain_exact_length; eauto.
  - intros. eapply representative_vectors_retain_each_position; eauto.
Qed.

Theorem node_membership_retains_an_actual_head_and_exact_arity : forall graph output symbol supplied,
  NodeMember graph output symbol supplied -> exists stored,
  In (symbol, stored) (EG.nodes graph (EG.find (EG.uf graph) output)) /\
  length stored = length supplied /\ EG.args_equiv (EG.uf graph) stored supplied.
Proof.
  intros graph output symbol supplied [stored [Hmember Hequal]]. exists stored.
  split; [exact Hmember|]. split.
  - eapply representative_vectors_retain_exact_length; eauto.
  - now apply equal_representative_vectors_supply_existing_argument_congruence.
Qed.

Theorem equivalent_returned_classes_preserve_membership : forall graph first second symbol children,
  EG.equiv (EG.uf graph) first second ->
  NodeMember graph first symbol children -> NodeMember graph second symbol children.
Proof.
  intros graph first second symbol children Hequal [stored [Hmember Hchildren]].
  exists stored. split; [|exact Hchildren]. unfold EG.equiv in Hequal. now rewrite <- Hequal.
Qed.

Theorem representative_children_preserve_membership : forall graph output symbol first second,
  representatives graph first = representatives graph second ->
  NodeMember graph output symbol first -> NodeMember graph output symbol second.
Proof.
  intros graph output symbol first second Hequal [stored [Hmember Hchildren]].
  exists stored. split; [assumption|congruence].
Qed.

Theorem an_exact_stored_node_supplies_membership : forall graph output symbol children,
  In (symbol, children) (EG.nodes graph (EG.find (EG.uf graph) output)) ->
  NodeMember graph output symbol children.
Proof. intros. exists children. auto. Qed.

Theorem a_missing_head_cannot_supply_membership : forall graph output symbol children,
  (forall stored, ~ In (symbol, stored) (EG.nodes graph (EG.find (EG.uf graph) output))) ->
  ~ NodeMember graph output symbol children.
Proof. intros graph output symbol children Hmissing [stored [Hmember _]]. exact (Hmissing stored Hmember). Qed.

Inductive Occurrence (graph : EG.EGraph) (symbols : EG.Symbol -> nat -> Prop) :
    EG.ClassId -> S.Value -> Prop :=
| occurrence_application : forall output symbol operator children arguments,
    symbols symbol operator -> NodeMember graph output symbol children ->
    Forall2 (Occurrence graph symbols) children arguments ->
    Occurrence graph symbols output (K.LogicApplication operator arguments).

Theorem equivalent_classes_preserve_selected_occurrences : forall graph symbols first second value,
  EG.equiv (EG.uf graph) first second ->
  Occurrence graph symbols first value -> Occurrence graph symbols second value.
Proof.
  intros graph symbols first second value Hequal Hoccurrence. inversion Hoccurrence; subst.
  econstructor; [eassumption| |eassumption].
  eapply equivalent_returned_classes_preserve_membership; eauto.
Qed.

Theorem representative_child_vectors_preserve_ordered_occurrences :
  forall graph symbols supplied arguments,
  Forall2 (Occurrence graph symbols) supplied arguments -> forall stored,
  representatives graph stored = representatives graph supplied ->
  Forall2 (Occurrence graph symbols) stored arguments.
Proof.
  intros graph symbols supplied arguments Hchildren. induction Hchildren;
    intros [|child stored] Hequal; cbn [representatives] in Hequal; try discriminate.
  - constructor.
  - injection Hequal as Hhead Htail. constructor.
    + eapply equivalent_classes_preserve_selected_occurrences; [|exact H].
      unfold EG.equiv. symmetry. exact Hhead.
    + apply IHHchildren. exact Htail.
Qed.

Theorem a_selected_occurrence_has_actual_ordered_child_witnesses :
  forall graph symbols output operator arguments,
  Occurrence graph symbols output (K.LogicApplication operator arguments) ->
  exists symbol stored,
    symbols symbol operator /\
    In (symbol, stored) (EG.nodes graph (EG.find (EG.uf graph) output)) /\
    Forall2 (Occurrence graph symbols) stored arguments.
Proof.
  intros graph symbols output operator arguments Hoccurrence. inversion Hoccurrence; subst.
  match goal with H : NodeMember _ _ _ _ |- _ => destruct H as [stored [Hmember Hchildren]] end.
  exists symbol, stored. split; [assumption|]. split; [assumption|].
  eapply representative_child_vectors_preserve_ordered_occurrences; eauto.
Qed.

Theorem a_selected_occurrence_retains_every_argument_position :
  forall graph symbols output operator arguments,
  Occurrence graph symbols output (K.LogicApplication operator arguments) ->
  exists symbol stored,
    symbols symbol operator /\
    In (symbol, stored) (EG.nodes graph (EG.find (EG.uf graph) output)) /\
    length stored = length arguments /\
    forall index argument, nth_error arguments index = Some argument ->
      exists child, nth_error stored index = Some child /\ Occurrence graph symbols child argument.
Proof.
  intros graph symbols output operator arguments Hoccurrence.
  destruct (a_selected_occurrence_has_actual_ordered_child_witnesses _ _ _ _ _ Hoccurrence)
    as [symbol [stored [Hsymbol [Hmember Hchildren]]]].
  exists symbol, stored. split; [exact Hsymbol|]. split; [exact Hmember|]. split.
  - now apply Forall2_length in Hchildren.
  - intros index argument Hargument.
    eapply RewriteProductConstruction.Fields.every_right_occurrence_has_its_exact_left_observation; eauto.
Qed.

Theorem selected_occurrences_do_not_invent_variable_nodes : forall graph symbols output variable,
  ~ Occurrence graph symbols output (K.LogicVariable variable).
Proof. intros graph symbols output variable Hoccurrence. inversion Hoccurrence. Qed.

Definition identity_union_find : EG.UFState := EG.mkUF (fun value => value) (fun _ => eq_refl).

Definition multiple_head_graph := EG.mkEGraph identity_union_find (fun class =>
  if Nat.eqb class 0 then [(161, [])] else
  if Nat.eqb class 1 then [(162, [])] else
  if Nat.eqb class 2 then [(164, [0; 1; 0]); (190, [])] else []).

Definition fixture_symbols symbol operator :=
  (symbol = 161 /\ operator = 61) \/ (symbol = 162 /\ operator = 62) \/
  (symbol = 164 /\ operator = 64) \/ (symbol = 190 /\ operator = 90).

Definition true_value := K.LogicApplication 61 [].
Definition false_value := K.LogicApplication 62 [].
Definition triple_value := K.LogicApplication 64 [true_value; false_value; true_value].

Example a_merged_class_retains_its_product_node :
  NodeMember multiple_head_graph 2 164 [0; 1; 0].
Proof. apply an_exact_stored_node_supplies_membership. now left. Qed.

Example repeated_children_remain_repeated_occurrences :
  Occurrence multiple_head_graph fixture_symbols 0 true_value /\
  Occurrence multiple_head_graph fixture_symbols 1 false_value /\
  Occurrence multiple_head_graph fixture_symbols 2 triple_value.
Proof.
  assert (Htrue : Occurrence multiple_head_graph fixture_symbols 0 true_value).
  { eapply occurrence_application with (symbol := 161) (children := []);
      [unfold fixture_symbols; tauto| |constructor].
    apply an_exact_stored_node_supplies_membership. now left. }
  assert (Hfalse : Occurrence multiple_head_graph fixture_symbols 1 false_value).
  { eapply occurrence_application with (symbol := 162) (children := []);
      [unfold fixture_symbols; tauto| |constructor].
    apply an_exact_stored_node_supplies_membership. now left. }
  split; [exact Htrue|]. split; [exact Hfalse|].
  eapply occurrence_application with (symbol := 164) (children := [0; 1; 0]);
    [unfold fixture_symbols; tauto|apply a_merged_class_retains_its_product_node|].
  constructor; [exact Htrue|]. constructor; [exact Hfalse|].
  constructor; [exact Htrue|constructor].
Qed.

Example one_returned_class_can_have_two_distinct_symbolic_occurrences :
  Occurrence multiple_head_graph fixture_symbols 2 triple_value /\
  Occurrence multiple_head_graph fixture_symbols 2 (K.LogicApplication 90 []) /\
  triple_value <> K.LogicApplication 90 [].
Proof.
  split; [exact (proj2 (proj2 repeated_children_remain_repeated_occurrences))|]. split.
  - eapply occurrence_application with (symbol := 190) (children := []);
      [unfold fixture_symbols; tauto| |constructor].
    apply an_exact_stored_node_supplies_membership. right. now left.
  - discriminate.
Qed.

Theorem returned_class_identity_does_not_determine_a_unique_syntax_tree :
  ~ (forall graph symbols output first second,
      Occurrence graph symbols output first ->
      Occurrence graph symbols output second -> first = second).
Proof.
  intros Hunique.
  destruct one_returned_class_can_have_two_distinct_symbolic_occurrences as [Hfirst [Hsecond Hdifferent]].
  apply Hdifferent. eapply Hunique; eauto.
Qed.

Definition theory_domain := list_ascii_of_string "mettail-theory-machine-operator/1"%string.

Definition product_head sort : Bytes.OperatorObservation :=
  (4294967295%N, [theory_domain; ascii_of_nat 4 :: Material.little_bytes 4 (N.of_nat sort)]).

Definition boolean_head sort value : Bytes.OperatorObservation :=
  (4294967295%N, [theory_domain; Material.operator_bytes (Material.Boolean (N.of_nat sort) value)]).

Inductive HeadMatches : P.Operator -> Bytes.OperatorObservation -> Prop :=
| head_product : forall sort, Bytes.U32Fits sort -> HeadMatches (P.ProductOperator sort) (product_head sort)
| head_boolean : forall sort value, Bytes.U32Fits sort ->
    HeadMatches (P.LiteralOperator sort (S.BooleanLiteral value)) (boolean_head sort value).

Definition SymbolView context owner (graph_head : EG.Symbol -> option Bytes.OperatorObservation) symbol operator :=
  owner = View.context_owner context /\ exists declared head,
    View.context_operators context operator = Some declared /\
    graph_head symbol = Some head /\ HeadMatches declared head /\ Bytes.OperatorFits head.

Theorem product_head_retains_its_exact_sort : forall left right,
  Bytes.U32Fits left -> Bytes.U32Fits right -> product_head left = product_head right -> left = right.
Proof.
  intros left right Hleft Hright Hequal.
  pose proof (f_equal (fun head => tl (nth 1 (snd head) [])) Hequal) as Hbytes.
  apply Nat2N.inj.
  exact (Bytes.bounded_little_endian_encoding_is_injective 4 _ _ Hleft Hright Hbytes).
Qed.

Theorem product_head_bytes_cannot_change_a_bounded_sort : forall left right,
  Bytes.U32Fits left -> Bytes.U32Fits right ->
  Bytes.OperatorFits (product_head left) -> Bytes.OperatorFits (product_head right) ->
  Bytes.operator_bytes (product_head left) = Bytes.operator_bytes (product_head right) -> left = right.
Proof.
  intros. eapply product_head_retains_its_exact_sort; eauto.
  eapply Bytes.complete_framed_operator_observation_is_injective; eauto.
Qed.

Theorem exact_product_heads_refuse_another_domain : forall sort domain payload,
  domain <> theory_domain -> product_head sort <> (4294967295%N, [domain; payload]).
Proof. intros sort domain payload Hdifferent Hequal. unfold product_head in Hequal. apply Hdifferent. congruence. Qed.

Theorem exact_product_heads_refuse_another_discriminant : forall sort discriminant segments,
  discriminant <> 4294967295%N -> product_head sort <> (discriminant, segments).
Proof. intros sort discriminant segments Hdifferent Hequal. apply Hdifferent. unfold product_head in Hequal. congruence. Qed.

Theorem boolean_heads_retain_the_entire_value : forall sort first second,
  boolean_head sort first = boolean_head sort second -> first = second.
Proof. intros sort [] [] Hequal; try reflexivity; discriminate. Qed.

Theorem product_and_boolean_heads_remain_distinct : forall product_sort literal_sort value,
  product_head product_sort <> boolean_head literal_sort value.
Proof. intros. discriminate. Qed.

Theorem an_exact_product_symbol_retains_owner_sort_and_full_head :
  forall context owner graph_head symbol operator sort,
  SymbolView context owner graph_head symbol operator ->
  View.context_operators context operator = Some (P.ProductOperator sort) ->
  owner = View.context_owner context /\ graph_head symbol = Some (product_head sort) /\ Bytes.U32Fits sort.
Proof.
  intros context owner graph_head symbol operator sort [Howner [declared [head [Hdeclared [Hhead [Hmatches Hfits]]]]]] Hproduct.
  rewrite Hproduct in Hdeclared. injection Hdeclared as <-.
  inversion Hmatches; subst. auto.
Qed.

Theorem an_unobserved_graph_symbol_cannot_acquire_a_semantic_operator :
  forall context owner graph_head symbol operator,
  graph_head symbol = None -> ~ SymbolView context owner graph_head symbol operator.
Proof. intros context owner graph_head symbol operator Hmissing [_ [declared [head [_ [Hhead _]]]]]. congruence. Qed.

Theorem exact_operator_bytes_do_not_remove_the_owner_requirement :
  forall context owner graph_head symbol operator,
  owner <> View.context_owner context -> ~ SymbolView context owner graph_head symbol operator.
Proof. intros context owner graph_head symbol operator Hdifferent [Howner _]. contradiction. Qed.

Record ProductAt context owner graph graph_head environment output symbol operator classes arguments values sort factors : Prop := {
  product_registry_checked : View.CheckedRegistry context;
  product_symbol_observed : SymbolView context owner graph_head symbol operator;
  product_operator_selected : View.context_operators context operator = Some (P.ProductOperator sort);
  product_descriptor_selected : D.product_view (View.context_sorts context) sort (length arguments) = Some factors;
  product_node_member : NodeMember graph output symbol classes;
  product_argument_occurrences : Forall2 (Occurrence graph (SymbolView context owner graph_head)) classes arguments;
  product_argument_views : View.ArgumentViews context environment arguments values factors
}.

Theorem product_membership_derives_a_selected_complete_occurrence :
  forall context owner graph graph_head environment output symbol operator classes arguments values sort factors,
  ProductAt context owner graph graph_head environment output symbol operator classes arguments values sort factors ->
  Occurrence graph (SymbolView context owner graph_head) output (K.LogicApplication operator arguments).
Proof. intros. destruct H. econstructor; eauto. Qed.

Theorem a_product_occurrence_derives_each_registered_factor_type :
  forall context owner graph graph_head environment output symbol operator classes arguments values sort factors scope,
  ProductAt context owner graph graph_head environment output symbol operator classes arguments values sort factors ->
  NoDup (map F.binder_identity scope) ->
  Forall2 (T.RegisteredTyped (View.context_sorts context) (View.node_contract context)
    (View.literal_sorts context) scope) values factors.
Proof.
  intros context owner graph graph_head environment output symbol operator classes arguments values sort factors scope Hproduct Hscope.
  destruct Hproduct.
  eapply (proj2 (View.checked_value_view_derives_registered_typing context environment scope
    product_registry_checked0 Hscope)); eauto.
Qed.

Theorem a_product_occurrence_preserves_all_four_ordered_rosters :
  forall context owner graph graph_head environment output symbol operator classes arguments values sort factors,
  ProductAt context owner graph graph_head environment output symbol operator classes arguments values sort factors ->
  length classes = length arguments /\ length arguments = length values /\ length values = length factors.
Proof.
  intros context owner graph graph_head environment output symbol operator classes arguments values sort factors Hproduct.
  destruct Hproduct.
  pose proof (View.ordered_argument_views_retain_both_exact_lengths _ _ _ _ _ product_argument_views0).
  apply Forall2_length in product_argument_occurrences0. tauto.
Qed.

Definition product_support observe values := T.collect_dependencies (map (T.dependencies observe) values).

Theorem product_support_retains_exactly_the_child_dependencies : forall observe values names,
  product_support observe values = Some names -> forall name,
  In name names <-> exists value part,
    In value values /\ T.dependencies observe value = Some part /\ In name part.
Proof.
  intros observe values names Hsupport name.
  unfold product_support in Hsupport.
  rewrite (T.collected_dependencies_have_exact_membership _ _ Hsupport name).
  split.
  - intros [part [Hin Hname]]. apply in_map_iff in Hin.
    destruct Hin as [value [Hvalue Hin]]. exists value, part. auto.
  - intros [value [part [Hin [Hvalue Hname]]]]. exists part. split; [|exact Hname].
    apply in_map_iff. exists value. auto.
Qed.

Theorem an_unknown_child_keeps_product_support_unknown : forall observe values value,
  In value values -> T.dependencies observe value = None -> product_support observe values = None.
Proof.
  intros observe values value Hin Hunknown.
  destruct (product_support observe values) as [names|] eqn:Hsupport; [|reflexivity].
  exfalso. unfold product_support in Hsupport.
  assert (Hall : Forall (fun row => exists names, row = Some names) (map (T.dependencies observe) values)).
  { apply T.collection_observation_is_complete. eauto. }
  apply Forall_forall with (x := None) in Hall.
  - destruct Hall as [found Hfound]. discriminate.
  - apply in_map_iff. exists value. auto.
Qed.

Record InsertionAt operations context owner graph graph_head sort arguments output
    output_class symbol operator classes : Prop := {
  insertion_event : P.insert_node operations (P.ProductOperator sort) arguments output;
  insertion_operator : View.context_operators context operator = Some (P.ProductOperator sort);
  insertion_symbol : SymbolView context owner graph_head symbol operator;
  insertion_output_occurrence : Occurrence graph (SymbolView context owner graph_head) output_class output;
  insertion_node_member : NodeMember graph output_class symbol classes;
  insertion_child_occurrences : Forall2 (Occurrence graph (SymbolView context owner graph_head)) classes arguments
}.

Theorem an_insertion_receipt_and_independent_views_supply_the_product_observation :
  forall operations context owner graph graph_head sort arguments output output_class symbol operator classes
    environment values factors,
  InsertionAt operations context owner graph graph_head sort arguments output output_class symbol operator classes ->
  View.CheckedRegistry context ->
  D.product_view (View.context_sorts context) sort (length arguments) = Some factors ->
  View.ArgumentViews context environment arguments values factors ->
  ProductAt context owner graph graph_head environment output_class symbol operator classes arguments values sort factors.
Proof. intros. destruct H. constructor; assumption. Qed.

Theorem admitted_source_construction_and_exact_insertion_preserve_both_class_occurrences :
  forall sorts construction_sorts arena root sort references factors operations activation environment
    arguments output context owner graph graph_head output_class symbol operator classes values,
  Build.SourceProductAt sorts construction_sorts arena root sort references factors ->
  Forall2 (fun reference value => P.SourceInstantiation construction_sorts operations arena activation
    reference environment value) references arguments ->
  Build.ProductCanonicalIdentity operations sort ->
  InsertionAt operations context owner graph graph_head sort arguments output output_class symbol operator classes ->
  View.CheckedRegistry context ->
  D.product_view (View.context_sorts context) sort (length arguments) = Some factors ->
  View.ArgumentViews context environment arguments values factors ->
  P.SourceInstantiation construction_sorts operations arena activation root environment output /\
  Occurrence graph (SymbolView context owner graph_head) output_class output /\
  Occurrence graph (SymbolView context owner graph_head) output_class (K.LogicApplication operator arguments) /\
  K.runtime_operator_signature sorts (K.RuntimeProductNode sort) = Some
    {| K.runtime_result_sort := sort; K.runtime_child_contract := K.FixedChildren factors |}.
Proof.
  intros sorts construction_sorts arena root sort references factors operations activation environment
    arguments output context owner graph graph_head output_class symbol operator classes values
    Hsource Hchildren Hcanonical Hreceipt Hregistry Hdescriptor Hviews.
  pose proof (an_insertion_receipt_and_independent_views_supply_the_product_observation
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hreceipt Hregistry Hdescriptor Hviews) as Hproduct.
  destruct Hreceipt.
  split.
  - eapply Build.admitted_product_instantiates_through_existing_child_construction; eauto.
  - split; [assumption|]. split.
    + eapply product_membership_derives_a_selected_complete_occurrence; eauto.
    + eapply Build.admitted_product_uses_the_complete_kernel_contract; eauto.
Qed.

Module Args := RewriteNativeLiteralTyping.Args.
Module NB := RewriteNativeLiteralTyping.B.
Module NQ := RewriteNativeLiteralTyping.Q.
Module NG := RewriteNativeLiteralTyping.G.
Module NC := RewriteNativeLiteralTyping.C.
Module NU := Native.U.
Module Reflect := RewriteNativeLiteralTyping.N.

Definition TargetBooleanAt value target := @Native.BooleanLiteralAt unit nat nat nat unit unit
  (fun _ => [0; 1]) NB.fixture_category_name (fun category => category)
  Args.composed_roster Args.composed_layout NB.fixture_kind NB.fixture_label Args.composed_variant
  Args.composed_tag Args.composed_discriminant NB.fixture_grammar_category NB.fixture_production
  Args.composed_generated Args.composed_qualified Args.composed_fields Args.composed_payload
  (fun _ => Args.composed_signature) (fun _ => Args.composed_context)
  (fun _ => Native.native_fixture_nodes value) (fun _ => Native.native_fixture_codecs)
  Args.composed_category_sort (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some value else None)
  (fun _ root => if Nat.eqb root 1 then Some (Native.boolean_reflected_label value) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some Native.native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) Native.native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => target) (fun _ => Native.native_fixture_installed_sort)
  (fun _ tag => if Nat.eqb tag 0 then Some Native.BooleanCarrier else None).

Theorem existing_boolean_observations_transfer_to_an_exact_target_context : forall value target operator,
  Native.native_fixture_owner = View.context_owner target ->
  View.CheckedRegistry target -> D.lookup 10 (View.context_sorts target) = Some D.Syntax ->
  (forall sort literal, View.context_literal_admitted target sort literal <->
    Native.NativeAdmission Native.native_fixture_carrier sort literal) ->
  View.context_operators target operator = Some (P.LiteralOperator 10 (S.BooleanLiteral value)) ->
  TargetBooleanAt value target tt 0 3 2 0 3 3 (NB.fixture_row 3) (NU.fixture_projection 3)
    1 (2, Native.native_fixture_node value) 0 (Native.boolean_index value) value
    (Reflect.encode_boolean value) Native.native_fixture_owner operator 10.
Proof.
  intros value target operator Howner Hregistry Hsyntax Hadmission Hoperator.
  pose proof (Native.the_actual_literal_producer_supplies_both_boolean_values value) as Hsource.
  destruct Hsource. constructor; assumption.
Qed.

Definition product_fixture_sorts : D.Sorts :=
  Args.composed_sorts ++ [(31, D.Product [10]); (32, D.Product [10; 10; 10])].

Definition product_fixture_operators operator :=
  if Nat.eqb operator 61 then Some (P.LiteralOperator 10 (S.BooleanLiteral true)) else
  if Nat.eqb operator 62 then Some (P.LiteralOperator 10 (S.BooleanLiteral false)) else
  if Nat.eqb operator 63 then Some (P.ProductOperator 31) else
  if Nat.eqb operator 64 then Some (P.ProductOperator 32) else None.

Definition product_fixture_context := View.Build_SourceContext Native.native_fixture_owner product_fixture_sorts
  [(99, ([20; 30], 10))] product_fixture_operators (Native.NativeAdmission Native.native_fixture_carrier).

Definition product_fixture_heads symbol :=
  if Nat.eqb symbol 161 then Some (boolean_head 10 true) else
  if Nat.eqb symbol 162 then Some (boolean_head 10 false) else
  if Nat.eqb symbol 163 then Some (product_head 31) else
  if Nat.eqb symbol 164 then Some (product_head 32) else None.

Definition product_fixture_graph := EG.mkEGraph identity_union_find (fun class =>
  match class with
  | 0 => [(161, [])]
  | 1 => [(162, [])]
  | 2 => [(163, [0])]
  | 3 => [(163, [1])]
  | 4 => [(164, [0; 1; 0]); (164, [1; 0; 1])]
  | _ => []
  end).

Definition product_fixture_symbol_view :=
  SymbolView product_fixture_context Native.native_fixture_owner product_fixture_heads.

Lemma product_fixture_registry_is_unique : View.CheckedRegistry product_fixture_context.
Proof. split; cbn; repeat constructor; cbn; intuition discriminate. Qed.

Theorem both_source_booleans_share_one_exact_target_context : forall value,
  TargetBooleanAt value product_fixture_context tt 0 3 2 0 3 3 (NB.fixture_row 3) (NU.fixture_projection 3)
    1 (2, Native.native_fixture_node value) 0 (Native.boolean_index value) value
    (Reflect.encode_boolean value) Native.native_fixture_owner (if value then 61 else 62) 10.
Proof.
  intros value. apply existing_boolean_observations_transfer_to_an_exact_target_context.
  - reflexivity.
  - apply product_fixture_registry_is_unique.
  - reflexivity.
  - reflexivity.
  - destruct value; reflexivity.
Qed.

Theorem both_source_booleans_derive_the_target_literal_views : forall (value : bool) environment,
  View.SourceValueView product_fixture_context Native.native_fixture_owner environment
    (K.LogicApplication (if value then 61 else 62) []) (F.Atom (if value then 61 else 62)) 10.
Proof.
  intros value environment.
  pose proof (both_source_booleans_share_one_exact_target_context value) as Hliteral.
  apply Native.the_source_boolean_derives_its_owner_bound_literal_view with (environment := environment) in Hliteral.
  exact Hliteral.
Qed.

Lemma fixture_product_heads_fit_the_existing_encoding : forall sort,
  Bytes.OperatorFits (product_head sort).
Proof.
  intros sort. split; [vm_compute; reflexivity|].
  constructor; [vm_compute; reflexivity|]. constructor; [|constructor].
  unfold Bytes.LengthFits, Bytes.WordFits. cbn [length].
  rewrite Material.little_bytes_length. vm_compute. reflexivity.
Qed.

Lemma fixture_boolean_heads_fit_the_existing_encoding : forall sort value,
  Bytes.OperatorFits (boolean_head sort value).
Proof.
  intros sort value. split; [vm_compute; reflexivity|].
  constructor; [vm_compute; reflexivity|]. constructor; [|constructor].
  unfold Bytes.LengthFits, Bytes.WordFits.
  rewrite Material.inner_observer_matches_existing_encoding. vm_compute. reflexivity.
Qed.

Example the_target_table_retains_both_full_boolean_heads :
  product_fixture_symbol_view 161 61 /\ product_fixture_symbol_view 162 62.
Proof.
  split; split; [reflexivity| |reflexivity|].
  - exists (P.LiteralOperator 10 (S.BooleanLiteral true)), (boolean_head 10 true).
    split; [reflexivity|]. split; [reflexivity|]. split.
    + constructor. vm_compute. reflexivity.
    + apply fixture_boolean_heads_fit_the_existing_encoding.
  - exists (P.LiteralOperator 10 (S.BooleanLiteral false)), (boolean_head 10 false).
    split; [reflexivity|]. split; [reflexivity|]. split.
    + constructor. vm_compute. reflexivity.
    + apply fixture_boolean_heads_fit_the_existing_encoding.
Qed.

Example the_target_table_retains_both_exact_product_heads :
  product_fixture_symbol_view 163 63 /\ product_fixture_symbol_view 164 64.
Proof.
  split; split; [reflexivity| |reflexivity|].
  - exists (P.ProductOperator 31), (product_head 31).
    split; [reflexivity|]. split; [reflexivity|]. split.
    + constructor. vm_compute. reflexivity.
    + apply fixture_product_heads_fit_the_existing_encoding.
  - exists (P.ProductOperator 32), (product_head 32).
    split; [reflexivity|]. split; [reflexivity|]. split.
    + constructor. vm_compute. reflexivity.
    + apply fixture_product_heads_fit_the_existing_encoding.
Qed.

Lemma the_target_graph_retains_both_boolean_occurrences :
  Occurrence product_fixture_graph product_fixture_symbol_view 0 true_value /\
  Occurrence product_fixture_graph product_fixture_symbol_view 1 false_value.
Proof.
  split.
  - eapply occurrence_application with (symbol := 161) (children := []).
    + exact (proj1 the_target_table_retains_both_full_boolean_heads).
    + apply an_exact_stored_node_supplies_membership. now left.
    + constructor.
  - eapply occurrence_application with (symbol := 162) (children := []).
    + exact (proj2 the_target_table_retains_both_full_boolean_heads).
    + apply an_exact_stored_node_supplies_membership. now left.
    + constructor.
Qed.

Example unary_product_occurrences_use_both_actual_native_values : forall (value : bool) environment,
  ProductAt product_fixture_context Native.native_fixture_owner product_fixture_graph product_fixture_heads environment
    (if value then 2 else 3) 163 63 [if value then 0 else 1]
    [K.LogicApplication (if value then 61 else 62) []] [F.Atom (if value then 61 else 62)] 31 [10].
Proof.
  intros value environment. constructor.
  - apply product_fixture_registry_is_unique.
  - exact (proj1 the_target_table_retains_both_exact_product_heads).
  - reflexivity.
  - reflexivity.
  - apply an_exact_stored_node_supplies_membership. destruct value; now left.
  - constructor; [|constructor]. destruct value.
    + exact (proj1 the_target_graph_retains_both_boolean_occurrences).
    + exact (proj2 the_target_graph_retains_both_boolean_occurrences).
  - constructor; [|constructor].
    exact (proj2 (proj2 (both_source_booleans_derive_the_target_literal_views value environment))).
Qed.

Example the_three_factor_product_retains_values_order_and_repetition : forall environment,
  ProductAt product_fixture_context Native.native_fixture_owner product_fixture_graph product_fixture_heads environment
    4 164 64 [0; 1; 0] [true_value; false_value; true_value]
    [F.Atom 61; F.Atom 62; F.Atom 61] 32 [10; 10; 10].
Proof.
  intros environment. constructor.
  - apply product_fixture_registry_is_unique.
  - exact (proj2 the_target_table_retains_both_exact_product_heads).
  - reflexivity.
  - reflexivity.
  - apply an_exact_stored_node_supplies_membership. now left.
  - constructor; [exact (proj1 the_target_graph_retains_both_boolean_occurrences)|].
    constructor; [exact (proj2 the_target_graph_retains_both_boolean_occurrences)|].
    constructor; [exact (proj1 the_target_graph_retains_both_boolean_occurrences)|constructor].
  - constructor; [exact (proj2 (proj2 (both_source_booleans_derive_the_target_literal_views true environment)))|].
    constructor; [exact (proj2 (proj2 (both_source_booleans_derive_the_target_literal_views false environment)))|].
    constructor; [exact (proj2 (proj2 (both_source_booleans_derive_the_target_literal_views true environment)))|constructor].
Qed.

Example the_three_factor_native_support_is_complete_and_closed :
  product_support (Native.native_literal_support Native.native_fixture_carrier product_fixture_operators)
    [F.Atom 61; F.Atom 62; F.Atom 61] = Some [] /\
  Native.native_literal_support Native.native_fixture_carrier product_fixture_operators 64 = None /\
  Native.native_literal_support Native.native_fixture_carrier product_fixture_operators 65 = None.
Proof. repeat split; reflexivity. Qed.

Definition reversed_triple_value := K.LogicApplication 64 [false_value; true_value; false_value].

Example the_same_class_has_a_distinct_product_with_the_same_result_sort : forall environment,
  ProductAt product_fixture_context Native.native_fixture_owner product_fixture_graph product_fixture_heads environment
    4 164 64 [1; 0; 1] [false_value; true_value; false_value]
    [F.Atom 62; F.Atom 61; F.Atom 62] 32 [10; 10; 10].
Proof.
  intros environment. constructor.
  - apply product_fixture_registry_is_unique.
  - exact (proj2 the_target_table_retains_both_exact_product_heads).
  - reflexivity.
  - reflexivity.
  - apply an_exact_stored_node_supplies_membership. right. now left.
  - constructor; [exact (proj2 the_target_graph_retains_both_boolean_occurrences)|].
    constructor; [exact (proj1 the_target_graph_retains_both_boolean_occurrences)|].
    constructor; [exact (proj2 the_target_graph_retains_both_boolean_occurrences)|constructor].
  - constructor; [exact (proj2 (proj2 (both_source_booleans_derive_the_target_literal_views false environment)))|].
    constructor; [exact (proj2 (proj2 (both_source_booleans_derive_the_target_literal_views true environment)))|].
    constructor; [exact (proj2 (proj2 (both_source_booleans_derive_the_target_literal_views false environment)))|constructor].
Qed.

Example admitted_product_occurrences_do_not_force_syntactic_output_identity :
  Occurrence product_fixture_graph product_fixture_symbol_view 4 triple_value /\
  Occurrence product_fixture_graph product_fixture_symbol_view 4 reversed_triple_value /\
  triple_value <> reversed_triple_value.
Proof.
  split.
  - eapply product_membership_derives_a_selected_complete_occurrence.
    exact (the_three_factor_product_retains_values_order_and_repetition []).
  - split.
    + eapply product_membership_derives_a_selected_complete_occurrence.
      exact (the_same_class_has_a_distinct_product_with_the_same_result_sort []).
    + discriminate.
Qed.

Theorem the_local_insertion_receipt_accepts_a_different_selected_output : forall operations,
  P.insert_node operations (P.ProductOperator 32) [true_value; false_value; true_value] reversed_triple_value ->
  InsertionAt operations product_fixture_context Native.native_fixture_owner product_fixture_graph product_fixture_heads
    32 [true_value; false_value; true_value] reversed_triple_value 4 164 64 [0; 1; 0].
Proof.
  intros operations Hinsertion. constructor; [exact Hinsertion|reflexivity| | | |].
  - exact (proj2 the_target_table_retains_both_exact_product_heads).
  - exact (proj1 (proj2 admitted_product_occurrences_do_not_force_syntactic_output_identity)).
  - apply an_exact_stored_node_supplies_membership. now left.
  - constructor; [exact (proj1 the_target_graph_retains_both_boolean_occurrences)|].
    constructor; [exact (proj2 the_target_graph_retains_both_boolean_occurrences)|].
    constructor; [exact (proj1 the_target_graph_retains_both_boolean_occurrences)|constructor].
Qed.

Definition product_fixture_runtime_sorts : K.RuntimeSortTable :=
  repeat K.RuntimeOpaque 10 ++ [K.RuntimeSyntax (Some 0)] ++
  repeat K.RuntimeOpaque 9 ++ [K.RuntimeSyntax None] ++
  repeat K.RuntimeOpaque 9 ++
  [K.RuntimeFunction 20 10 false; K.RuntimeProduct [10]; K.RuntimeProduct [10; 10; 10]].

Definition product_fixture_construction_sorts : P.SortTable :=
  repeat P.OtherSort 31 ++ [P.ProductSort [10]; P.ProductSort [10; 10; 10]].

Definition product_fixture_arena : S.Arena :=
  {| S.variables := [];
     S.terms := [
       {| S.node_sort := 10; S.node_form := S.SourceLiteral (S.BooleanLiteral true) |};
       {| S.node_sort := 10; S.node_form := S.SourceLiteral (S.BooleanLiteral false) |};
       {| S.node_sort := 31; S.node_form := S.SourceProduct [0] |};
       {| S.node_sort := 31; S.node_form := S.SourceProduct [1] |};
       {| S.node_sort := 32; S.node_form := S.SourceProduct [0; 1; 0] |}];
     S.premises := []; S.premise_roots := [] |}.

Example both_unary_native_product_sources_are_admitted : forall value : bool,
  Build.SourceProductAt product_fixture_runtime_sorts product_fixture_construction_sorts product_fixture_arena
    (if value then 2 else 3) 31 [if value then 0 else 1] [10].
Proof.
  intros value. constructor; try (destruct value; reflexivity).
  - split; [reflexivity|]. split; [discriminate|]. constructor; [eexists; reflexivity|constructor].
  - constructor; [|constructor]. split; [destruct value; lia|]. destruct value; eexists; split; reflexivity.
Qed.

Example the_three_factor_native_product_source_is_admitted :
  Build.SourceProductAt product_fixture_runtime_sorts product_fixture_construction_sorts product_fixture_arena
    4 32 [0; 1; 0] [10; 10; 10].
Proof.
  constructor; try reflexivity.
  - split; [reflexivity|]. split; [discriminate|]. repeat constructor; eexists; reflexivity.
  - repeat constructor; try lia; eexists; split; reflexivity.
Qed.

Theorem the_native_source_leaf_uses_existing_literal_construction :
  forall (value : bool) operations activation environment output,
  P.canonical_children operations (P.LiteralOperator 10 (S.BooleanLiteral value)) None [] [] ->
  P.insert_node operations (P.LiteralOperator 10 (S.BooleanLiteral value)) [] output ->
  P.SourceInstantiation product_fixture_construction_sorts operations product_fixture_arena activation
    (if value then 0 else 1) environment output.
Proof.
  intros value operations activation environment output Hcanonical Hinsertion.
  eapply P.instantiate_apply with
    (application := P.shape (P.LiteralOperator 10 (S.BooleanLiteral value)) [] [] None None)
    (arguments := []).
  - apply P.source_literal. destruct value; reflexivity.
  - constructor.
  - eapply P.build_apply with (slots := []) (segments := []) (remainder := []) (canonical := []);
      try constructor; assumption.
Qed.

Theorem the_native_triple_source_composes_actual_child_construction_and_class_membership :
  forall operations activation environment,
  (forall value : bool,
    P.canonical_children operations (P.LiteralOperator 10 (S.BooleanLiteral value)) None [] []) ->
  P.insert_node operations (P.LiteralOperator 10 (S.BooleanLiteral true)) [] true_value ->
  P.insert_node operations (P.LiteralOperator 10 (S.BooleanLiteral false)) [] false_value ->
  Build.ProductCanonicalIdentity operations 32 ->
  P.insert_node operations (P.ProductOperator 32) [true_value; false_value; true_value] reversed_triple_value ->
  P.SourceInstantiation product_fixture_construction_sorts operations product_fixture_arena activation
    4 environment reversed_triple_value /\
  Occurrence product_fixture_graph product_fixture_symbol_view 4 reversed_triple_value /\
  Occurrence product_fixture_graph product_fixture_symbol_view 4 triple_value /\
  triple_value <> reversed_triple_value.
Proof.
  intros operations activation environment Hliteral_canonical Htrue Hfalse Hproduct_canonical Hinsert.
  assert (Hchildren : Forall2 (fun reference value =>
    P.SourceInstantiation product_fixture_construction_sorts operations product_fixture_arena activation
      reference environment value) [0; 1; 0] [true_value; false_value; true_value]).
  { constructor.
    - apply (the_native_source_leaf_uses_existing_literal_construction true); auto.
    - constructor.
      + apply (the_native_source_leaf_uses_existing_literal_construction false); auto.
      + constructor; [apply (the_native_source_leaf_uses_existing_literal_construction true); auto|constructor]. }
  pose proof (the_local_insertion_receipt_accepts_a_different_selected_output operations Hinsert) as Hreceipt.
  pose proof (the_three_factor_product_retains_values_order_and_repetition environment) as Hproduct.
  destruct Hproduct.
  assert (Hcomplete :
    P.SourceInstantiation product_fixture_construction_sorts operations product_fixture_arena activation 4 environment reversed_triple_value /\
    Occurrence product_fixture_graph product_fixture_symbol_view 4 reversed_triple_value /\
    Occurrence product_fixture_graph product_fixture_symbol_view 4 triple_value /\
    K.runtime_operator_signature product_fixture_runtime_sorts (K.RuntimeProductNode 32) = Some
      {| K.runtime_result_sort := 32; K.runtime_child_contract := K.FixedChildren [10; 10; 10] |}).
  { eapply admitted_source_construction_and_exact_insertion_preserve_both_class_occurrences;
      try eassumption. apply the_three_factor_native_product_source_is_admitted. }
  destruct Hcomplete as [Hsource [Houtput [Hoccurrence Hsignature]]].
  repeat split; try assumption. discriminate.
Qed.

End RewriteProductOccurrence.
