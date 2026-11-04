From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteCanonicalExtensionTransport RewriteVariantFieldLayout
  RewriteProducerBinding RewriteFunctionFieldControls.
From PrattailWpdaRuntime Require Import BinderPresenceProjection.
Import ListNotations.
Module P := RewriteCanonicalExtensionTransport.RewriteCanonicalExtensionTransport.
Module D := RewriteCanonicalExtensionTransport.Ddl.
Module G := RewriteCanonicalExtensionTransport.G.
Module Wire := RewriteCanonicalExtensionTransport.Wire.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module Params := RewriteConstructorArguments.Params.
Module Layout := RewriteVariantFieldLayout.RewriteVariantFieldLayout.
Module B := RewriteProducerBinding.RewriteProducerBinding.
Module T := RewriteCanonicalExtensionTransport.T.

Module RewriteMacroExtensionTransport.

Inductive TypeHead :=
| BaseHead (name : nat)
| ArrowHead (domain codomain : nat)
| MultiHead (element : nat)
| BagHead (element : nat)
| SetHead (element : nat)
| ListHead (element : nat)
| RewriteHead (endpoint : nat)
| MapHead (key value : nat)
| PathMapHead (key value : nat)
| LegacyPathMapHead (element : nat)
| RefinedHead (variable base predicate : nat).

Definition children head := match head with
| BaseHead _ => []
| ArrowHead first second | MapHead first second | PathMapHead first second => [first; second]
| MultiHead child | BagHead child | SetHead child | ListHead child
| RewriteHead child | LegacyPathMapHead child | RefinedHead _ child _ => [child]
end.

Definition is_arrow head := match head with ArrowHead _ _ => true | _ => false end.
Definition is_legacy head := match head with LegacyPathMapHead _ | RefinedHead _ _ _ => true | _ => false end.

Section TypeSource.
Variable head_at : nat -> TypeHead.

Inductive TypeAt : nat -> D.TypeAst -> Prop :=
| type_base : forall handle name, head_at handle = BaseHead name -> TypeAt handle (D.Category name)
| type_arrow : forall handle first second domain codomain,
    head_at handle = ArrowHead first second -> TypeAt first domain -> TypeAt second codomain ->
    TypeAt handle (D.Arrow domain codomain)
| type_multi : forall handle child element,
    head_at handle = MultiHead child -> TypeAt child element -> TypeAt handle (D.Multi element)
| type_bag : forall handle child element,
    head_at handle = BagHead child -> TypeAt child element -> TypeAt handle (D.HashBag element)
| type_set : forall handle child element,
    head_at handle = SetHead child -> TypeAt child element -> TypeAt handle (D.SetType element)
| type_list : forall handle child element,
    head_at handle = ListHead child -> TypeAt child element -> TypeAt handle (D.ListType element)
| type_rewrite : forall handle child element,
    head_at handle = RewriteHead child -> TypeAt child element -> TypeAt handle (D.RewriteType element)
| type_map : forall handle first second key value,
    head_at handle = MapHead first second -> TypeAt first key -> TypeAt second value ->
    TypeAt handle (D.MapType key value)
| type_pathmap : forall handle first second key value,
    head_at handle = PathMapHead first second -> TypeAt first key -> TypeAt second value ->
    TypeAt handle (D.PathMapType key value).

Inductive DescendantAt : nat -> list nat -> nat -> Prop :=
| descendant_root : forall root, DescendantAt root [] root
| descendant_child : forall root position child rest terminal,
    nth_error (children (head_at root)) position = Some child ->
    DescendantAt child rest terminal -> DescendantAt root (position :: rest) terminal.

Definition FunctionAt root := exists path terminal,
  DescendantAt root path terminal /\ is_arrow (head_at terminal) = true.
Definition LegacyAt root := exists path terminal,
  DescendantAt root path terminal /\ is_legacy (head_at terminal) = true.

Theorem a_complete_type_reading_is_unique : forall handle first,
  TypeAt handle first -> forall second, TypeAt handle second -> first = second.
Proof.
  intros handle first H. induction H; intros other Hother; inversion Hother; subst;
    try congruence;
    repeat match goal with
    | Hleft : head_at ?h = _, Hright : head_at ?h = _ |- _ =>
        rewrite Hleft in Hright; inversion Hright; clear Hright; subst
    end;
    f_equal; eauto.
Qed.

Theorem source_children_keep_their_actual_occurrence_positions :
  forall root path terminal,
  DescendantAt root path terminal -> forall other,
  DescendantAt root path other -> terminal = other.
Proof.
  intros root path terminal H. induction H; intros other Hother; inversion Hother; subst.
  - reflexivity.
  - assert (child = child0) by congruence. subst child0. now apply IHDescendantAt.
Qed.

Theorem an_arrow_under_any_legacy_wrapper_still_supplies_demand :
  forall root child path terminal,
  In child (children (head_at root)) -> DescendantAt child path terminal ->
  is_arrow (head_at terminal) = true -> FunctionAt root.
Proof.
  intros root child path terminal Hin Hpath Harrow.
  apply In_nth_error in Hin. destruct Hin as [position Hposition].
  exists (position :: path), terminal. split; [econstructor; eassumption|exact Harrow].
Qed.

Theorem a_base_type_has_no_function_demand : forall root name,
  head_at root = BaseHead name -> ~ FunctionAt root.
Proof.
  intros root name Hbase [path [terminal [Hpath Harrow]]].
  inversion Hpath; subst.
  - rewrite Hbase in Harrow. discriminate.
  - match goal with
    | Hnth : nth_error (children (head_at root)) ?position = Some _ |- _ =>
        rewrite Hbase in Hnth; destruct position; discriminate
    end.
Qed.

Theorem legacy_roots_cannot_be_reinterpreted_as_extension_types : forall root ast,
  is_legacy (head_at root) = true -> ~ TypeAt root ast.
Proof. intros root ast Hlegacy Htype. destruct Htype; rewrite H in Hlegacy; discriminate. Qed.

Lemma each_source_child_of_a_represented_type_is_represented : forall root ast child,
  TypeAt root ast -> In child (children (head_at root)) -> exists child_ast, TypeAt child child_ast.
Proof.
  intros root ast child Htype. destruct Htype; rewrite H; cbn; intros Hin;
    repeat destruct Hin as [<-|Hin]; try contradiction; eauto.
Qed.

Theorem a_represented_type_cannot_contain_an_opaque_legacy_branch : forall root ast,
  TypeAt root ast -> ~ LegacyAt root.
Proof.
  intros root ast Htype [path [terminal [Hpath Hlegacy]]]. revert ast Htype.
  induction Hpath; intros ast Htype.
  - eapply legacy_roots_cannot_be_reinterpreted_as_extension_types; eassumption.
  - pose proof (nth_error_In _ _ H) as Hin.
    destruct (each_source_child_of_a_represented_type_is_represented _ _ _ Htype Hin) as [child_ast Hchild].
    exact (IHHpath Hlegacy child_ast Hchild).
Qed.

Theorem the_source_type_uses_existing_common_meaning : forall root ast ordinary graphs normalized,
  TypeAt root ast ->
  (P.TypeTransportAt ordinary graphs (Wire.select_wire (D.type_observation ast)) ast normalized <->
   (exists registry, G.RegistryMeaning ordinary graphs registry) /\
   G.TypeExpansion ordinary graphs (P.common_type ast) normalized).
Proof. intros. apply P.complete_canonical_type_transport_uses_the_same_common_expansion. Qed.

End TypeSource.

Definition parameter_type leaf := match Params.kind leaf with
| Params.LSimple _ _ ty | Params.LAbstraction _ _ _ ty | Params.LMultiAbstraction _ _ _ ty => Some ty
| Params.LGuardBody _ _ => None
end.

Section FullSourceRoster.
Context {Source Payload : Type}.
Variable parameter_store : Source -> Params.SourceStore.
Variable parameter_root : Source -> nat.
Variable type_head : Source -> nat -> TypeHead.
Variable semantic_type_rows : Source -> list (nat * Payload).
Variable existing_type_result : Source -> nat -> option Payload.
Variable represented_type_result : Source -> nat -> D.TypeAst -> option Payload.
Variable wire_of : Payload -> Wire.WireValue.
Variable normalized_of : Payload -> G.TypeTree.
Variable ordinary : Source -> list nat.
Variable graphs : Source -> list G.Declaration.

Inductive FieldAt source : Params.Leaf -> (nat * Payload) -> Prop :=
| represented_field : forall leaf handle ast payload,
    parameter_type leaf = Some handle -> TypeAt (type_head source) handle ast ->
    represented_type_result source handle ast = Some payload ->
    P.TypeTransportAt (ordinary source) (graphs source) (wire_of payload) ast (normalized_of payload) ->
    FieldAt source leaf (Params.original_handle leaf, payload)
| legacy_field : forall leaf handle payload,
    parameter_type leaf = Some handle -> LegacyAt (type_head source) handle ->
    existing_type_result source handle = Some payload ->
    FieldAt source leaf (Params.original_handle leaf, payload).

Definition typed_parameters leaves := filter (fun leaf => match parameter_type leaf with Some _ => true | None => false end) leaves.

Record ProjectedType := projected_type {
  projected_field_position : nat;
  original_parameter : nat;
  complete_type : D.TypeAst;
  complete_payload : Payload
}.

Definition field_identity row := (projected_field_position row, original_parameter row).
Definition semantic_row row := (original_parameter row, complete_payload row).

Inductive TypeProjectionFrom source : nat -> list Params.Leaf -> list (nat * Payload) -> list ProjectedType -> Prop :=
| projection_empty : forall position, TypeProjectionFrom source position [] [] []
| projection_represented : forall position leaf leaves handle ast payload fields projected,
    parameter_type leaf = Some handle -> TypeAt (type_head source) handle ast ->
    represented_type_result source handle ast = Some payload ->
    P.TypeTransportAt (ordinary source) (graphs source) (wire_of payload) ast (normalized_of payload) ->
    TypeProjectionFrom source (S position) leaves fields projected ->
    TypeProjectionFrom source position (leaf :: leaves) ((Params.original_handle leaf, payload) :: fields)
      (projected_type position (Params.original_handle leaf) ast payload :: projected)
| projection_legacy : forall position leaf leaves handle payload fields projected,
    parameter_type leaf = Some handle -> LegacyAt (type_head source) handle ->
    existing_type_result source handle = Some payload ->
    TypeProjectionFrom source (S position) leaves fields projected ->
    TypeProjectionFrom source position (leaf :: leaves) ((Params.original_handle leaf, payload) :: fields) projected.

Theorem canonical_projection_retains_the_complete_semantic_roster : forall source position leaves fields projected,
  TypeProjectionFrom source position leaves fields projected -> Forall2 (FieldAt source) leaves fields.
Proof.
  intros source position leaves fields projected H. induction H; constructor; try assumption.
  - eapply represented_field; eassumption.
  - eapply legacy_field; eassumption.
Qed.

Theorem every_projected_type_keeps_its_original_position_and_actual_payload :
  forall source position leaves fields projected row,
  TypeProjectionFrom source position leaves fields projected -> In row projected ->
  exists relative leaf handle,
    projected_field_position row = position + relative /\
    nth_error leaves relative = Some leaf /\
    nth_error fields relative = Some (semantic_row row) /\
    original_parameter row = Params.original_handle leaf /\
    parameter_type leaf = Some handle /\ TypeAt (type_head source) handle (complete_type row) /\
    P.TypeTransportAt (ordinary source) (graphs source) (wire_of (complete_payload row))
      (complete_type row) (normalized_of (complete_payload row)).
Proof.
  intros source position leaves fields projected row H. induction H; intros Hin.
  - contradiction.
  - destruct Hin as [<-|Hin].
    + exists 0, leaf, handle. cbn. rewrite Nat.add_0_r. repeat first [assumption | reflexivity | split].
    + destruct (IHTypeProjectionFrom Hin) as [relative [selected [ty [Hpos Hrest]]]].
      exists (S relative), selected, ty. rewrite Nat.add_succ_r. cbn. auto.
  - destruct (IHTypeProjectionFrom Hin) as [relative [selected [ty [Hpos Hrest]]]].
    exists (S relative), selected, ty. rewrite Nat.add_succ_r. cbn. auto.
Qed.

Theorem an_omitted_semantic_field_has_an_actual_legacy_occurrence :
  forall source position leaves fields projected relative leaf,
  TypeProjectionFrom source position leaves fields projected ->
  nth_error leaves relative = Some leaf ->
  (forall row, In row projected -> projected_field_position row <> position + relative) ->
  exists handle, parameter_type leaf = Some handle /\ LegacyAt (type_head source) handle.
Proof.
  intros source position leaves fields projected relative leaf H. revert relative leaf.
  induction H; intros [|relative] selected Hnth Hmissing; cbn in Hnth; try discriminate.
  - inversion Hnth; subst. exfalso.
    apply (Hmissing (projected_type position (Params.original_handle selected) ast payload)); [now left|].
    cbn. now rewrite Nat.add_0_r.
  - apply IHTypeProjectionFrom with relative; [exact Hnth|].
    intros row Hin Heq. apply (Hmissing row (or_intror Hin)).
    rewrite Nat.add_succ_r. exact Heq.
  - inversion Hnth; subst. eauto.
  - apply IHTypeProjectionFrom with relative; [exact Hnth|].
    intros row Hin Heq. apply (Hmissing row Hin).
    rewrite Nat.add_succ_r. exact Heq.
Qed.

Theorem the_exact_indexed_projection_satisfies_existing_canonical_type_transport :
  forall source position leaves fields projected field_wire field_type,
  TypeProjectionFrom source position leaves fields projected ->
  (forall row, In row projected -> field_wire (field_identity row) = wire_of (complete_payload row)) ->
  (forall row, In row projected -> field_type (field_identity row) = complete_type row) ->
  Forall2 (fun identity row => fst row = identity /\
    P.TypeTransportAt (ordinary source) (graphs source) (field_wire identity) (field_type identity) (snd row))
    (map field_identity projected)
    (map (fun row => (field_identity row, normalized_of (complete_payload row))) projected).
Proof.
  intros source position leaves fields projected field_wire field_type Hprojection Hwire Htype.
  assert (Htransports : forall row, In row projected ->
    P.TypeTransportAt (ordinary source) (graphs source) (wire_of (complete_payload row))
      (complete_type row) (normalized_of (complete_payload row))).
  { intros row Hin. destruct (every_projected_type_keeps_its_original_position_and_actual_payload
      _ _ _ _ _ _ Hprojection Hin) as [relative [leaf [handle Hrow]]]. tauto. }
  clear Hprojection. induction projected as [|row rest IH]; cbn; constructor.
  - split; [reflexivity|]. rewrite Hwire, Htype by now left. apply Htransports. now left.
  - apply IH; intros selected Hin; [apply Hwire|apply Htype|apply Htransports]; now right.
Qed.

Record CompleteSemanticTypesAt source leaves : Prop := {
  actual_parameter_roster : A.SourceParameters (parameter_store source) (parameter_root source) false leaves;
  actual_complete_semantic_types : Forall2 (FieldAt source) (typed_parameters leaves) (semantic_type_rows source)
}.

Theorem the_semantic_type_roster_retains_every_typed_parameter : forall source leaves,
  CompleteSemanticTypesAt source leaves ->
  map fst (semantic_type_rows source) = map Params.original_handle (typed_parameters leaves).
Proof.
  intros source leaves [_ Hfields]. induction Hfields; cbn; [reflexivity|].
  destruct H; cbn; now rewrite IHHfields.
Qed.

Theorem every_semantic_type_row_retains_its_actual_source_occurrence :
  forall source leaves position leaf row,
  CompleteSemanticTypesAt source leaves ->
  nth_error (typed_parameters leaves) position = Some leaf ->
  nth_error (semantic_type_rows source) position = Some row ->
  FieldAt source leaf row /\ fst row = Params.original_handle leaf.
Proof.
  intros source leaves position leaf row [_ Hfields]. revert position leaf row.
  induction Hfields; intros [|position] leaf row Hleaf Hrow; cbn in *; try discriminate.
  - inversion Hleaf; inversion Hrow; subst. split; [assumption|destruct H; reflexivity].
  - eapply IHHfields; eassumption.
Qed.

Definition SourceFunctionAt source leaves := exists position leaf handle,
  nth_error leaves position = Some leaf /\ parameter_type leaf = Some handle /\
  FunctionAt (type_head source) handle.

Variable binder_answer function_answer : Source -> bool.
Variable admitted_pairs actual_pairs : Source -> list (nat * nat).
Variable language_parameter_roots : Source -> list nat.

Definition DemandAt source groups :=
  Forall2 (fun root leaves => A.SourceParameters (parameter_store source) root false leaves)
    (language_parameter_roots source) groups /\
  (function_answer source = true <-> SourceFunctionAt source (concat groups)) /\
  actual_pairs source = if binder_answer source || function_answer source
    then admitted_pairs source else [].

Theorem an_ordinary_function_field_enables_the_same_shared_pair_roster : forall source groups,
  DemandAt source groups -> SourceFunctionAt source (concat groups) ->
  actual_pairs source = admitted_pairs source.
Proof.
  intros source groups [_ [Hfunction Hpairs]] Hfield.
  apply Hfunction in Hfield. rewrite Hfield, orb_true_r in Hpairs. exact Hpairs.
Qed.

Theorem existing_binder_demand_preserves_the_entire_historical_pair_roster : forall source groups,
  DemandAt source groups -> binder_answer source = true ->
  actual_pairs source = admitted_pairs source.
Proof. intros source groups [_ [_ Hpairs]] Hbinder. now rewrite Hbinder in Hpairs. Qed.

Theorem function_free_binder_free_sources_keep_an_empty_pair_roster : forall source groups,
  DemandAt source groups -> binder_answer source = false -> ~ SourceFunctionAt source (concat groups) ->
  actual_pairs source = [].
Proof.
  intros source groups [_ [Hfunction Hpairs]] Hbinder Hnone.
  destruct (function_answer source) eqn:Hanswer.
  - exfalso. apply Hnone, Hfunction. reflexivity.
  - now rewrite Hbinder in Hpairs.
Qed.

Section SharedHolProducer.
Context {Variant Field : Type}.
Variable kind : Variant -> B.SourceKind.
Variable fields : Variant -> list Field.
Variable binder_pair : Variant -> option (nat * nat).
Variable plain sequence : nat -> Field.
Variable hol_call : Source -> nat -> list nat -> list Variant.
Variable actual_hol : Source -> nat -> list Variant.

Definition pair_domains result (pairs : list (nat * nat)) := map snd (filter (fun pair => Nat.eqb result (fst pair)) pairs).
Definition HolEmissionAt source result :=
  actual_hol source result = hol_call source result (pair_domains result (actual_pairs source)) /\
  B.HolBlocks kind fields binder_pair plain sequence result
    (pair_domains result (actual_pairs source)) (actual_hol source result).

Theorem function_demand_uses_the_same_callback_and_all_four_existing_branches :
  forall source groups result pair_index domain,
  DemandAt source groups -> SourceFunctionAt source (concat groups) -> HolEmissionAt source result ->
  nth_error (pair_domains result (admitted_pairs source)) pair_index = Some domain ->
  actual_hol source result = hol_call source result (pair_domains result (admitted_pairs source)) /\
  exists lam mlam apply mapply,
    B.RawHolBlock kind fields binder_pair plain sequence result domain lam mlam apply mapply /\
    nth_error (actual_hol source result) (4 * pair_index) = Some lam /\
    nth_error (actual_hol source result) (4 * pair_index + 1) = Some mlam /\
    nth_error (actual_hol source result) (4 * pair_index + 2) = Some apply /\
    nth_error (actual_hol source result) (4 * pair_index + 3) = Some mapply.
Proof.
  intros source groups result pair_index domain Hdemand Hfunction [Hcall Hblocks] Hnth.
  pose proof (an_ordinary_function_field_enables_the_same_shared_pair_roster _ _ Hdemand Hfunction) as Hpairs.
  rewrite Hpairs in Hcall, Hblocks. split; [exact Hcall|].
  eapply B.checked_hol_callback_preserves_pair_order_and_all_four_branch_positions; eassumption.
Qed.

End SharedHolProducer.

End FullSourceRoster.

Definition fixture_head handle := match handle with
| 0 => ArrowHead 1 1
| 1 => RewriteHead 2
| 2 => BaseHead 10
| 3 => MapHead 2 0
| 4 => LegacyPathMapHead 0
| 5 => RefinedHead 99 4 777
| _ => BaseHead 11
end.
Definition transformer_type := D.Arrow (D.RewriteType (D.Category 10)) (D.RewriteType (D.Category 10)).
Definition fixture_parameter := Params.Build_Leaf (Params.LSimple 0 33 0) false.
Definition fixture_parameters := Params.Build_SourceStore (fun root => if Nat.eqb root 0 then [0] else [])
  (fun _ => Params.SSimple 33 0).
Definition fixture_pairs := [(7, 7)].

Example sole_transformer_uses_the_original_parameter_reader :
  A.SourceParameters fixture_parameters 0 false [fixture_parameter].
Proof.
  eapply A.parameters_yield; [reflexivity|]. constructor. reflexivity.
Qed.

Example ordinary_transformer_has_a_complete_source_type : TypeAt fixture_head 0 transformer_type.
Proof. repeat econstructor; reflexivity. Qed.

Example sole_ordinary_transformer_field_supplies_function_demand : FunctionAt fixture_head 0.
Proof. exists [], 0. split; [constructor|reflexivity]. Qed.

Example map_value_function_keeps_its_ordered_path :
  TypeAt fixture_head 3 (D.MapType (D.Category 10) transformer_type) /\
  DescendantAt fixture_head 3 [1] 0 /\ FunctionAt fixture_head 3.
Proof.
  split; [repeat econstructor; reflexivity|]. split.
  - econstructor; [reflexivity|constructor].
  - exists [1], 0. split; [econstructor; [reflexivity|constructor]|reflexivity].
Qed.

Example legacy_refinement_and_unary_pathmap_do_not_hide_nested_function_demand :
  LegacyAt fixture_head 5 /\ FunctionAt fixture_head 5 /\
  fixture_head 5 = RefinedHead 99 4 777.
Proof.
  split; [exists [], 5; split; [constructor|reflexivity]|]. split.
  - exists [0; 0], 0. split; [repeat econstructor; reflexivity|reflexivity].
  - reflexivity.
Qed.

Example a_function_free_category_supplies_no_demand : ~ FunctionAt fixture_head 2.
Proof. eapply a_base_type_has_no_function_demand. reflexivity. Qed.

Example a_binder_free_language_with_one_transformer_has_the_shared_demand :
  @DemandAt unit (fun _ => fixture_parameters) (fun _ => fixture_head)
    (fun _ => false) (fun _ => true) (fun _ => fixture_pairs) (fun _ => fixture_pairs)
    (fun _ => [0]) tt [[fixture_parameter]].
Proof.
  split.
  - constructor; [apply sole_transformer_uses_the_original_parameter_reader|constructor].
  - split; [|reflexivity]. split; [|reflexivity]. intros _.
    exists 0, fixture_parameter, 0. split; [reflexivity|]. split; [reflexivity|].
    apply sole_ordinary_transformer_field_supplies_function_demand.
Qed.

Module FC := RewriteFunctionFieldControls.RewriteFunctionFieldControls.

Example the_same_single_pair_selects_the_existing_four_producer_branches :
  B.HolBlocks FC.fixture_kind FC.fixture_raw_fields FC.fixture_pair
    (fun category => (category, false)) (fun category => (category, true)) 7
    (pair_domains 7 fixture_pairs) [4; 5; 6; 7].
Proof. econstructor; [repeat split; reflexivity|constructor]. Qed.

Module S := RewriteCanonicalExtensionTransport.S.
Module F := RewriteCanonicalExtensionTransport.F.
Module O := RewriteCanonicalExtensionTransport.O.
Module P10 := RewriteCanonicalExtensionTransport.P10.
Module E := RewriteCanonicalExtensionTransport.E.
Module Boundary := RewriteCanonicalExtensionTransport.Boundary.
Module Prem := RewriteCanonicalExtensionTransport.Prem.

Section StorageConnection.
Context {Source : Type}.
Variable heads : Source -> nat -> TypeHead.
Variable store : Source -> Params.SourceStore.

Theorem a_complete_type_uses_the_same_parameter_at_its_independent_storage_position :
  forall source root leaves walk argument leaf handle ast,
  A.SourceParameters (store source) root false leaves -> Layout.ConsistentDeclarations leaves ->
  Layout.ObservedWalk leaves (Layout.select_top_scope (store source) (Params.source_parameters (store source) root)) walk ->
  nth_error leaves argument = Some leaf -> parameter_type leaf = Some handle ->
  TypeAt (heads source) handle ast ->
  exists position,
    A.ArgumentAssociation leaves
      (Layout.complete_layout walk (Layout.select_top_scope (store source) (Params.source_parameters (store source) root)) leaves)
      argument position /\
    Layout.LeafFromStore (store source) leaf /\ TypeAt (heads source) handle ast.
Proof.
  intros source root leaves walk argument leaf handle ast Hparameters Hconsistent Hwalk Hleaf Hhandle Htype.
  pose proof (Layout.source_bound_completion_derives_both_argument_associations
    _ _ _ _ Hparameters Hconsistent Hwalk) as [Hforward Hreverse].
  destruct (Hforward argument leaf Hleaf) as [position Hassociation].
  exists position. split; [exact Hassociation|]. split; [|exact Htype].
  pose proof (Layout.actual_parameter_runs_retain_every_source_payload _ _ _ Hparameters) as Hpayloads.
  apply Forall_forall with (x := leaf) in Hpayloads; [exact Hpayloads|].
  eapply nth_error_In; eassumption.
Qed.

End StorageConnection.

Section CompleteCandidateConnection.
Context {Source Declaration ObjectDeclaration Call Origin Use : Type}.

Variable original_declarations declarations : Source -> list Declaration.

Variable declaration_name declaration_identity : Declaration -> nat.

Variable declaration_sort : Source -> Declaration -> S.Core.SortId.

Variable declaration_role : Source -> Declaration -> T.BindingRole.

Variable declaration_variable_role : Source -> Declaration -> S.Core.VariableRole.

Variable lexical_declarations : Source -> list ObjectDeclaration.

Variable object_binding : Source -> ObjectDeclaration -> F.Binding.

Variable declaration_frames : Source -> Declaration -> list O.Frame.

Variable source_rule_index : Source -> nat.

Variable raw_context : Source -> list CV.Value.

Variable name_bytes : Declaration -> list nat.

Variable raw_type : Declaration -> CV.Value.

Variable intern_name : Source -> list nat -> option nat.

Variable type_observation : Source -> CV.Value -> option Wire.WireValue.

Variable type_sort : Source -> G.TypeTree -> option nat.

Variable ordinary_sorts : Source -> list nat.

Variable graph_declarations : Source -> list G.Declaration.

Variable source_origin : Source -> Declaration -> Origin.

Variable source_uses : Source -> Declaration -> list Use.

Variable plan_graph : Source -> nat -> option nat.

Variable call_source : Call -> Source.

Variable call_rule call_position : Call -> nat.

Variable call_type : Call -> CV.Value.

Variable call_origin : Call -> Origin.

Variable call_uses : Call -> list Use.

Variable call_result : Call -> option (T.BindingRole * option nat).

Variable context_reference : Source -> S.RuleReference.

Variable context_program : Source -> S.SourceRule.

Variable original_family_rule normalized_family_rule : Source -> Boundary.Rule.

Variable generated_requests : Source -> list Prem.Request.

Variable family_context_indices : Source -> list nat.

Variable normalized_names : Source -> list (nat * nat).

Variable compiler_names : Source -> list nat.

Variable family_categories : Source -> list nat.

Variable family_ambient : Source -> list F.Binding.

Variable legacy_family_decode : Source -> CV.Value -> option F.Family.

Variable family_call_descriptor : Call -> option F.Family.

Context {Candidate Payload Snapshot Term Graph Rule Equation : Type}.
Let TypeField : Type := (nat * nat)%type.

Variable source_theory : Source -> S.SourceTheory.

Variable graph_member : Source -> option CV.Value.

Variable original_rules : Source -> list CV.Value.

Variable compiled_rule : Source -> nat -> CV.Value -> option (nat * S.SourceRule).

Variable evidence_constructor : Source -> nat -> option nat.

Variable ordinary_constructors : Source -> list nat.

Variable type_fields : Source -> list TypeField.

Variable field_wire : Source -> TypeField -> Wire.WireValue.

Variable field_type : Source -> TypeField -> Ddl.TypeAst.

Variable source_contexts : Source -> list Source.

Variable context_parent : Source -> Source.

Variable candidate_theory : Candidate -> S.SourceTheory.

Variable candidate_graphs : Candidate -> list G.Declaration.

Variable candidate_headers : Candidate -> E.HeaderAssignments.

Variable candidate_registrations : Candidate -> list E.Registration.

Variable candidate_types : Candidate -> list (TypeField * G.TypeTree).

Variable candidate_contexts : Candidate -> list (Source * list P10.DependencyRow).

Variable source_candidate : Source -> option Candidate.

Variable validation_result : Candidate -> bool.

Variable extension_present : Source -> bool.

Variable source_version : Source -> nat.

Definition CanonicalCandidateAt := @P.SourceCandidateAt
  Source Declaration ObjectDeclaration Call Origin Use original_declarations declarations declaration_name
  declaration_identity declaration_sort declaration_role declaration_variable_role lexical_declarations
  object_binding declaration_frames source_rule_index raw_context name_bytes raw_type intern_name
  type_observation type_sort ordinary_sorts graph_declarations source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference
  context_program original_family_rule normalized_family_rule generated_requests family_context_indices
  normalized_names compiler_names family_categories family_ambient legacy_family_decode
  family_call_descriptor Candidate TypeField source_theory graph_member original_rules compiled_rule
  evidence_constructor ordinary_constructors type_fields field_wire field_type source_contexts
  context_parent candidate_theory candidate_graphs candidate_headers candidate_registrations
  candidate_types candidate_contexts source_candidate extension_present source_version.
Definition CanonicalContextAt := @P.ContextRosterAt
  Source Declaration ObjectDeclaration Call Origin Use original_declarations declarations declaration_name
  declaration_identity declaration_sort declaration_role declaration_variable_role lexical_declarations
  object_binding declaration_frames source_rule_index raw_context name_bytes raw_type intern_name
  type_observation type_sort ordinary_sorts graph_declarations source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference
  context_program original_family_rule normalized_family_rule generated_requests family_context_indices
  normalized_names compiler_names family_categories family_ambient legacy_family_decode
  family_call_descriptor.


Variable macro_head : Source -> nat -> TypeHead.
Variable macro_parameters : Source -> Params.SourceStore.
Variable macro_roots : Source -> list nat.
Variable macro_groups : Source -> list (list Params.Leaf).
Variable macro_fields : Source -> list (nat * Payload).
Variable legacy_result : Source -> nat -> option Payload.
Variable represented_result : Source -> nat -> D.TypeAst -> option Payload.
Variable payload_wire : Payload -> Wire.WireValue.
Variable payload_type : Payload -> G.TypeTree.
Variable projection : Source -> list (@ProjectedType Payload).
Variable context_snapshot : Source -> option Snapshot.
Variable snapshot_declarations : Snapshot -> list Declaration.
Variable compile_snapshot : Source -> Snapshot -> option S.SourceRule.
Variable language_terms : Source -> list Term.
Variable term_parameters : Source -> Term -> nat.
Variable language_graphs : Source -> option (list Graph).
Variable graph_observation : Source -> Graph -> CV.Value.
Variable language_rules : Source -> list Rule.
Variable rule_observation : Source -> Rule -> CV.Value.
Variable language_equations : Source -> list Equation.
Variable equation_context : Source -> Equation -> Source.
Variable rewrite_context : Source -> Rule -> Source.
Variable equation_snapshot : Equation -> Snapshot.
Variable rewrite_snapshot : Rule -> Snapshot.

Definition LanguageRostersAt source :=
  macro_roots source = map (term_parameters source) (language_terms source) /\
  graph_member source = option_map (fun headers => P.raw_list (map (graph_observation source) headers)) (language_graphs source) /\
  original_rules source = map (rule_observation source) (language_rules source) /\
  source_contexts source =
    map (equation_context source) (language_equations source) ++ map (rewrite_context source) (language_rules source) /\
  (forall equation, In equation (language_equations source) ->
    context_snapshot (equation_context source equation) = Some (equation_snapshot equation)) /\
  (forall rule, In rule (language_rules source) ->
    context_snapshot (rewrite_context source rule) = Some (rewrite_snapshot rule)).

Definition MacroTypesAt source candidate :=
  Forall2 (fun root leaves => A.SourceParameters (macro_parameters source) root false leaves)
    (macro_roots source) (macro_groups source) /\
  TypeProjectionFrom macro_head legacy_result represented_result payload_wire payload_type
    ordinary_sorts graph_declarations source 0 (typed_parameters (concat (macro_groups source)))
    (macro_fields source) (projection source) /\
  type_fields source = map field_identity (projection source) /\
  candidate_types candidate = map (fun row => (field_identity row, payload_type (complete_payload row))) (projection source) /\
  (forall row, In row (projection source) ->
    field_wire source (field_identity row) = payload_wire (complete_payload row)) /\
  (forall row, In row (projection source) ->
    field_type source (field_identity row) = complete_type row).

Definition MacroContextAt context rows := exists snapshot,
  context_snapshot context = Some snapshot /\
  original_declarations context = snapshot_declarations snapshot /\
  compile_snapshot context snapshot = Some (context_program context) /\
  CanonicalContextAt context rows.

Definition MacroContextsAt source candidate :=
  Forall2 (fun context row => fst row = context /\ context_parent context = source /\
    ordinary_sorts context = ordinary_sorts source /\
    graph_declarations context = graph_declarations source /\
    S.lookup_rule (source_theory source) (context_reference context) = Some (context_program context) /\
    MacroContextAt context (snd row)) (source_contexts source) (candidate_contexts candidate).

Theorem the_complete_macro_projection_derives_the_canonical_type_roster : forall source candidate,
  MacroTypesAt source candidate ->
  P.TypeFieldsAt ordinary_sorts graph_declarations type_fields field_wire field_type candidate_types source candidate.
Proof.
  intros source candidate [_ [Hprojection [Hfields [Htypes [Hwire Htype]]]]].
  unfold P.TypeFieldsAt. rewrite Hfields, Htypes.
  eapply the_exact_indexed_projection_satisfies_existing_canonical_type_transport; eassumption.
Qed.

Theorem the_context_snapshot_keeps_the_same_original_context_and_compile_call :
  forall context rows,
  MacroContextAt context rows -> exists snapshot,
    context_snapshot context = Some snapshot /\
    original_declarations context = snapshot_declarations snapshot /\
    compile_snapshot context snapshot = Some (context_program context).
Proof. intros context rows [snapshot [Hsnapshot [Hdeclarations [Hcompile Hrows]]]]. eauto 8. Qed.

Theorem local_macro_source_connections_derive_complete_common_admission :
  forall source candidate rows,
  LanguageRostersAt source ->
  source_candidate source = Some candidate ->
  (extension_present source = true <->
    P.UsesExtension intern_name graph_member original_rules source) ->
  (extension_present source = true -> source_version source = 3 \/ source_version source = 4) ->
  candidate_theory candidate = source_theory source ->
  P.GraphMetadataAt (intern_name source) (graph_member source) (graph_declarations source) ->
  P.CompiledRulesAt source (source_theory source) intern_name original_rules compiled_rule evidence_constructor rows ->
  P.MetadataChecks (ordinary_sorts source) (graph_declarations source) (ordinary_constructors source) rows ->
  candidate_graphs candidate = graph_declarations source ->
  candidate_headers candidate = P.derived_headers (source_theory source) rows ->
  candidate_registrations candidate = P.derived_registrations rows ->
  MacroTypesAt source candidate -> MacroContextsAt source candidate ->
  CanonicalCandidateAt source candidate rows.
Proof.
  intros source candidate rows Hrosters Hsource Hpresence Hversion Htheory Hgraph Hrules Hchecks
    Hgraphs Hheaders Hregistrations Htypes Hcontexts.
  constructor; try assumption.
  - now apply the_complete_macro_projection_derives_the_canonical_type_roster.
  - unfold P.ContextFieldsAt. induction Hcontexts; constructor; [|exact IHHcontexts].
    destruct H as [Hcontext [Hparent [Hordinary [Hcontext_graphs [Hprogram [snapshot [Hsnapshot [Hdeclarations [Hcompile Hrows]]]]]]]]].
    repeat first [assumption | split].
Qed.

Theorem every_semantic_parameter_has_an_actual_term_and_local_argument_origin :
  forall source candidate leaf,
  LanguageRostersAt source -> MacroTypesAt source candidate ->
  In leaf (typed_parameters (concat (macro_groups source))) ->
  exists term_position term leaves argument,
    nth_error (language_terms source) term_position = Some term /\
    nth_error (macro_groups source) term_position = Some leaves /\
    nth_error leaves argument = Some leaf /\
    A.SourceParameters (macro_parameters source) (term_parameters source term) false leaves.
Proof.
  intros source candidate leaf [Hroots _] [Hgroups _] Hin.
  unfold typed_parameters in Hin. apply filter_In in Hin. destruct Hin as [Hin _].
  rewrite Hroots in Hgroups. remember (language_terms source) as terms.
  remember (macro_groups source) as groups. clear Heqterms Heqgroups Hroots.
  revert terms Hgroups. induction groups as [|leaves rest IH]; intros [|term terms] Hgroups;
    inversion Hgroups; subst; cbn in Hin; try contradiction.
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - apply In_nth_error in Hin. destruct Hin as [argument Hargument].
    exists 0, term, leaves, argument. cbn. auto.
  - destruct (IH Hin terms H4) as [position [selected [selected_leaves [argument Horigin]]]].
    exists (S position), selected, selected_leaves, argument. exact Horigin.
Qed.

End CompleteCandidateConnection.

End RewriteMacroExtensionTransport.
