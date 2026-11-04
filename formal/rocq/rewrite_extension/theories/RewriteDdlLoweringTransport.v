From Stdlib Require Import List Bool PeanoNat Lia Strings.String Strings.Ascii.
From IntegratedRewrite Require Import RewriteDdlGrammarExtension RewriteContextWireProjection
  RewriteCanonicalExtensionTransport.
From RuntimeGrammar Require Import CanonicalValueLiteral WireAdmission.
From PrattailWpdaRuntime Require Import ReconstructionWorkBudget.
From RhoBridge Require Import DdlFinishErasure RequiredVecBindingReservation
  RholangDeepConstructionSize RholangTargetConstruction RholangPreparationReservation
  RholangInitialGraphResources RholangWorklistStorage RholangBoundMetadata.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Module D := RewriteDdlGrammarExtension.RewriteDdlGrammarExtension.
Module W := RewriteContextWireProjection.
Module P := RewriteCanonicalExtensionTransport.RewriteCanonicalExtensionTransport.
Module C := RewriteFamilyContext.RewriteFamilyContext.
Module G := NamedRewriteGraphs.NamedRewriteGraphs.
Module V := CanonicalValueLiteral.
Module N := RholangDeepConstructionSize.
Module T := RholangTargetConstruction.

Module RewriteDdlLoweringTransport.

Definition bytes s := map nat_of_ascii (list_ascii_of_string s).
Definition text s := V.VString (bytes s).
Definition node tag children := P.raw_list (text tag :: children).

Inductive UnaryTagAt : W.UnaryWireTag -> string -> Prop :=
| unary_multi : UnaryTagAt (W.CanonicalUnary 3) "multi"
| unary_bag : UnaryTagAt (W.CanonicalUnary 0) "bag"
| unary_set : UnaryTagAt (W.CanonicalUnary 1) "set"
| unary_vec : UnaryTagAt (W.CanonicalUnary 2) "vec"
| unary_rewrite : UnaryTagAt W.CanonicalRewrite "rewrite"
| legacy_category : UnaryTagAt W.LegacyCategory "sort-category"
| legacy_bag : UnaryTagAt W.LegacyBag "sort-bag"
| legacy_set : UnaryTagAt W.LegacySet "sort-set"
| legacy_list : UnaryTagAt W.LegacyList "sort-list".

Inductive BinaryTagAt : W.BinaryWireTag -> string -> Prop :=
| binary_arrow : BinaryTagAt W.CanonicalArrow "arrow"
| binary_map : BinaryTagAt (W.CanonicalBinary 0) "map"
| binary_pathmap : BinaryTagAt (W.CanonicalBinary 1) "pathmap".

Local Lemma unary_tag_bytes_are_fixed : forall first second a b,
  UnaryTagAt first a -> UnaryTagAt second b -> bytes a = bytes b -> first = second.
Proof. intros first second a b H Hother. destruct H; destruct Hother; intros Hbytes; discriminate || reflexivity. Qed.

Local Lemma binary_tag_bytes_are_fixed : forall first second a b,
  BinaryTagAt first a -> BinaryTagAt second b -> bytes a = bytes b -> first = second.
Proof. intros first second a b H Hother. destruct H; destruct Hother; intros Hbytes; discriminate || reflexivity. Qed.

Section SourceBranches.
Variable name_at : list nat -> option nat.

Inductive TypeValueAt : V.Value -> W.WireValue -> Prop :=
| type_name : forall spelling name,
    name_at spelling = Some name -> TypeValueAt (V.VString spelling) (W.WireText name)
| type_unary : forall tag spelling child wire,
    UnaryTagAt tag spelling -> TypeValueAt child wire ->
    TypeValueAt (node spelling [child]) (W.WireUnary tag wire)
| type_binary : forall tag spelling first second left right,
    BinaryTagAt tag spelling -> TypeValueAt first left -> TypeValueAt second right ->
    TypeValueAt (node spelling [first; second]) (W.WireBinary tag left right).

Definition SelectedTypeAt ast raw := TypeValueAt raw (W.select_wire (D.type_observation ast)).

Theorem an_actual_type_value_has_one_structural_readback : forall raw first second,
  TypeValueAt raw first -> TypeValueAt raw second -> first = second.
Proof.
  intros raw first second H. revert second.
  induction H; intros other Hother; inversion Hother; subst; try congruence.
  - f_equal.
    + eapply unary_tag_bytes_are_fixed; eauto using eq_sym.
    + eauto.
  - f_equal; [eapply binary_tag_bytes_are_fixed; eauto using eq_sym|eauto|eauto].
Qed.

Theorem emitted_type_uses_the_same_common_admission : forall ordinary graphs ast raw actual normalized,
  SelectedTypeAt ast raw -> TypeValueAt raw actual ->
  (P.TypeTransportAt ordinary graphs actual ast normalized <->
   (exists root, G.RegistryMeaning ordinary graphs root) /\
   G.TypeExpansion ordinary graphs (P.common_type ast) normalized).
Proof.
  intros ordinary graphs ast raw actual normalized Hselected Hactual.
  assert (actual = W.select_wire (D.type_observation ast))
    by (eapply an_actual_type_value_has_one_structural_readback; eassumption).
  subst actual. apply P.complete_canonical_type_transport_uses_the_same_common_expansion.
Qed.

Inductive BindingFieldsAt : D.BindingAst -> string -> list V.Value -> Prop :=
| plain_fields : forall name spelling ty raw,
    name_at spelling = Some name -> SelectedTypeAt ty raw ->
    BindingFieldsAt (D.PlainBinding name ty) "binding" [V.VString spelling; raw]
| old_binder_fields : forall binder body from to a b c d,
    name_at a = Some binder -> name_at b = Some body ->
    name_at c = Some from -> name_at d = Some to ->
    BindingFieldsAt (D.BinderBinding binder body (D.Arrow (D.Category from) (D.Category to)))
      "binder" [V.VString a; V.VString b; V.VString c; V.VString d]
| typed_binder_fields : forall binder body ty a b raw,
    name_at a = Some binder -> name_at b = Some body -> SelectedTypeAt ty raw ->
    (forall from to, ty <> D.Arrow (D.Category from) (D.Category to)) ->
    BindingFieldsAt (D.BinderBinding binder body ty) "binder-typed" [V.VString a; V.VString b; raw].

Inductive DecodedBindingAt : string -> list V.Value -> option nat -> nat -> C.Syntax -> Prop :=
| decode_plain : forall a name raw wire,
    name_at a = Some name -> TypeValueAt raw wire ->
    DecodedBindingAt "binding" [V.VString a; raw] None name (W.decode_wire wire)
| decode_old_binder : forall a b c d binder body from to,
    name_at a = Some binder -> name_at b = Some body ->
    name_at c = Some from -> name_at d = Some to ->
    DecodedBindingAt "binder" [V.VString a; V.VString b; V.VString c; V.VString d]
      (Some binder) body (C.Arrow (C.Atom from) (C.Atom to))
| decode_typed_binder : forall a b binder body raw wire,
    name_at a = Some binder -> name_at b = Some body -> TypeValueAt raw wire ->
    DecodedBindingAt "binder-typed" [V.VString a; V.VString b; raw]
      (Some binder) body (W.decode_wire wire).

Definition binding_names ast := match ast with
| D.PlainBinding name _ => (None, name)
| D.BinderBinding binder body _ => (Some binder, body) end.

Theorem matching_binding_branches_retain_the_complete_source_type : forall ast tag children,
  BindingFieldsAt ast tag children ->
  DecodedBindingAt tag children (fst (binding_names ast)) (snd (binding_names ast))
    (D.type_observation (D.binding_type ast)).
Proof.
  intros ast tag children H. destruct H; cbn [binding_names D.binding_type D.type_observation].
  - rewrite <- W.selected_context_wire_decodes_to_the_original_type.
    econstructor; eassumption.
  - econstructor; eassumption.
  - rewrite <- W.selected_context_wire_decodes_to_the_original_type.
    econstructor; eassumption.
Qed.

Variable child_result : nat -> option V.Value.
Definition ChildRosterAt handles values :=
  Forall2 (fun handle value => child_result handle = Some value) handles values.

Inductive BaseAt : option nat -> V.Value -> Prop :=
| empty_base : BaseAt None (node "empty" [])
| explicit_base : forall handle value, child_result handle = Some value -> BaseAt (Some handle) value.

Inductive GraphFieldsAt : D.GraphAst -> V.Value -> string -> list V.Value -> Prop :=
| unnamed_graph_fields : forall base rules base_value values,
    BaseAt base base_value -> ChildRosterAt rules values ->
    GraphFieldsAt (D.graph_ast base None rules) base_value "rewrites" [node "sequence" values]
| named_graph_fields : forall base name endpoint rules base_value values a b,
    BaseAt base base_value -> ChildRosterAt rules values ->
    name_at a = Some name -> name_at b = Some endpoint ->
    GraphFieldsAt (D.graph_ast base (Some (name, endpoint)) rules) base_value
      "rewrites-named" [V.VString a; V.VString b; node "sequence" values].

Theorem graph_branches_retain_base_header_and_complete_rule_roster : forall ast base tag children,
  GraphFieldsAt ast base tag children ->
  BaseAt (D.graph_base ast) base /\ exists values,
    ChildRosterAt (D.graph_rules ast) values /\
    match D.graph_header ast with
    | None => tag = "rewrites" /\ children = [node "sequence" values]
    | Some (name, endpoint) => tag = "rewrites-named" /\ exists a b,
        name_at a = Some name /\ name_at b = Some endpoint /\
        children = [V.VString a; V.VString b; node "sequence" values]
    end.
Proof. intros ast base tag children H. destruct H; cbn; split; eauto 9. Qed.

Theorem source_child_positions_are_not_deduplicated : forall handles values index handle value,
  ChildRosterAt handles values -> nth_error handles index = Some handle ->
  nth_error values index = Some value -> child_result handle = Some value.
Proof.
  intros handles values index handle value H. revert index.
  induction H; intros [|index] Hhandle Hvalue; cbn in *; try discriminate.
  - inversion Hhandle; inversion Hvalue; subst. exact H.
  - eapply IHForall2; eassumption.
Qed.

Inductive ContextEntryAt : (nat * D.TypeAst) -> V.Value -> Prop :=
| context_entry : forall name ty a raw,
    name_at a = Some name -> SelectedTypeAt ty raw ->
    ContextEntryAt (name, ty) (node "rewrite-binding" [V.VString a; raw]).

Inductive FreshnessEntryAt : (nat * nat) -> V.Value -> Prop :=
| freshness_entry : forall left right a b,
    name_at a = Some left -> name_at b = Some right ->
    FreshnessEntryAt (left, right) (node "freshness" [V.VString a; V.VString b]).

Definition freshness ast := match D.equation_freshness ast with None => [] | Some entries => entries end.
Definition EquationChildrenAt ast fresh left right :=
  Forall2 FreshnessEntryAt (freshness ast) fresh /\
  child_result (D.equation_left ast) = Some left /\ child_result (D.equation_right ast) = Some right.

Inductive EquationFieldsAt : D.EquationAst -> string -> list V.Value -> Prop :=
| old_equation_fields : forall ast fresh left right,
    D.equation_context ast = None -> EquationChildrenAt ast fresh left right ->
    EquationFieldsAt ast "equation" [node "sequence" fresh; left; right]
| typed_equation_fields : forall ast name context a entries fresh left right,
    D.equation_context ast = Some (name, context) -> name_at a = Some name ->
    Forall2 ContextEntryAt context entries -> EquationChildrenAt ast fresh left right ->
    EquationFieldsAt ast "equation-typed"
      [V.VString a; node "sequence" entries; node "sequence" fresh; left; right].

Theorem equation_branches_retain_context_freshness_and_endpoints : forall ast tag children,
  EquationFieldsAt ast tag children -> exists fresh left right,
  EquationChildrenAt ast fresh left right /\
  match D.equation_context ast with
  | None => tag = "equation" /\ children = [node "sequence" fresh; left; right]
  | Some (name, context) => tag = "equation-typed" /\ exists a entries,
      name_at a = Some name /\ Forall2 ContextEntryAt context entries /\
      children = [V.VString a; node "sequence" entries; node "sequence" fresh; left; right]
  end.
Proof. intros ast tag children H. destruct H; rewrite H; eauto 10. Qed.

Theorem named_empty_context_cannot_use_the_legacy_equation_branch : forall name fresh left right children,
  ~ EquationFieldsAt (D.equation_ast (Some (name, [])) fresh left right) "equation" children.
Proof. intros name fresh left right children H. inversion H; discriminate. Qed.

Theorem context_occurrences_keep_the_complete_selected_type : forall context entries index name ty entry,
  Forall2 ContextEntryAt context entries -> nth_error context index = Some (name, ty) ->
  nth_error entries index = Some entry -> exists a raw,
    name_at a = Some name /\ SelectedTypeAt ty raw /\
    entry = node "rewrite-binding" [V.VString a; raw].
Proof.
  intros context entries index name ty entry H. revert index.
  induction H; intros [|index] Hname Hentry; cbn in *; try discriminate.
  - inversion Hname; inversion Hentry; subst. inversion H; subst. eauto 8.
  - eapply IHForall2; eassumption.
Qed.

Inductive DecodedGraphAt : string -> list V.Value -> option (nat * nat) -> list V.Value -> Prop :=
| decode_unnamed_graph : forall values,
    DecodedGraphAt "rewrites" [node "sequence" values] None values
| decode_named_graph : forall a b name endpoint values,
    name_at a = Some name -> name_at b = Some endpoint ->
    DecodedGraphAt "rewrites-named" [V.VString a; V.VString b; node "sequence" values]
      (Some (name, endpoint)) values.

Theorem matching_graph_decoder_retains_the_actual_header_and_rule_roster : forall ast base tag children,
  GraphFieldsAt ast base tag children -> exists values,
    ChildRosterAt (D.graph_rules ast) values /\
    DecodedGraphAt tag children (D.graph_header ast) values.
Proof. intros ast base tag children H. destruct H; cbn; eexists; split; [eassumption|econstructor; eassumption|eassumption|econstructor; eassumption]. Qed.

Inductive DecodedContextEntryAt : V.Value -> (nat * C.Syntax) -> Prop :=
| decode_context_entry : forall a name raw wire,
    name_at a = Some name -> TypeValueAt raw wire ->
    DecodedContextEntryAt (node "rewrite-binding" [V.VString a; raw]) (name, W.decode_wire wire).

Theorem matching_context_decoder_retains_every_complete_type : forall context entries,
  Forall2 ContextEntryAt context entries ->
  Forall2 DecodedContextEntryAt entries (D.context_observation context).
Proof.
  intros context entries H. induction H; cbn [D.context_observation map]; constructor; [|exact IHForall2].
  inversion H; subst. cbn [fst snd].
  rewrite <- (W.selected_context_wire_decodes_to_the_original_type (D.type_observation ty)).
  econstructor; eassumption.
Qed.

Inductive DecodedEquationAt : string -> list V.Value -> option (nat * list (nat * C.Syntax)) ->
    list V.Value -> V.Value -> V.Value -> Prop :=
| decode_old_equation : forall fresh left right,
    DecodedEquationAt "equation" [node "sequence" fresh; left; right] None fresh left right
| decode_typed_equation : forall a name entries context fresh left right,
    name_at a = Some name -> Forall2 DecodedContextEntryAt entries context ->
    DecodedEquationAt "equation-typed"
      [V.VString a; node "sequence" entries; node "sequence" fresh; left; right]
      (Some (name, context)) fresh left right.

Definition observed_context ast := option_map
  (fun entry => (fst entry, D.context_observation (snd entry))) (D.equation_context ast).

Theorem matching_equation_decoder_retains_the_same_context_and_endpoints : forall ast tag children,
  EquationFieldsAt ast tag children -> exists fresh left right,
    EquationChildrenAt ast fresh left right /\
    DecodedEquationAt tag children (observed_context ast) fresh left right.
Proof.
  intros ast tag children H. destruct H; unfold observed_context; rewrite H; cbn.
  - eexists; eexists; eexists; split; [eassumption|constructor].
  - eexists; eexists; eexists; split; [eassumption|].
    econstructor; [eassumption|]. apply matching_context_decoder_retains_every_complete_type. assumption.
Qed.
End SourceBranches.

Definition native_text s := N.NativeValue
  [N.NativeHead (N.native_fields (T.TextHead s) closed_summary 0 false) []] closed_summary.
Definition native_node tag children := N.NativeValue
  [N.NativeHead (N.native_fields T.ListHead closed_summary 0 false)
    (native_text tag :: children)] closed_summary.

Theorem existing_native_node_erases_to_the_plain_ddl_constructor : forall tag children,
  N.erase_native_value (native_node tag children) = T.ddl_node tag (map N.erase_native_value children).
Proof. intros. apply N.native_constructor_erasure_keeps_ordered_children. Qed.

Theorem both_carriers_finish_the_same_ordered_suffix : forall tag count values,
  option_map (map N.erase_native_value) (assemble_suffix (native_node tag) count values) =
  assemble_suffix (T.ddl_node tag) count (map N.erase_native_value values).
Proof.
  intros. apply assemble_suffix_erases_exactly.
  apply existing_native_node_erases_to_the_plain_ddl_constructor.
Qed.

Definition FinishNodeAt (operations : list (option ((string * nat) + nat))) position tag children before after :=
  nth_error operations position = Some (Some (inl (tag, List.length children))) /\
  exists prefix, before = prefix ++ children /\
    assemble_suffix (node tag) (List.length children) before = Some after.

Theorem finish_node_consumes_its_actual_ordered_children : forall operations position tag children before after,
  FinishNodeAt operations position tag children before after ->
  exists prefix, before = prefix ++ children /\ after = prefix ++ [node tag children].
Proof.
  intros operations position tag children before after [_ [prefix [Hbefore Hafter]]].
  exists prefix. split; [exact Hbefore|]. subst before.
  unfold assemble_suffix in Hafter. rewrite length_app in Hafter.
  assert (Hbound : Nat.leb (List.length children) (List.length prefix + List.length children) = true)
    by (apply Nat.leb_le; lia).
  rewrite Hbound in Hafter. replace (List.length prefix + List.length children - List.length children)
    with (List.length prefix) in Hafter by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r,
    skipn_app, skipn_all, Nat.sub_diag, skipn_O in Hafter. cbn in Hafter.
  now inversion Hafter.
Qed.

Definition ProcessSlotAt {A} (process_jobs : list nat) (operations : list (option ((string * nat) + nat)))
    position index handle (slots : list (option A)) value rest :=
  nth_error operations position = Some (Some (inr index)) /\
  nth_error process_jobs index = Some handle /\
  take_slot index slots = Some (value, rest).

Theorem process_slot_uses_the_same_index_in_both_carriers : forall jobs operations position index handle slots value rest,
  ProcessSlotAt jobs operations position index handle slots value rest ->
  ProcessSlotAt jobs operations position index handle
    (map (option_map N.erase_native_value) slots) (N.erase_native_value value)
    (map (option_map N.erase_native_value) rest).
Proof.
  intros jobs operations position index handle slots value rest [Hop [Hjob Htake]].
  repeat split; try assumption.
  rewrite <- take_slot_erases_exactly, Htake. reflexivity.
Qed.

Definition publish_finished {A} (slots : list (option A)) (values : list A) :=
  if forallb (fun slot => match slot with None => true | Some _ => false end) slots
  then match values with [value] => Some value | _ => None end else None.

Theorem publication_requires_all_slots_and_exactly_one_root : forall A slots values (value : A),
  publish_finished slots values = Some value ->
  Forall (fun slot => slot = None) slots /\ values = [value].
Proof.
  intros A slots values value H. unfold publish_finished in H.
  destruct (forallb _ slots) eqn:Hslots; [|discriminate].
  destruct values as [|first [|second rest]]; try discriminate. inversion H; subst.
  split; [|reflexivity]. apply Forall_forall. intros slot Hin.
  apply forallb_forall with (x := slot) in Hslots; [|exact Hin].
  destruct slot; [discriminate|reflexivity].
Qed.

Definition completed_after_call {A B} (call : ActionResult A) (finish : A -> option B) :=
  match call with Accepted _ value => finish value | Refused _ => None end.

Theorem later_cancel_cannot_publish_an_earlier_prefix : forall A B ceiling available work slots
  (build : unit -> option A) (finish : A -> option B),
  completed_after_call (preparation_action true ceiling available work slots build) finish = None.
Proof. intros. rewrite preparation_cancel_has_no_result. reflexivity. Qed.

Theorem paid_operation_failure_cannot_publish_a_root : forall A B ceiling available work slots rw rs paid
  (build : unit -> option A) (finish : A -> option B),
  debit_all ceiling work = Some rw -> debit_all ceiling slots = Some rs ->
  reserve available (total_charge work) (total_charge slots) = Some paid -> build tt = None ->
  completed_after_call (preparation_action false ceiling available work slots build) finish = None.
Proof.
  intros. erewrite preparation_callback_failure_keeps_the_charge by eassumption. reflexivity.
Qed.

Theorem observed_type_depth_uses_the_wire_decoder_budget : forall budget work depth,
  In {| observed_section := DdlStructure; observed_depth := depth |} work ->
  admit_depth_worklist budget work = true -> depth <= ddl_depth_limit budget.
Proof.
  intros budget work depth Hin H. apply iterative_depth_admission_is_sound in H.
  rewrite Forall_forall in H. exact (H _ Hin).
Qed.

Example missing_repeated_and_unused_slots_are_refused :
  take_slot 1 [Some (text "first")] = None /\
  take_slot 0 [None; Some (text "second")] = None /\
  publish_finished [None; Some (text "second")] [node "root" []] = None.
Proof. repeat split; reflexivity. Qed.

Example duplicate_process_values_keep_distinct_slots :
  take_slot 0 [Some (text "same"); Some (text "same")] =
    Some (text "same", [None; Some (text "same")]) /\
  take_slot 1 [None; Some (text "same")] = Some (text "same", [None; None]).
Proof. split; reflexivity. Qed.

Example exact_depth_boundary_remains_in_the_wire_decoder :
  admit_depth_worklist {| ddl_depth_limit := 256; data_depth_limit := 256 |}
    [{| observed_section := DdlStructure; observed_depth := 256 |}] = true /\
  admit_depth_worklist {| ddl_depth_limit := 256; data_depth_limit := 256 |}
    [{| observed_section := DdlStructure; observed_depth := 257 |}] = false.
Proof. split; reflexivity. Qed.

Example both_carriers_keep_closed_metadata_and_ordered_children :
  N.erase_native_value (native_node "sequence" [native_text "first"; native_text "second"]) =
    T.singleton T.ListHead [T.text "sequence"; T.text "first"; T.text "second"] closed_summary.
Proof. reflexivity. Qed.

Record PlanObservation := {
  plan_operations : list (option ((string * nat) + nat));
  plan_origin : nat -> option nat;
  plan_names : list nat -> option nat;
  plan_child_result : nat -> option V.Value;
  plan_binding_source : nat -> option D.BindingAst;
  plan_graph_source : nat -> option D.GraphAst;
  plan_equation_source : nat -> option D.EquationAst;
  plan_type_source : nat -> option D.TypeAst;
  plan_process_source : nat -> option nat;
  plan_process_jobs : list nat;
  plan_values_at : nat -> option (list V.Value * list V.Value);
  plan_slots_at : nat -> option (list (option V.Value) * list (option V.Value));
  plan_result : ActionResult (list (option V.Value) * list V.Value);
  plan_decoder_call : V.Value -> option (W.WireValue * list DepthObservation);
  plan_depth_budget : SectionedDepthBudget
}.

Definition NodeCallAt plan original position tag children before after :=
  plan_origin plan position = Some original /\
  plan_values_at plan position = Some (before, after) /\
  FinishNodeAt (plan_operations plan) position tag children before after.

Theorem binding_call_joins_the_original_ast_to_its_actual_finish_position :
  forall plan original position ast tag children before after,
  plan_binding_source plan original = Some ast ->
  BindingFieldsAt (plan_names plan) ast tag children ->
  NodeCallAt plan original position tag children before after ->
  DecodedBindingAt (plan_names plan) tag children (fst (binding_names ast)) (snd (binding_names ast))
    (D.type_observation (D.binding_type ast)) /\
  exists prefix, before = prefix ++ children /\ after = prefix ++ [node tag children].
Proof.
  intros plan original position ast tag children before after Hsource Hbranch [_ [_ Hfinish]].
  split; [eapply matching_binding_branches_retain_the_complete_source_type; eassumption|].
  eapply finish_node_consumes_its_actual_ordered_children; eassumption.
Qed.

Theorem graph_call_joins_the_original_ast_to_its_actual_finish_position :
  forall plan original position ast base tag children before after,
  plan_graph_source plan original = Some ast ->
  GraphFieldsAt (plan_names plan) (plan_child_result plan) ast base tag children ->
  NodeCallAt plan original position tag children before after ->
  exists values prefix,
    ChildRosterAt (plan_child_result plan) (D.graph_rules ast) values /\
    DecodedGraphAt (plan_names plan) tag children (D.graph_header ast) values /\
    before = prefix ++ children /\ after = prefix ++ [node tag children].
Proof.
  intros plan original position ast base tag children before after Hsource Hbranch [_ [_ Hfinish]].
  apply matching_graph_decoder_retains_the_actual_header_and_rule_roster in Hbranch.
  apply finish_node_consumes_its_actual_ordered_children in Hfinish.
  destruct Hbranch as [values [Hvalues Hdecode]], Hfinish as [prefix [Hbefore Hafter]].
  eauto 8.
Qed.

Theorem equation_call_joins_the_original_ast_to_its_actual_finish_position :
  forall plan original position ast tag children before after,
  plan_equation_source plan original = Some ast ->
  EquationFieldsAt (plan_names plan) (plan_child_result plan) ast tag children ->
  NodeCallAt plan original position tag children before after ->
  exists fresh left right prefix,
    EquationChildrenAt (plan_names plan) (plan_child_result plan) ast fresh left right /\
    DecodedEquationAt (plan_names plan) tag children (observed_context ast) fresh left right /\
    before = prefix ++ children /\ after = prefix ++ [node tag children].
Proof.
  intros plan original position ast tag children before after Hsource Hbranch [_ [_ Hfinish]].
  apply matching_equation_decoder_retains_the_same_context_and_endpoints in Hbranch.
  apply finish_node_consumes_its_actual_ordered_children in Hfinish.
  destruct Hbranch as [fresh [left [right [Hchildren Hdecode]]]], Hfinish as [prefix [Hbefore Hafter]].
  eauto 10.
Qed.

Definition ProcessCallAt plan original position index handle value :=
  plan_origin plan position = Some original /\
  plan_process_source plan original = Some handle /\ exists slots rest before,
    plan_slots_at plan position = Some (slots, rest) /\
    plan_values_at plan position = Some (before, before ++ [value]) /\
    ProcessSlotAt (plan_process_jobs plan) (plan_operations plan) position index handle slots value rest.

Theorem process_call_cannot_substitute_another_source_occurrence :
  forall plan original position index handle value,
  ProcessCallAt plan original position index handle value ->
  plan_origin plan position = Some original /\
  plan_process_source plan original = Some handle /\
  nth_error (plan_process_jobs plan) index = Some handle /\
  nth_error (plan_operations plan) position = Some (Some (inr index)).
Proof. intros plan original position index handle value [Horigin [Hsource [slots [rest [before [_ [_ [Hop [Hjob _]]]]]]]]]. auto. Qed.

Definition TypeReadbackAt plan original position ast raw actual work :=
  plan_type_source plan original = Some ast /\
  SelectedTypeAt (plan_names plan) ast raw /\ TypeValueAt (plan_names plan) raw actual /\
  plan_decoder_call plan raw = Some (actual, work) /\
  admit_depth_worklist (plan_depth_budget plan) work = true /\
  exists tag children before after prefix,
    NodeCallAt plan original position tag children before after /\
    after = prefix ++ [raw] /\ raw = node tag children.

Theorem finished_type_readback_composes_with_common_admission_and_depth :
  forall plan original position ast raw actual work ordinary graphs normalized,
  TypeReadbackAt plan original position ast raw actual work ->
  (P.TypeTransportAt ordinary graphs actual ast normalized <->
    (exists root, G.RegistryMeaning ordinary graphs root) /\
    G.TypeExpansion ordinary graphs (P.common_type ast) normalized) /\
  Forall (observation_within (plan_depth_budget plan)) work.
Proof.
  intros plan original position ast raw actual work ordinary graphs normalized
    [_ [Hselected [Hread [_ [Hdepth _]]]]]. split.
  - eapply emitted_type_uses_the_same_common_admission; eassumption.
  - apply iterative_depth_admission_is_sound. exact Hdepth.
Qed.

Definition publish_plan plan := completed_after_call (plan_result plan)
  (fun state => publish_finished (fst state) (snd state)).

Theorem same_plan_publication_requires_success_and_complete_consumption : forall plan value,
  publish_plan plan = Some value -> exists paid slots,
    plan_result plan = Accepted paid (slots, [value]) /\ Forall (fun slot => slot = None) slots.
Proof.
  intros plan value H. unfold publish_plan, completed_after_call in H.
  destruct (plan_result plan) as [paid|paid [slots values]] eqn:Hcall; [discriminate|].
  cbn in H. apply publication_requires_all_slots_and_exactly_one_root in H.
  destruct H as [Hslots Hvalues]. subst values. eauto.
Qed.

Theorem same_plan_later_failure_publishes_no_prefix : forall plan paid,
  plan_result plan = Refused paid -> publish_plan plan = None.
Proof. intros plan paid H. unfold publish_plan. rewrite H. reflexivity. Qed.

Definition TerminalCallAt plan position :=
  S position = List.length (plan_operations plan) /\
  exists paid before after slots remaining,
    plan_values_at plan position = Some (before, after) /\
    plan_slots_at plan position = Some (slots, remaining) /\
    plan_result plan = Accepted paid (remaining, after).

Theorem terminal_publication_returns_the_same_finished_node :
  forall plan original position tag children before after value,
  NodeCallAt plan original position tag children before after ->
  TerminalCallAt plan position -> publish_plan plan = Some value ->
  value = node tag children.
Proof.
  intros plan original position tag children before after value
    [_ [Hstate Hfinish]] [_ [paid [old [done [slots [remaining [Hstate2 [_ Hcall]]]]]]]] Hpublish.
  assert (done = after) by congruence. subst done.
  unfold publish_plan, completed_after_call in Hpublish. rewrite Hcall in Hpublish. cbn in Hpublish.
  apply publication_requires_all_slots_and_exactly_one_root in Hpublish.
  destruct Hpublish as [_ Hsingle].
  apply finish_node_consumes_its_actual_ordered_children in Hfinish.
  destruct Hfinish as [prefix [_ Hafter]].
  rewrite Hsingle in Hafter.
  apply (f_equal (fun values => last values V.VNil)) in Hafter.
  rewrite last_last in Hafter. exact Hafter.
Qed.

Definition control_name (spelling : list nat) := match spelling with [name] => Some name | _ => None end.
Definition control_child handle := Some (node "ast-var" [V.VString [handle]]).
Definition complete_type := D.Arrow
  (D.Multi (D.HashBag (D.SetType (D.ListType (D.Category 80)))))
  (D.MapType (D.RewriteType (D.Category 80)) (D.PathMapType (D.Category 78) (D.Category 80))).
Definition complete_type_value := node "arrow"
  [node "multi" [node "bag" [node "set" [node "vec" [text "P"]]]];
   node "map" [node "rewrite" [text "P"]; node "pathmap" [text "N"; text "P"]]].

Example all_nine_type_forms_have_an_inhabited_structural_observation :
  SelectedTypeAt control_name complete_type complete_type_value.
Proof. unfold SelectedTypeAt, complete_type, complete_type_value. cbn [D.type_observation W.select_wire W.encode_canonical]. repeat constructor. Qed.

Example swapped_binary_children_cannot_supply_the_original_type :
  ~ TypeValueAt control_name (node "map" [text "N"; text "P"])
    (W.WireBinary (W.CanonicalBinary 0) (W.WireText 80) (W.WireText 78)).
Proof.
  intros H. assert (Hactual : TypeValueAt control_name (node "map" [text "N"; text "P"])
    (W.WireBinary (W.CanonicalBinary 0) (W.WireText 78) (W.WireText 80))) by repeat constructor.
  pose proof (an_actual_type_value_has_one_structural_readback _ _ _ _ H Hactual). discriminate.
Qed.

Example old_category_arrow_binder_keeps_its_four_field_encoding :
  BindingFieldsAt control_name (D.BinderBinding 120 121 (D.Arrow (D.Category 78) (D.Category 80)))
    "binder" [text "x"; text "y"; text "N"; text "P"].
Proof. constructor; reflexivity. Qed.

Example recursive_binder_keeps_its_complete_type :
  BindingFieldsAt control_name (D.BinderBinding 120 121 complete_type)
    "binder-typed" [text "x"; text "y"; complete_type_value].
Proof.
  apply typed_binder_fields; try reflexivity.
  - apply all_nine_type_forms_have_an_inhabited_structural_observation.
  - intros from to H. discriminate.
Qed.

Example named_graph_keeps_the_base_and_duplicate_rule_occurrences :
  GraphFieldsAt control_name control_child (D.graph_ast (Some 66) (Some (82, 80)) [112; 112; 113])
    (node "ast-var" [text "B"]) "rewrites-named"
    [text "R"; text "P"; node "sequence"
      [node "ast-var" [text "p"]; node "ast-var" [text "p"]; node "ast-var" [text "q"]]].
Proof. econstructor; try reflexivity; repeat constructor. Qed.

Example typed_empty_equation_context_retains_its_name_and_freshness :
  EquationFieldsAt control_name control_child
    (D.equation_ast (Some (69, [])) (Some [(120, 121)]) 112 113) "equation-typed"
    [text "E"; node "sequence" []; node "sequence" [node "freshness" [text "x"; text "y"]];
     node "ast-var" [text "p"]; node "ast-var" [text "q"]].
Proof. econstructor; try reflexivity; repeat constructor. Qed.

Example typed_equation_context_retains_recursive_entry_types :
  EquationFieldsAt control_name control_child
    (D.equation_ast (Some (69, [(120, complete_type)])) None 112 113) "equation-typed"
    [text "E"; node "sequence" [node "rewrite-binding" [text "x"; complete_type_value]];
     node "sequence" []; node "ast-var" [text "p"]; node "ast-var" [text "q"]].
Proof.
  econstructor; try reflexivity.
  - constructor; [|constructor]. constructor; [reflexivity|].
    apply all_nine_type_forms_have_an_inhabited_structural_observation.
  - repeat split; constructor.
Qed.

Example a_later_child_failure_retains_the_paid_prefix_and_no_root :
  preparation_action false 8 {| work_left := 8; units_left := 8 |} [1] [1]
    (fun _ => Some (text "first")) = Accepted {| work_left := 7; units_left := 7 |} (text "first") /\
  preparation_action false 8 {| work_left := 7; units_left := 7 |} [2] [1]
    (fun _ => @None V.Value) = Refused {| work_left := 5; units_left := 6 |} /\
  completed_after_call
    (preparation_action false 8 {| work_left := 7; units_left := 7 |} [2] [1]
      (fun _ => @None V.Value)) (fun later => Some (node "sequence" [text "first"; later])) = None.
Proof. repeat split; reflexivity. Qed.

Definition control_binding_children := [text "x"; node "sort-category" [text "P"]].
Definition control_binding_value := node "binding" control_binding_children.
Definition control_plan : PlanObservation := {|
  plan_operations := [None; None; Some (inl ("sort-category", 1)); Some (inl ("binding", 2))];
  plan_origin := fun position => match position with 2 => Some 17 | 3 => Some 9 | _ => None end;
  plan_names := control_name;
  plan_child_result := control_child;
  plan_binding_source := fun original => if Nat.eqb original 9 then Some (D.PlainBinding 120 (D.Category 80)) else None;
  plan_graph_source := fun _ => None;
  plan_equation_source := fun _ => None;
  plan_type_source := fun original => if Nat.eqb original 17 then Some (D.Category 80) else None;
  plan_process_source := fun _ => None;
  plan_process_jobs := [];
  plan_values_at := fun position => match position with
    | 2 => Some ([text "x"; text "P"], control_binding_children)
    | 3 => Some (control_binding_children, [control_binding_value])
    | _ => None end;
  plan_slots_at := fun _ => Some ([], []);
  plan_result := Accepted {| work_left := 7; units_left := 7 |} ([], [control_binding_value]);
  plan_decoder_call := fun raw => match raw with
    | V.VListCons (V.VString tag) (V.VListCons (V.VString [80]) V.VListNil) =>
        if list_eq_dec Nat.eq_dec tag (bytes "sort-category") then
          Some (W.WireUnary W.LegacyCategory (W.WireText 80),
            [{| observed_section := DdlStructure; observed_depth := 1 |}]) else None
    | _ => None end;
  plan_depth_budget := {| ddl_depth_limit := 256; data_depth_limit := 256 |}
|}.

Example original_binding_occurrence_finishes_at_its_observed_position :
  plan_binding_source control_plan 9 = Some (D.PlainBinding 120 (D.Category 80)) /\
  BindingFieldsAt (plan_names control_plan) (D.PlainBinding 120 (D.Category 80))
    "binding" control_binding_children /\
  NodeCallAt control_plan 9 3 "binding" control_binding_children
    control_binding_children [control_binding_value] /\
  publish_plan control_plan = Some control_binding_value.
Proof.
  split; [reflexivity|]. split.
  - repeat constructor.
  - split; [|reflexivity]. repeat split; try reflexivity. exists []. split; reflexivity.
Qed.

Example emitted_type_is_read_from_the_same_plan_and_raw_value :
  TypeReadbackAt control_plan 17 2 (D.Category 80) (node "sort-category" [text "P"])
    (W.WireUnary W.LegacyCategory (W.WireText 80))
    [{| observed_section := DdlStructure; observed_depth := 1 |}].
Proof.
  unfold TypeReadbackAt. split; [reflexivity|]. split; [repeat constructor|].
  split; [repeat constructor|]. split; [reflexivity|]. split; [reflexivity|].
  exists "sort-category", [text "P"], [text "x"; text "P"], control_binding_children, [text "x"].
  repeat split; try reflexivity. exists [text "x"]. split; reflexivity.
Qed.

Example the_terminal_call_uses_the_same_final_stack_and_slots : TerminalCallAt control_plan 3.
Proof.
  split; [reflexivity|].
  exists {| work_left := 7; units_left := 7 |}, control_binding_children, [control_binding_value], [], [].
  repeat split; reflexivity.
Qed.

End RewriteDdlLoweringTransport.
