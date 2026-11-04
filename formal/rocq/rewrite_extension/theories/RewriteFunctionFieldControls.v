From Stdlib Require Import List Bool PeanoNat Lia Strings.String NArith.
From IntegratedRewrite Require Import RewriteRecursiveSourceTyping.
Import ListNotations.
Module Recursive := RewriteRecursiveSourceTyping.RewriteRecursiveSourceTyping.
Module X := RewriteExpectedSourceTyping.RewriteExpectedSourceTyping.
Module Scope := RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.
Module Args := RewriteConstructorArguments.RewriteConstructorArguments.
Module B := RewriteProducerBinding.RewriteProducerBinding.
Module Bridge := RewriteBinderFieldBridge.RewriteBinderFieldBridge.
Module U := RewriteSourceBoundTyping.RewriteSourceBoundTyping.
Module Fields := RewriteSourceBoundTyping.Fields.
Module Q := RewriteSourceBoundTyping.Q.
Module O := RewriteSourceBoundTyping.O.
Module G := RewriteSourceBoundTyping.G.
Module C := RewriteSourceBoundTyping.C.
Module F := RewriteSourceBoundTyping.F.
Module D := RewriteSourceBoundTyping.D.
Module T := RewriteSourceBoundTyping.T.
Module Bytes := RewriteSourceBoundTyping.Bytes.
Module R := RewriteSourceBoundTyping.R.
Module A := RewriteProducerBinding.A.
Module Params := RewriteConstructorArguments.Params.
Module Types := RewriteConstructorArguments.Types.
Module View := RewriteSourceValueView.RewriteSourceValueView.
Module P := RewriteSourceValueView.P.
Module Native := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.

Module RewriteFunctionFieldControls.
Import B.

Definition fixture_kind entry := if Nat.eqb entry 0 then Regular else B.fixture_kind entry.
Definition fixture_raw_fields entry : list (nat * bool) :=
  match entry with 0 | 6 => [(7, false); (7, false)] | 7 => [(7, false); (7, true)] | _ => [] end.
Definition fixture_pair entry := match entry with 4 | 5 => Some (7, 7) | _ => None end.
Definition fixture_label entry :=
  match entry with 4 => "LamProc"%string | 5 => "MLamProc"%string | 6 => "ApplyProc"%string
  | 7 => "MApplyProc"%string | _ => B.fixture_label entry end.
Definition fixture_qualified entry := list_ascii_of_string (String.append "Fixture::Proc::"%string (fixture_label entry)).
Definition fixture_scope minimum maximum := Q.SchemaScope (O.scope_schema 7 7 minimum maximum).
Definition fixture_fields entry :=
  match entry with
  | 0 | 6 => [Q.SchemaChild 7; Q.SchemaChild 7]
  | 2 => [Q.SchemaVariable 7]
  | 4 => [fixture_scope 1 (Some 1)]
  | 5 => [fixture_scope 0 None]
  | 7 => [Q.SchemaChild 7; Q.SchemaSequence 7]
  | _ => [] end.
Definition fixture_row entry :=
  Q.signature_row (fixture_stable entry) (A.operator_layout 7 (41 + entry) (fixture_stable entry) (fixture_payload entry))
    (fixture_qualified entry)
    (match entry with 0 => inl 11 | _ => inr (list_ascii_of_string (family_name (fixture_kind entry)), entry) end)
    (fixture_payload entry) (fixture_fields entry).
Definition fixture_plan entry :=
  match entry with
  | 0 | 6 => R.FixedPlan [R.CategoryField 0 R.Required; R.CategoryField 0 R.Required]
  | 7 => R.FixedPlan [R.CategoryField 0 R.Required; R.ProjectedField (R.SequenceProjection 0) R.Required]
  | _ => B.fixture_plan entry end.
Definition fixture_descriptor entry := R.descriptor 0 entry (fixture_stable entry) (fixture_plan entry).
Definition fixture_scope_names entry := match entry with 4 | 5 => Some ("Proc"%string, "Proc"%string) | _ => None end.
Definition fixture_prefix_fields entry := combine (seq 0 (List.length (fixture_raw_fields entry))) (fixture_raw_fields entry).
Definition fixture_field_action (_ : unit) (_ entry position : nat) :=
  match entry, position with 0, 0 | 0, 1 => Some (R.CategoryField 0 R.Required) | _, _ => None end.
Definition fixture_field_schema (_ : unit) (_ entry position : nat) :=
  match entry, position with 0, 0 | 0, 1 => Some (Q.SchemaChild 7) | _, _ => None end.
Definition fixture_scope_observation := Q.field_observation
  (RewriteSourceBoundTyping.P.ProjectScope 7 (Q.abstract_template Q.example_scope_template)) [Q.example_scope_template] false.
Definition fixture_projection entry := Q.machine_row (fixture_stable entry)
  (N.of_nat (fixture_stable entry), []) (fixture_qualified entry)
  (match entry with
   | 0 | 6 => [U.fixture_child_observation; U.fixture_child_observation]
   | 2 => [Q.field_observation (RewriteSourceBoundTyping.P.ProjectVariable (Q.abstract_template Q.example_variable_template)) [Q.example_variable_template] false]
   | 4 | 5 => [fixture_scope_observation]
   | 7 => [U.fixture_child_observation;
       Q.field_observation (RewriteSourceBoundTyping.P.ProjectSequence (Q.abstract_template U.fixture_sequence_template)) [U.fixture_sequence_template] false]
   | _ => [] end).
Definition fixture_context : Q.ProjectionContext unit unit := Q.projection_context unit unit tt tt
  (map fixture_row fixture_accepted) (map fixture_projection fixture_accepted).
Definition fixture_binder_node := C.node (C.core_op 7 45 3 None) [C.ScopeRef 7 1 0].
Definition fixture_parent_node := C.node (C.core_op 7 41 0 None) [C.ChildRef 1; C.ChildRef 1].
Definition fixture_variable_node := U.fixture_variable_node.
Definition fixture_nodes variable := [(1, fixture_variable_node variable); (3, fixture_binder_node); (0, fixture_parent_node)].
Definition fixture_sorts := Scope.fixture_sorts.

Definition FixtureBound := @BoundRow unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted).

Definition FixtureDescriptorBound := @BoundDescriptor unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ _ entry => Some (fixture_plan entry)) (fun _ => map fixture_row fixture_accepted)
  (fun _ => map (fun entry => R.ConstructorSlot (fixture_descriptor entry)) fixture_accepted).

Definition FixtureHolBound := @BoundHolUnary unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted) nat (nat * bool)%type
  (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (fixture_hol, S state))
  fixture_raw_fields fixture_pair fixture_plain fixture_sequence
  (fun _ _ => 7) (fun _ => [7]) (fun _ _ domain => Nat.eqb domain 7).

Definition FixtureConstructorBound category_lookup := @BoundConstructor unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted)
  (fun _ => [fixture_installed_binding]) (fun _ => [(99, ([20; 30], 10))])
  (fun _ constructor => if Nat.eqb constructor 99 then Some fixture_installed_signature else None)
  (fun _ sort => if Nat.eqb sort 10 then Some ("Proc"%string, E.SyntaxShape None) else None)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None) category_lookup.

Definition FixtureSourceBinder := @Bridge.SourceBinder unit nat nat nat (nat * bool)%type
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ _ entry => Some (fixture_plan entry)) (fun _ => map fixture_row fixture_accepted)
  (fun _ => map (fun entry => R.ConstructorSlot (fixture_descriptor entry)) fixture_accepted)
  fixture_scope_names fixture_raw_fields fixture_prefix_fields fixture_field_action fixture_field_schema (fun _ => true).

Definition FixtureVariableAt variable codecs := @X.VariableAt unit nat nat nat unit unit
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted) (fun _ => fixture_context) (fun _ => fixture_nodes variable)
  (fun _ => codecs) fixture_category_sort (fun _ => fixture_sorts) (fun _ => []).

Definition FixtureUnaryScopeAt variable codecs := @X.UnaryScopeAt unit nat nat nat unit unit
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted) (fun _ => fixture_context) (fun _ => fixture_nodes variable)
  (fun _ => codecs) (fun _ => fixture_sorts) (nat * bool)%type
  (fun _ _ entry => Some (fixture_plan entry))
  (fun _ => map (fun entry => R.ConstructorSlot (fixture_descriptor entry)) fixture_accepted)
  fixture_scope_names fixture_raw_fields fixture_prefix_fields
  fixture_field_action fixture_field_schema (fun _ => true).

Lemma fixture_rows_are_checked : Q.RowsChecked fixture_context.
Proof. repeat constructor; vm_compute; reflexivity. Qed.

Lemma fixture_operator_pairs_are_unique : Q.UniqueOperatorPairs (Q.context_signature fixture_context).
Proof. unfold Q.UniqueOperatorPairs. cbn. repeat constructor; cbn; intuition discriminate. Qed.

Lemma fixture_references_are_backward : forall variable,
  C.well_formed_arena (map snd (fixture_nodes variable)).
Proof.
  intros variable [|[|[|index]]] fields Hfields; cbn in Hfields.
  - injection Hfields as <-. constructor.
  - injection Hfields as <-. constructor; [lia|constructor].
  - injection Hfields as <-. repeat constructor; lia.
  - destruct index; discriminate.
Qed.

Lemma fixture_hol_blocks :
  HolBlocks fixture_kind fixture_raw_fields fixture_pair fixture_plain fixture_sequence 7 [7] fixture_hol.
Proof. constructor; [repeat split; reflexivity|constructor]. Qed.

Lemma fixture_hol_bound :
  FixtureHolBound tt 0 4 3 0 4 4 (fixture_row 4) fixture_prefix fixture_hol 4 0 7.
Proof.
  constructor.
  - constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
  - exists [0; 1; 2], 2, (Some 3), 3.
    split.
    + apply added_variable with (probed := 1) (variant := 2); reflexivity.
    + split; [reflexivity|]. split; reflexivity.
  - reflexivity.
  - exact fixture_hol_blocks.
  - reflexivity.
  - reflexivity.
Qed.

Lemma fixture_source_binder :
  FixtureSourceBinder tt 0 4 3 0 4 4 (fixture_row 4) (fixture_descriptor 4)
    "Proc"%string "Proc"%string [] [] 0 (O.scope_schema 7 7 1 (Some 1)) R.SingleBinder.
Proof.
  constructor; try reflexivity.
  - constructor; try reflexivity. constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
Qed.

Lemma source_variable_at_exact_function_domain : forall codecs sort,
  In sort [10; 20] ->
  FixtureVariableAt (C.BoundVariable 0 0) codecs tt 0 2 1 0 2 2 (fixture_row 2) (fixture_projection 2)
    0 (1, fixture_variable_node (C.BoundVariable 0 0)) (C.BoundVariable 0 0) (Scope.fixture_reference sort) sort
    Scope.fixture_limits 8 [Scope.fixture_frame sort] [] (fun _ => None).
Proof.
  intros codecs sort Hsort. constructor; try reflexivity.
  - constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
  - constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ fixture_rows_are_checked)). reflexivity.
      * repeat split; reflexivity.
      * split; [|constructor]. split; [exact I|].
        unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits.
        split; vm_compute; reflexivity.
    + apply fixture_references_are_backward.
    + exact fixture_operator_pairs_are_unique.
    + constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
  - apply Scope.fixture_reference_observation. exact Hsort.
Qed.

Lemma source_scope_at_exact_function_descriptor : forall codecs function_sort domain_sort,
  D.unary_view fixture_sorts function_sort 1 = Some (domain_sort, domain_sort) ->
  In domain_sort [10; 20] ->
  FixtureUnaryScopeAt (C.BoundVariable 0 0) codecs tt 0 4 3 0 4 4 (fixture_row 4) (fixture_projection 4)
    (fixture_descriptor 4) 1 (3, fixture_binder_node) "Proc"%string "Proc"%string [] [] 0
    (O.scope_schema 7 7 1 (Some 1)) [] 7 1 0 (Scope.fixture_reference domain_sort)
    function_sort domain_sort domain_sort Scope.fixture_limits [] [] [Scope.fixture_frame domain_sort].
Proof.
  intros codecs function_sort domain_sort Hfunction Hsort. constructor; try reflexivity.
  - exact fixture_source_binder.
  - constructor; try reflexivity.
    + apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ fixture_rows_are_checked)). reflexivity.
    + repeat split; reflexivity.
    + split.
      * split.
        -- split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. injection Hmaximum as <-. lia.
        -- unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.U32Fits, Bytes.WordFits. vm_compute. reflexivity.
      * constructor; [|constructor]. split; [lia|].
        exists (1, fixture_variable_node (C.BoundVariable 0 0)), (fixture_row 2). repeat split; reflexivity.
  - unfold Scope.ExpectedUnaryScope. split.
    + econstructor; cbn; try reflexivity; try lia.
      * intros maximum Hequal. inversion Hequal; lia.
      * constructor; [cbn; tauto|constructor].
    + split; [exact Hfunction|]. split; [reflexivity|].
      assert (T.RegisteredSort fixture_sorts domain_sort).
      { apply Scope.fixture_registered_sorts. destruct Hsort as [<-|[<-|[]]]; cbn; auto. }
      auto.
  - exists [], (G.typed_op 7 45 3 None). split; reflexivity.
Qed.

Definition fixture_parameters : Params.SourceStore := Params.Build_SourceStore
  (fun _ => [100; 101])
  (fun original => if Nat.eqb original 100 then Params.SSimple 200 20 else Params.SSimple 201 30).
Definition fixture_slots := [Args.slot 200 (Args.ParameterSlot 100) false; Args.slot 201 (Args.ParameterSlot 101) false].
Definition fixture_source_type (_ : unit) ty :=
  match ty with 20 => Types.Arrow 10 10 | 30 => Types.Arrow 20 20 | _ => Types.Base 0 end.
Definition fixture_source_name (_ : unit) name := if Nat.eqb name 0 then "Proc"%string else "field"%string.
Definition fixture_type_name (_ : unit) ty :=
  match ty with 20 => "[Proc -> Proc]"%string | 30 => "[[Proc -> Proc] -> [Proc -> Proc]]"%string | _ => "Proc"%string end.
Definition fixture_resolve_sort (_ : unit) name :=
  if String.eqb name (fixture_type_name tt 10) then Some 10
  else if String.eqb name (fixture_type_name tt 20) then Some 20
  else if String.eqb name (fixture_type_name tt 30) then Some 30 else None.
Definition fixture_value_context := View.Build_SourceContext Native.native_fixture_owner fixture_sorts
  [(99, ([20; 30], 10))]
  (fun operator => if Nat.eqb operator 99 then Some (P.ConstructorOperator 99) else None)
  (Native.NativeAdmission Native.native_fixture_carrier).

Definition FixtureValueAt codecs := @Recursive.SourceValueAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted) (fun _ => fixture_context)
  (fun _ => fixture_nodes (C.BoundVariable 0 0)) (fun _ => codecs) fixture_category_sort
  (fun _ _ entry => Some (fixture_plan entry))
  (fun _ => map (fun entry => R.ConstructorSlot (fixture_descriptor entry)) fixture_accepted)
  fixture_scope_names fixture_raw_fields fixture_prefix_fields fixture_field_action fixture_field_schema (fun _ => true)
  (fun _ => [fixture_installed_binding])
  (fun _ constructor => if Nat.eqb constructor 99 then Some fixture_installed_signature else None)
  (fun _ sort => if Nat.eqb sort 10 then Some ("Proc"%string, RewriteConstructorArguments.E.SyntaxShape None) else None)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => fixture_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then fixture_slots else [])
  (fun _ _ _ _ => Q.SchemaChild 7) fixture_source_type fixture_source_name fixture_type_name fixture_resolve_sort (fun _ => [])
  (fun _ _ => None) (fun _ _ => false) (fun _ _ => None) (fun _ _ => None)
  (fun _ _ => []) (fun _ _ => None) (fun _ _ => None) (fun _ _ _ => None)
  (fun _ => "fixture"%string) (fun _ _ => None) (fun _ => fixture_value_context) (fun _ _ => None)
  nat (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (fixture_hol, S state))
  fixture_pair fixture_plain fixture_sequence
  (fun _ _ => 7) (fun _ => [7]) (fun _ _ domain => Nat.eqb domain 7)
  Scope.fixture_limits 8 [] (fun _ => None) (fun _ => []).

Theorem source_identity_uses_its_declared_semantic_domain : forall codecs function_sort domain_sort,
  D.unary_view fixture_sorts function_sort 1 = Some (domain_sort, domain_sort) ->
  In domain_sort [10; 20] ->
  FixtureValueAt codecs tt [] 1
    (F.Bind [Scope.fixture_reference domain_sort] (F.Bound (Scope.fixture_reference domain_sort))) function_sort.
Proof.
  intros codecs function_sort domain_sort Hfunction Hdomain.
  eapply Recursive.source_expected_hol.
  - exact fixture_hol_bound.
  - exists "Proc"%string, "Proc"%string, 7, 7. repeat split; reflexivity.
  - apply source_scope_at_exact_function_descriptor; assumption.
  - eapply Recursive.source_expected_variable.
    apply source_variable_at_exact_function_domain. exact Hdomain.
Qed.

Example ordinary_and_nested_identities_have_complete_source_witnesses : forall codecs,
  FixtureValueAt codecs tt [] 1
    (F.Bind [Scope.fixture_reference 10] (F.Bound (Scope.fixture_reference 10))) 20 /\
  FixtureValueAt codecs tt [] 1
    (F.Bind [Scope.fixture_reference 20] (F.Bound (Scope.fixture_reference 20))) 30.
Proof.
  intros codecs. split; apply source_identity_uses_its_declared_semantic_domain; cbn; auto.
Qed.

Definition fixture_leaves :=
  [Params.Build_Leaf (Params.LSimple 100 200 20) false;
   Params.Build_Leaf (Params.LSimple 101 201 30) false].
Definition fixture_identity domain :=
  F.Bind [Scope.fixture_reference domain] (F.Bound (Scope.fixture_reference domain)).
Definition fixture_values := [fixture_identity 10; fixture_identity 20].

Definition FixtureConstructorAt codecs := @Args.ConstructorAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted) (fun _ => fixture_context)
  (fun _ => fixture_nodes (C.BoundVariable 0 0)) (fun _ => codecs) fixture_category_sort (fun _ => fixture_sorts)
  (fun _ _ entry => Some (fixture_plan entry))
  (fun _ => map (fun entry => R.ConstructorSlot (fixture_descriptor entry)) fixture_accepted)
  fixture_scope_names fixture_raw_fields fixture_prefix_fields fixture_field_action fixture_field_schema (fun _ => true)
  (fun _ => [fixture_installed_binding]) (fun _ => [(99, ([20; 30], 10))])
  (fun _ constructor => if Nat.eqb constructor 99 then Some fixture_installed_signature else None)
  (fun _ sort => if Nat.eqb sort 10 then Some ("Proc"%string, RewriteConstructorArguments.E.SyntaxShape None) else None)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => fixture_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then fixture_slots else [])
  (fun _ _ _ _ => Q.SchemaChild 7) fixture_source_type fixture_source_name fixture_type_name fixture_resolve_sort (fun _ => []).

Lemma fixture_arguments_retain_both_parameter_occurrences :
  Args.ConsistentArgumentValues fixture_leaves fixture_slots fixture_values (map (@Some F.Value) fixture_values).
Proof.
  split.
  - split.
    + intros [|[|argument]] leaf Hleaf; cbn in Hleaf.
      * injection Hleaf as <-. exists 0. do 2 eexists. repeat split; reflexivity.
      * injection Hleaf as <-. exists 1. do 2 eexists. repeat split; reflexivity.
      * destruct argument; discriminate.
    + intros [|[|position]] field original Hfield Hsource; cbn in Hfield.
      * injection Hfield as <-. exists 0. do 2 eexists. repeat split; reflexivity.
      * injection Hfield as <-. exists 1. do 2 eexists. repeat split; reflexivity.
      * destruct position; discriminate.
  - split; [reflexivity|]. split; [reflexivity|].
    intros [|[|argument]] [|[|position]] [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]];
      cbn in Hleaf, Hfield; try (destruct argument; discriminate); try (destruct position; discriminate);
      injection Hleaf as <-; injection Hfield as <-; try discriminate Hsource.
    + exists (fixture_identity 10). split; reflexivity.
    + exists (fixture_identity 20). split; reflexivity.
Qed.

Lemma fixture_stored_fields_retain_the_actual_shared_child : forall codecs position,
  In position [0; 1] ->
  Fields.FieldOccurrenceAt fixture_context (fixture_nodes (C.BoundVariable 0 0)) codecs
    (fixture_category_sort tt) fixture_sorts Scope.fixture_limits [] [] []
    2 position (0, fixture_parent_node) 0 (fixture_row 0) (fixture_projection 0)
    (Q.SchemaChild 7) (C.ChildRef 1) (G.TypedChild 1) 0 1 7 [].
Proof.
  intros codecs position Hposition. split; [|split; reflexivity]. constructor.
  - constructor; try reflexivity.
    + apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ fixture_rows_are_checked)).
      reflexivity.
    + repeat split; reflexivity.
    + destruct Hposition as [<-|[<-|[]]]; reflexivity.
    + destruct Hposition as [<-|[<-|[]]]; reflexivity.
    + split; [split; exact I|]. constructor; [|constructor]. split; [lia|].
      exists (3, fixture_binder_node), (fixture_row 4). repeat split; reflexivity.
  - apply fixture_references_are_backward.
  - exact fixture_operator_pairs_are_unique.
  - constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
Qed.

Lemma source_constructor_retains_ordinary_and_nested_function_fields : forall codecs,
  FixtureConstructorAt codecs tt 0 0 0 0 0 0 (fixture_row 0) (fixture_projection 0) fixture_installed_binding
    2 (0, fixture_parent_node) fixture_leaves fixture_slots fixture_values (map (@Some F.Value) fixture_values)
    (G.typed_op 7 41 0 None) [G.TypedChild 1; G.TypedChild 1] Scope.fixture_limits [] []
    (FixtureValueAt codecs tt).
Proof.
  intros codecs. constructor; try reflexivity.
  - split.
    + constructor; try reflexivity; try discriminate. split; reflexivity.
    + split; [reflexivity|]. exists fixture_installed_signature, "Proc"%string,
        (RewriteConstructorArguments.E.SyntaxShape None), (RewriteConstructorArguments.E.sort_binding 7 10 None),
        11, "Ordinary"%string. repeat split; try reflexivity. left. reflexivity.
  - apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ fixture_rows_are_checked)).
    reflexivity.
  - repeat split; reflexivity.
  - eapply Args.parameters_yield; [reflexivity|]. eapply Args.parameters_yield; [reflexivity|].
    constructor. reflexivity.
  - repeat constructor.
  - exact fixture_arguments_retain_both_parameter_occurrences.
  - intros argument position value expected Hassociation Hvalue Hexpected.
    pose proof Hassociation as [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]].
    destruct argument as [|[|argument]]; cbn in Hvalue, Hexpected, Hleaf.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * eapply Args.stored_function_argument with (original := 100) (name := 200) (ty := 20)
          (domain_type := 10) (body_type := 10) (child_category := 7) (child := 1)
          (child_frames := []) (domain_sort := 10) (body_sort := 10); try reflexivity.
        -- exact Hassociation.
        -- apply fixture_stored_fields_retain_the_actual_shared_child. cbn. auto.
        -- apply source_identity_uses_its_declared_semantic_domain; cbn; auto.
      * injection Hfield as <-. discriminate Hsource.
      * destruct position; discriminate.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * injection Hfield as <-. discriminate Hsource.
      * eapply Args.stored_function_argument with (original := 101) (name := 201) (ty := 30)
          (domain_type := 20) (body_type := 20) (child_category := 7) (child := 1)
          (child_frames := []) (domain_sort := 20) (body_sort := 20); try reflexivity.
        -- exact Hassociation.
        -- apply fixture_stored_fields_retain_the_actual_shared_child. cbn. auto.
        -- apply source_identity_uses_its_declared_semantic_domain; cbn; auto.
      * destruct position; discriminate.
    + destruct argument; discriminate.
  - change (NoDup [99]). repeat constructor; cbn; intuition discriminate.
  - constructor.
Qed.

Example the_stored_function_wrapper_has_a_complete_recursive_source_witness : forall codecs,
  FixtureValueAt codecs tt [] 2 (F.Node 99 fixture_values) 10.
Proof.
  intros codecs. eapply Recursive.source_constructor with (binding := fixture_installed_binding).
  - exact (source_constructor_retains_ordinary_and_nested_function_fields codecs).
  - reflexivity.
Qed.

Example the_stored_function_wrapper_derives_registered_typing : forall (codecs : G.CodecEnvironment),
  T.RegisteredTyped fixture_sorts
    (RewriteOperatorValueTyping.RewriteOperatorValueTyping.OperatorNodeContract fixture_value_context)
    (View.literal_sorts fixture_value_context) [] (F.Node 99 fixture_values) 10.
Proof.
  intros codecs.
  pose proof (the_stored_function_wrapper_has_a_complete_recursive_source_witness codecs) as Hsource.
  apply Recursive.recursive_source_observations_derive_registered_typing in Hsource. exact Hsource.
Qed.

Example source_field_associations_refuse_swapped_semantic_ordinals :
  ~ Args.ArgumentAssociation fixture_leaves fixture_slots 0 1 /\
  ~ Args.ArgumentAssociation fixture_leaves fixture_slots 1 0.
Proof.
  split; intros [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]];
    cbn in Hleaf, Hfield; injection Hleaf as <-; injection Hfield as <-; discriminate Hsource.
Qed.

Definition fixture_apply_node := C.node (C.core_op 7 47 5 None) [C.ChildRef 1; C.ChildRef 1].
Definition fixture_mapply_node arguments := C.node (C.core_op 7 48 6 None)
  [C.ChildRef 1; C.SequenceRefs arguments].

Lemma source_application_rows_retain_the_generated_branch_positions :
  FixtureBound tt 0 6 5 0 6 6 (fixture_row 6) /\
  FixtureBound tt 0 7 6 0 7 7 (fixture_row 7) /\
  nth_error fixture_hol 2 = Some 6 /\ nth_error fixture_hol 3 = Some 7.
Proof.
  split; [constructor; cbn; try reflexivity; try discriminate; split; reflexivity|].
  split; [constructor; cbn; try reflexivity; try discriminate; split; reflexivity|].
  pose proof (checked_hol_callback_preserves_pair_order_and_all_four_branch_positions
    _ _ _ _ _ _ _ _ fixture_hol_blocks 0 7 eq_refl) as Hbranches.
  destruct Hbranches as [lam [mlam [app [mapp [Hblock [Hlam [Hmlam [Happ Hmapp]]]]]]]].
  cbn in Happ, Hmapp. injection Happ as <-. injection Hmapp as <-. auto.
Qed.

Example stored_unary_application_retains_both_complete_fields : forall codecs,
  Q.SelectedProjectionRow fixture_context 5 (fixture_row 6) (fixture_projection 6) /\
  G.decode_typed_node codecs (RewriteFieldOccurrences.Readback.selected_layout (fixture_row 6)) fixture_apply_node =
    Some (G.typed_node (G.typed_op 7 47 5 None) [G.TypedChild 1; G.TypedChild 1]) /\
  G.encode_typed_node codecs (RewriteFieldOccurrences.Readback.selected_layout (fixture_row 6))
    (G.typed_node (G.typed_op 7 47 5 None) [G.TypedChild 1; G.TypedChild 1]) = Some fixture_apply_node.
Proof.
  intros codecs. split.
  - apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ fixture_rows_are_checked)).
    reflexivity.
  - split; [reflexivity|]. apply G.canonical_node_round_trip. reflexivity.
Qed.

Example stored_multiple_application_retains_the_complete_argument_vector : forall codecs arguments,
  Q.SelectedProjectionRow fixture_context 6 (fixture_row 7) (fixture_projection 7) /\
  G.decode_typed_node codecs (RewriteFieldOccurrences.Readback.selected_layout (fixture_row 7)) (fixture_mapply_node arguments) =
    Some (G.typed_node (G.typed_op 7 48 6 None) [G.TypedChild 1; G.TypedSequence arguments]) /\
  G.encode_typed_node codecs (RewriteFieldOccurrences.Readback.selected_layout (fixture_row 7))
    (G.typed_node (G.typed_op 7 48 6 None) [G.TypedChild 1; G.TypedSequence arguments]) = Some (fixture_mapply_node arguments).
Proof.
  intros codecs arguments. split.
  - apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ fixture_rows_are_checked)).
    reflexivity.
  - split; [reflexivity|]. apply G.canonical_node_round_trip. reflexivity.
Qed.

Example empty_and_repeated_application_vectors_remain_distinct : forall codecs,
  G.decode_typed_node codecs (RewriteFieldOccurrences.Readback.selected_layout (fixture_row 7)) (fixture_mapply_node []) <>
  G.decode_typed_node codecs (RewriteFieldOccurrences.Readback.selected_layout (fixture_row 7)) (fixture_mapply_node [1; 1]).
Proof. intros codecs. discriminate. Qed.

End RewriteFunctionFieldControls.
