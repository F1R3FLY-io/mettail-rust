From Stdlib Require Import List Bool PeanoNat Lia Sorting.Permutation Sorting.Sorted Strings.String.
From IntegratedRewrite Require Import RewriteCanonicalExtensionTransport RewriteContextWireProjection RewriteDdlLoweringTransport.
From RuntimeGrammar Require Import ModuleProgramStaging RegistryModuleClosure.
Import ListNotations.
Module P := RewriteCanonicalExtensionTransport.RewriteCanonicalExtensionTransport.
Module D := RewriteCanonicalExtensionTransport.Ddl.
Module CV := RewriteCanonicalExtensionTransport.CV.
Module Raw := RewriteDdlLoweringTransport.RewriteDdlLoweringTransport.

Module RewriteModuleExtensionTransport.

Section Resolution.
Context {ModuleRef Declaration ImportForm : Type}.
Variable item_declaration : ModuleRef -> nat -> option Declaration.
Variable declaration_name : Declaration -> nat.
Variable imported_at : ModuleRef -> nat -> option ImportForm.
Variable qualified_import : ImportForm -> option (nat * ModuleRef).
Variable unqualified_import : ImportForm -> option (nat * ModuleRef).
Variable joined_name : list nat -> nat.
Variable lookup_call : ModuleRef -> list nat -> option (Declaration * ModuleRef).
Variable reference_order : ModuleRef -> nat -> list nat -> bool.

Inductive ResolutionAt (here : ModuleRef) (use_position : nat) :
  list nat -> Declaration -> ModuleRef -> Prop :=
| local_resolution : forall declaration_position declaration,
    item_declaration here declaration_position = Some declaration ->
    declaration_position < use_position ->
    reference_order here use_position [declaration_name declaration] = true ->
    lookup_call here [declaration_name declaration] = Some (declaration, here) ->
    ResolutionAt here use_position [declaration_name declaration] declaration here
| qualified_resolution : forall import_position form alias child rest declaration_position declaration,
    imported_at here import_position = Some form ->
    qualified_import form = Some (alias, child) -> rest <> [] ->
    item_declaration child declaration_position = Some declaration ->
    declaration_name declaration = joined_name rest ->
    reference_order here use_position (alias :: rest) = true ->
    lookup_call here (alias :: rest) = Some (declaration, child) ->
    ResolutionAt here use_position (alias :: rest) declaration child
| unqualified_resolution : forall import_position form child declaration_position declaration,
    imported_at here import_position = Some form ->
    unqualified_import form = Some (declaration_name declaration, child) ->
    item_declaration child declaration_position = Some declaration ->
    reference_order here use_position [declaration_name declaration] = true ->
    lookup_call here [declaration_name declaration] = Some (declaration, child) ->
    ResolutionAt here use_position [declaration_name declaration] declaration child.

Theorem successful_resolution_retains_the_exact_returned_owner_and_declaration :
  forall here position path declaration owner,
  ResolutionAt here position path declaration owner ->
  lookup_call here path = Some (declaration, owner) /\ reference_order here position path = true.
Proof. intros here position path declaration owner H. destruct H; auto. Qed.

Theorem one_lookup_call_cannot_substitute_another_owner :
  forall here position path declaration owner other_declaration other_owner,
  ResolutionAt here position path declaration owner ->
  lookup_call here path = Some (other_declaration, other_owner) ->
  declaration = other_declaration /\ owner = other_owner.
Proof.
  intros here position path declaration owner other_declaration other_owner H Hother.
  apply successful_resolution_retains_the_exact_returned_owner_and_declaration in H.
  destruct H. split; congruence.
Qed.

Theorem rejected_reference_order_has_no_resolution : forall here position path declaration owner,
  reference_order here position path = false -> ~ ResolutionAt here position path declaration owner.
Proof.
  intros here position path declaration owner Hfalse H.
  apply successful_resolution_retains_the_exact_returned_owner_and_declaration in H. destruct H. congruence.
Qed.

End Resolution.

Section Composition.
Context {Entry : Type}.
Variable elem_id : Entry -> nat.
Variable complete_payload : Entry -> CV.Value.
Variable conflict_check : list Entry -> Entry -> bool.

Definition id_present id entries := existsb (fun entry => Nat.eqb id (elem_id entry)) entries.

Inductive JoinSelection : list Entry -> list Entry -> list Entry -> Prop :=
| join_done : forall left, JoinSelection left [] left
| join_shared : forall accumulated entry rest result,
    conflict_check accumulated entry = true -> id_present (elem_id entry) accumulated = true ->
    JoinSelection accumulated rest result -> JoinSelection accumulated (entry :: rest) result
| join_added : forall accumulated entry rest result,
    conflict_check accumulated entry = true -> id_present (elem_id entry) accumulated = false ->
    JoinSelection (accumulated ++ [entry]) rest result ->
    JoinSelection accumulated (entry :: rest) result.

Definition meet_selection left right := filter (fun entry => id_present (elem_id entry) right) left.
Definition difference_selection left right := filter (fun entry => negb (id_present (elem_id entry) right)) left.

Theorem join_retains_the_complete_left_prefix : forall left right result,
  JoinSelection left right result -> exists suffix, result = left ++ suffix.
Proof.
  intros left right result H. induction H.
  - exists []. now rewrite app_nil_r.
  - exact IHJoinSelection.
  - destruct IHJoinSelection as [suffix ->]. exists (entry :: suffix). now rewrite <- app_assoc.
Qed.

Theorem selected_entries_retain_their_complete_payload_property :
  forall (property : CV.Value -> Prop) left right result,
  JoinSelection left right result ->
  Forall (fun entry => property (complete_payload entry)) left ->
  Forall (fun entry => property (complete_payload entry)) right ->
  Forall (fun entry => property (complete_payload entry)) result.
Proof.
  intros property left right result H. induction H; intros Hleft Hright.
  - exact Hleft.
  - inversion Hright; subst. apply IHJoinSelection; assumption.
  - inversion Hright; subst. apply IHJoinSelection; [|assumption].
    apply Forall_app. split; [assumption|constructor; [assumption|constructor]].
Qed.

Theorem meet_and_difference_keep_exact_left_entries : forall left right entry,
  (In entry (meet_selection left right) <->
    In entry left /\ id_present (elem_id entry) right = true) /\
  (In entry (difference_selection left right) <->
    In entry left /\ id_present (elem_id entry) right = false).
Proof.
  intros. unfold meet_selection, difference_selection. repeat rewrite filter_In.
  rewrite negb_true_iff. tauto.
Qed.

Theorem meet_does_not_replace_left_payload_with_same_id_right_payload :
  forall left right,
  elem_id left = elem_id right -> meet_selection [left] [right] = [left].
Proof. intros. unfold meet_selection, id_present; cbn. now rewrite H, Nat.eqb_refl. Qed.

Theorem a_refused_conflict_check_cannot_supply_a_join_result : forall left entry rest result,
  conflict_check left entry = false -> ~ JoinSelection left (entry :: rest) result.
Proof. intros left entry rest result Hfalse H. inversion H; subst; congruence. Qed.

Variable join_call : list Entry -> list Entry -> option (list Entry).

Definition ActualJoinAt left right result :=
  join_call left right = Some result /\ JoinSelection left right result.

Theorem actual_join_transports_only_the_observed_result : forall left right result other,
  ActualJoinAt left right result -> join_call left right = Some other -> other = result.
Proof. intros left right result other [Hcall Hselection] Hother. congruence. Qed.

End Composition.

Section EntrySource.
Context {Source Entry Builder Payload : Type}.
Variable source_builder : Source -> nat -> option Builder.
Variable builder_entries : Builder -> list Payload.
Variable allocated_id : Source -> nat -> nat -> option nat.
Variable built_entry : Source -> nat -> nat -> option Entry.
Variable elem_id : Entry -> nat.
Variable entry_payload : Entry -> Payload.

Record EntryAt source builder_position entry_position entry : Prop := {
  entry_builder : exists builder payload,
    source_builder source builder_position = Some builder /\
    nth_error (builder_entries builder) entry_position = Some payload /\
    entry_payload entry = payload;
  entry_allocation : allocated_id source builder_position entry_position = Some (elem_id entry);
  entry_actual_result : built_entry source builder_position entry_position = Some entry
}.

Theorem original_builder_coordinates_determine_the_complete_entry :
  forall source builder_position entry_position first second,
  EntryAt source builder_position entry_position first ->
  EntryAt source builder_position entry_position second -> first = second.
Proof. intros source builder_position entry_position first second Hfirst Hsecond. destruct Hfirst, Hsecond. congruence. Qed.

Variable replacement_call : Source -> Entry -> Payload -> option Entry.
Variable relabel_call : Source -> Entry -> Entry -> option (list Entry).

Definition ReplacementAt source original payload replaced result :=
  replacement_call source original payload = Some replaced /\
  elem_id replaced = elem_id original /\ entry_payload replaced = payload /\
  relabel_call source original replaced = Some result.

Theorem replacement_keeps_identity_and_the_actual_new_payload :
  forall source original payload replaced result,
  ReplacementAt source original payload replaced result ->
  elem_id replaced = elem_id original /\ entry_payload replaced = payload /\
  relabel_call source original replaced = Some result.
Proof. intros source original payload replaced result [_ H]. exact H. Qed.

End EntrySource.

Section CanonicalEvents.
Context {Source Entry Core : Type}.
Variable source_event_groups : Source -> list (list Entry).
Variable excluded_data_entry : Source -> Entry -> bool.
Variable emitted_entries : Source -> list Entry.
Variable elem_id : Entry -> nat.
Variable emitted_fragment : Source -> Entry -> option CV.Value.
Variable unsorted_events sorted_events : Source -> list (nat * CV.Value).
Variable actual_sort : list (nat * CV.Value) -> list (nat * CV.Value).
Variable merge_call : CV.Value -> CV.Value -> option CV.Value.
Variable finish_envelope : Source -> CV.Value -> option CV.Value.
Variable encoded_result : Source -> option CV.Value.
Variable completed_core : Source -> option Core.
Variable core_encoding : Source -> Core -> option CV.Value.
Variable event_eq_dec : forall (first second : nat * CV.Value), {first = second} + {first <> second}.

Definition EventsAt source :=
  emitted_entries source = filter (fun entry => negb (excluded_data_entry source entry))
    (List.concat (source_event_groups source)) /\
  Forall2 (fun entry event => fst event = elem_id entry /\
    emitted_fragment source entry = Some (snd event))
    (emitted_entries source) (unsorted_events source) /\
  sorted_events source = actual_sort (unsorted_events source) /\
  Permutation (unsorted_events source) (sorted_events source) /\
  StronglySorted (fun first second => fst first <= fst second) (sorted_events source) /\
  forall id,
    filter (fun event => Nat.eqb id (fst event)) (unsorted_events source) =
    filter (fun event => Nat.eqb id (fst event)) (sorted_events source).

Inductive MergeEvents : CV.Value -> list (nat * CV.Value) -> CV.Value -> Prop :=
| merge_done : forall value, MergeEvents value [] value
| merge_next : forall current id fragment events next result,
    merge_call current fragment = Some next -> MergeEvents next events result ->
    MergeEvents current ((id, fragment) :: events) result.

Definition EncodedAt source merged value := completed_core source = None /\ EventsAt source /\
  MergeEvents CV.VMapNil (sorted_events source) merged /\
  finish_envelope source merged = Some value /\ encoded_result source = Some value.

Definition CoreEncodedAt source core value := completed_core source = Some core /\
  core_encoding source core = Some value /\ encoded_result source = Some value.

Theorem every_emitted_fragment_keeps_its_exact_selected_entry :
  forall source position entry event,
  EventsAt source -> nth_error (emitted_entries source) position = Some entry ->
  nth_error (unsorted_events source) position = Some event ->
  fst event = elem_id entry /\ emitted_fragment source entry = Some (snd event).
Proof.
  intros source position entry event [_ [Hrows _]]. revert position entry event.
  induction Hrows; intros [|position] entry event Hentry Hevent; cbn in *; try discriminate.
  - inversion Hentry; inversion Hevent; subst. assumption.
  - eapply IHHrows; eassumption.
Qed.

Theorem sorting_retains_every_emitted_occurrence : forall source event,
  EventsAt source ->
  count_occ event_eq_dec (unsorted_events source) event =
  count_occ event_eq_dec (sorted_events source) event.
Proof.
  intros source event [_ [_ [_ [Hpermutation _]]]]. apply Permutation_count_occ. exact Hpermutation.
Qed.

Theorem equal_id_events_retain_their_original_order : forall source id,
  EventsAt source ->
  filter (fun event => Nat.eqb id (fst event)) (sorted_events source) =
  filter (fun event => Nat.eqb id (fst event)) (unsorted_events source).
Proof. intros source id [_ [_ [_ [_ [_ Hstable]]]]]. symmetry. apply Hstable. Qed.

Theorem a_late_merge_refusal_cannot_supply_a_completed_encoding :
  forall prefix id fragment rest value,
  merge_call prefix fragment = None -> ~ MergeEvents prefix ((id, fragment) :: rest) value.
Proof. intros prefix id fragment rest value Hnone Hmerge. inversion Hmerge; subst. congruence. Qed.

Variable common_decode : CV.Value -> option nat.
Definition completed_module source :=
  match encoded_result source with None => None | Some value => common_decode value end.

Theorem an_encoding_refusal_publishes_no_completed_module : forall source,
  encoded_result source = None -> completed_module source = None.
Proof. intros. unfold completed_module. now rewrite H. Qed.

Theorem the_common_decoder_receives_the_exact_encoded_result : forall source merged value,
  EncodedAt source merged value -> completed_module source = common_decode value.
Proof. intros source merged value [_ [_ [_ [_ Hvalue]]]]. unfold completed_module. now rewrite Hvalue. Qed.

Theorem completed_cores_keep_their_direct_encoding_path : forall source core value,
  CoreEncodedAt source core value ->
  completed_module source = common_decode value /\
  forall merged other, ~ EncodedAt source merged other.
Proof.
  intros source core value [Hcore [Hencoding Hvalue]]. split.
  - unfold completed_module. now rewrite Hvalue.
  - intros merged other [Hnone _]. congruence.
Qed.

End CanonicalEvents.

Definition fixture_entry := (nat * CV.Value)%type.
Definition fixture_field_type := Raw.node "arrow"%string
  [Raw.node "rewrite"%string [CV.VString [10]];
   Raw.node "pathmap"%string [CV.VString [11]; Raw.node "rewrite"%string [CV.VString [10]]]].
Definition fixture_context := P.raw_list
  [P.raw_list [Raw.text "typed"%string; CV.VString [50]; fixture_field_type]].
Definition fixture_freshness := P.raw_list
  [P.raw_list [Raw.text "fresh"%string; CV.VString [60]; CV.VString [70]]].
Definition fixture_payload := P.raw_map
  [(P.key_context, fixture_context);
   (P.key_premises, fixture_freshness);
   (P.key_left, CV.VString [30]); (P.key_right, CV.VString [40])].
Definition fixture_left : fixture_entry := (4, fixture_payload).
Definition fixture_right : fixture_entry := (7, CV.VString [70]).
Definition fixture_changed : fixture_entry := (4, CV.VString [999]).

Example shared_ancestor_identity_does_not_duplicate_the_complete_entry :
  JoinSelection fst (fun _ _ => true) [fixture_left] [fixture_left; fixture_right]
    [fixture_left; fixture_right].
Proof.
  eapply join_shared; [reflexivity|reflexivity|].
  eapply join_added; [reflexivity|reflexivity|]. constructor.
Qed.

Example meet_retains_the_left_payload_even_after_same_id_replacement :
  meet_selection fst [fixture_left; fixture_right] [fixture_changed] = [fixture_left] /\
  difference_selection fst [fixture_left; fixture_right] [fixture_changed] = [fixture_right].
Proof. split; reflexivity. Qed.

Example source_payload_retains_equation_context_premises_and_orientation :
  snd fixture_left = P.raw_map
    [(P.key_context, fixture_context);
     (P.key_premises, fixture_freshness);
     (P.key_left, CV.VString [30]); (P.key_right, CV.VString [40])].
Proof. reflexivity. Qed.

Example the_module_field_uses_the_existing_complete_type_readback :
  Raw.SelectedTypeAt P.control_intern
    (D.Arrow (D.RewriteType (D.Category 10))
      (D.PathMapType (D.Category 11) (D.RewriteType (D.Category 10)))) fixture_field_type.
Proof.
  unfold Raw.SelectedTypeAt, fixture_field_type. cbn [D.type_observation RewriteContextWireProjection.select_wire].
  repeat econstructor; reflexivity.
Qed.

Definition fixture_declaration owner position := match owner, position with
| 0, 1 => Some 20 | 1, 2 => Some 10 | _, _ => None end.
Definition fixture_import owner position := match owner, position with
| 0, 0 => Some (55, 1) | 0, 1 => Some (10, 1) | _, _ => None end.
Definition fixture_lookup owner path := match owner, path with
| 0, [20] => Some (20, 0) | 0, [55; 10] | 0, [10] => Some (10, 1) | _, _ => None end.
Definition fixture_order owner position path := match owner, path with
| 0, [20] => Nat.ltb 1 position | 0, [55; 10] | 0, [10] => true | _, _ => false end.
Definition FixtureResolution := @ResolutionAt nat nat (nat * nat)
  fixture_declaration (fun declaration => declaration) fixture_import
  (fun form => match form with (55, owner) => Some (55, owner) | _ => None end)
  (fun form => match form with (10, owner) => Some (10, owner) | _ => None end)
  (fun path => hd 0 path)
  fixture_lookup fixture_order.

Example qualified_and_unqualified_imports_keep_the_same_returned_owner :
  FixtureResolution 0 3 [55; 10] 10 1 /\ FixtureResolution 0 3 [10] 10 1.
Proof.
  split.
  - eapply qualified_resolution with (import_position := 0) (form := (55, 1))
      (alias := 55) (child := 1) (rest := [10]) (declaration_position := 2) (declaration := 10);
      discriminate || reflexivity.
  - eapply unqualified_resolution with (import_position := 1) (form := (10, 1))
      (child := 1) (declaration_position := 2) (declaration := 10);
      reflexivity.
Qed.

Example a_forward_reference_has_no_accepted_local_resolution :
  ~ FixtureResolution 0 0 [20] 20 0.
Proof. eapply rejected_reference_order_has_no_resolution. reflexivity. Qed.

Example a_late_conflicting_entry_cannot_publish_the_successful_prefix :
  ~ JoinSelection fst (fun _ entry => negb (Nat.eqb (fst entry) 7))
    [] [fixture_left; fixture_right] [fixture_left].
Proof.
  intros Hjoin. inversion Hjoin; subst; cbn in *; try discriminate.
  eapply a_refused_conflict_check_cannot_supply_a_join_result; [|eassumption]. reflexivity.
Qed.

Module S := RewriteCanonicalExtensionTransport.S.
Module F := RewriteCanonicalExtensionTransport.F.
Module O := RewriteCanonicalExtensionTransport.O.
Module P10 := RewriteCanonicalExtensionTransport.P10.
Module E := RewriteCanonicalExtensionTransport.E.
Module Boundary := RewriteCanonicalExtensionTransport.Boundary.
Module Prem := RewriteCanonicalExtensionTransport.Prem.
Module G := RewriteCanonicalExtensionTransport.G.
Module Wire := RewriteCanonicalExtensionTransport.Wire.
Module T := RewriteCanonicalExtensionTransport.T.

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

Context {Candidate TypeField : Type}.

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


Variable encoded_result : Source -> option CV.Value.
Variable actual_input : Source -> CV.Value.
Variable decode_input : CV.Value -> option Candidate.
Variable read_graph_member : CV.Value -> option CV.Value.
Variable read_rules : CV.Value -> list CV.Value.
Variable read_type_fields : CV.Value -> list (TypeField * CV.Value).
Variable read_field : CV.Value -> TypeField -> option CV.Value.
Variable read_contexts : Source -> CV.Value -> list Source.
Variable read_context : CV.Value -> S.RuleReference -> option CV.Value.
Variable read_bindings : CV.Value -> list CV.Value.
Variable compile_context : Source -> CV.Value -> option S.SourceRule.

Definition ModuleInputAt source value :=
  encoded_result source = Some value /\ actual_input source = value /\
  source_candidate source = decode_input value /\
  graph_member source = read_graph_member value /\
  original_rules source = read_rules value /\
  source_contexts source = read_contexts source value.

Definition ModuleTypesAt source candidate :=
  type_fields source = map fst (read_type_fields (actual_input source)) /\
  Forall2 (fun entry row => fst row = fst entry /\
    read_field (actual_input source) (fst entry) = Some (snd entry) /\
    type_observation source (snd entry) = Some (field_wire source (fst entry)) /\
    Raw.TypeValueAt (intern_name source) (snd entry) (field_wire source (fst entry)) /\
    Wire.decode_wire (field_wire source (fst entry)) = D.type_observation (field_type source (fst entry)) /\
    G.normalize_registered_value_type (ordinary_sorts source) (graph_declarations source)
      (P.common_type (field_type source (fst entry))) = Some (snd row))
    (read_type_fields (actual_input source)) (candidate_types candidate).

Definition ModuleContextAt source context rows := exists snapshot,
  read_context (actual_input source) (context_reference context) = Some snapshot /\
  raw_context context = read_bindings snapshot /\
  compile_context context snapshot = Some (context_program context) /\
  CanonicalContextAt context rows.

Definition ModuleContextsAt source candidate :=
  Forall2 (fun context row => fst row = context /\ context_parent context = source /\
    ordinary_sorts context = ordinary_sorts source /\
    graph_declarations context = graph_declarations source /\
    S.lookup_rule (source_theory source) (context_reference context) = Some (context_program context) /\
    ModuleContextAt source context (snd row)) (source_contexts source) (candidate_contexts candidate).

Theorem the_module_type_readback_derives_the_complete_canonical_type_roster :
  forall source candidate,
  ModuleTypesAt source candidate ->
  P.TypeFieldsAt ordinary_sorts graph_declarations type_fields field_wire field_type candidate_types source candidate.
Proof.
  intros source candidate [Hfields Hrows]. unfold P.TypeFieldsAt. rewrite Hfields.
  clear Hfields. induction Hrows; cbn; [constructor|]. constructor; [|exact IHHrows].
  destruct H as [Hfield [Hraw [Hwire [Hreadback [Hdecode Hnormalize]]]]].
  split; [exact Hfield|]. split; assumption.
Qed.

Theorem each_module_type_row_uses_the_same_returned_payload :
  forall source candidate value position entry row,
  ModuleInputAt source value -> ModuleTypesAt source candidate ->
  nth_error (read_type_fields value) position = Some entry ->
  nth_error (candidate_types candidate) position = Some row ->
  read_field value (fst entry) = Some (snd entry) /\
  type_observation source (snd entry) = Some (field_wire source (fst entry)) /\ fst row = fst entry.
Proof.
  intros source candidate value position entry row [_ [Hinput _]] [_ Hrows].
  rewrite Hinput in Hrows. revert position entry row.
  induction Hrows; intros [|position] entry row Hentry Hrow; cbn in *; try discriminate.
  - inversion Hentry; inversion Hrow; subst. tauto.
  - eapply IHHrows; eassumption.
Qed.

Theorem local_module_decode_connections_derive_complete_common_admission :
  forall source value candidate rows,
  ModuleInputAt source value -> decode_input value = Some candidate ->
  (extension_present source = true <-> P.UsesExtension intern_name graph_member original_rules source) ->
  (extension_present source = true -> source_version source = 3 \/ source_version source = 4) ->
  candidate_theory candidate = source_theory source ->
  P.GraphMetadataAt (intern_name source) (graph_member source) (graph_declarations source) ->
  P.CompiledRulesAt source (source_theory source) intern_name original_rules compiled_rule evidence_constructor rows ->
  P.MetadataChecks (ordinary_sorts source) (graph_declarations source) (ordinary_constructors source) rows ->
  candidate_graphs candidate = graph_declarations source ->
  candidate_headers candidate = P.derived_headers (source_theory source) rows ->
  candidate_registrations candidate = P.derived_registrations rows ->
  ModuleTypesAt source candidate -> ModuleContextsAt source candidate ->
  CanonicalCandidateAt source candidate rows.
Proof.
  intros source value candidate rows [_ [_ [Hsource _]]] Hdecode Hpresence Hversion Htheory Hgraph
    Hrules Hchecks Hgraphs Hheaders Hregistrations Htypes Hcontexts.
  constructor; try assumption.
  - now rewrite Hsource.
  - now apply the_module_type_readback_derives_the_complete_canonical_type_roster.
  - unfold P.ContextFieldsAt. induction Hcontexts; constructor; [|exact IHHcontexts].
    destruct H as [Hcontext [Hparent [Hordinary [Hcontext_graphs [Hprogram [snapshot [Hsnapshot [Hbindings [Hcompile Hrows]]]]]]]]].
    repeat first [assumption | split].
Qed.

Context {Entry Core : Type}.
Variable source_event_groups : Source -> list (list Entry).
Variable excluded_data_entry : Source -> Entry -> bool.
Variable emitted_entries : Source -> list Entry.
Variable elem_id : Entry -> nat.
Variable emitted_fragment : Source -> Entry -> option CV.Value.
Variable unsorted_events sorted_events : Source -> list (nat * CV.Value).
Variable actual_sort : list (nat * CV.Value) -> list (nat * CV.Value).
Variable merge_call : CV.Value -> CV.Value -> option CV.Value.
Variable finish_envelope : Source -> CV.Value -> option CV.Value.
Variable completed_core : Source -> option Core.
Variable core_encoding : Source -> Core -> option CV.Value.

Corollary either_encoding_path_supplies_the_same_complete_common_candidate :
  forall source value candidate rows,
  ((exists merged, EncodedAt source_event_groups excluded_data_entry emitted_entries elem_id
      emitted_fragment unsorted_events sorted_events actual_sort merge_call finish_envelope
      encoded_result completed_core source merged value) \/
   (exists core, CoreEncodedAt encoded_result completed_core core_encoding source core value)) ->
  ModuleInputAt source value -> decode_input value = Some candidate ->
  (extension_present source = true <-> P.UsesExtension intern_name graph_member original_rules source) ->
  (extension_present source = true -> source_version source = 3 \/ source_version source = 4) ->
  candidate_theory candidate = source_theory source ->
  P.GraphMetadataAt (intern_name source) (graph_member source) (graph_declarations source) ->
  P.CompiledRulesAt source (source_theory source) intern_name original_rules compiled_rule evidence_constructor rows ->
  P.MetadataChecks (ordinary_sorts source) (graph_declarations source) (ordinary_constructors source) rows ->
  candidate_graphs candidate = graph_declarations source ->
  candidate_headers candidate = P.derived_headers (source_theory source) rows ->
  candidate_registrations candidate = P.derived_registrations rows ->
  ModuleTypesAt source candidate -> ModuleContextsAt source candidate ->
  (match encoded_result source with
   | Some returned => decode_input returned
   | None => None
   end) = Some candidate /\ CanonicalCandidateAt source candidate rows.
Proof.
  intros source value candidate rows Hencoding Hinput Hdecode Hpresence Hversion Htheory Hgraph
    Hrules Hchecks Hgraphs Hheaders Hregistrations Htypes Hcontexts.
  assert (Hreturned : encoded_result source = Some value).
  { destruct Hencoding as [[merged [_ [_ [_ [_ Hvalue]]]]] | [core [_ [_ Hvalue]]]];
      exact Hvalue. }
  split.
  - now rewrite Hreturned.
  - eapply local_module_decode_connections_derive_complete_common_admission; eassumption.
Qed.

End CompleteCandidateConnection.

End RewriteModuleExtensionTransport.
