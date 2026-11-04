From Stdlib Require Import List Bool PeanoNat Lia Strings.String NArith.
From PrattailWpdaRuntime Require Import TermParamReaderProjection TermContextItemsProjection.
From IntegratedRewrite Require Import RewriteSourceBoundTyping.
Import ListNotations.
Module Params := TermParamReaderProjection.TermParamReaderProjection.
Module U := RewriteSourceBoundTyping.RewriteSourceBoundTyping.
Module B := RewriteSourceBoundTyping.B.
Module Fields := RewriteSourceBoundTyping.Fields.
Module Q := RewriteSourceBoundTyping.Q.
Module O := RewriteSourceBoundTyping.O.
Module G := RewriteSourceBoundTyping.G.
Module C := RewriteSourceBoundTyping.C.
Module F := RewriteSourceBoundTyping.F.
Module D := RewriteSourceBoundTyping.D.
Module T := RewriteSourceBoundTyping.T.
Module H := RewriteProducerBinding.H.
Module E := RewriteProducerBinding.E.
Module R := RewriteSourceBoundTyping.R.
Module Types := TermContextItemsProjection.TermContextItemsProjection.
Module Bridge := RewriteSourceBoundTyping.Bridge.

Module RewriteConstructorArguments.

Inductive ParameterRun (step : Params.Work -> Params.Step) : Params.Work -> list Params.Leaf -> Prop :=
| parameters_done : forall work,
    step work = Params.Done -> ParameterRun step work []
| parameters_continue : forall work rest observations leaves,
    step work = Params.Continue rest observations -> ParameterRun step rest leaves ->
    ParameterRun step work leaves
| parameters_yield : forall work leaf rest observations leaves,
    step work = Params.Yield leaf rest observations -> ParameterRun step rest leaves ->
    ParameterRun step work (leaf :: leaves).

Definition SourceParameters store root inherited leaves :=
  ParameterRun (Params.source_step store) (Params.source_initial store root inherited) leaves.

Theorem the_existing_reader_preserves_the_complete_semantic_parameter_roster : forall store work leaves,
  ParameterRun (Params.source_step store) work leaves ->
  ParameterRun (Params.reader_step (Params.view_reader (Params.project_store store))) work leaves.
Proof.
  intros store work leaves Hrun. induction Hrun.
  - constructor. now rewrite Params.original_step_correspondence.
  - eapply parameters_continue; [rewrite Params.original_step_correspondence; exact H|exact IHHrun].
  - eapply parameters_yield; [rewrite Params.original_step_correspondence; exact H|exact IHHrun].
Qed.

Theorem every_semantic_parameter_retains_its_original_handle_and_optional_ancestry :
  forall store root inherited work leaves,
  ParameterRun (Params.source_step store) work leaves ->
  Params.WorkOrigin store root inherited work ->
  Forall (fun leaf => Params.Origin store root inherited (Params.original_handle leaf) (Params.is_optional leaf)) leaves.
Proof.
  intros store root inherited work leaves Hrun. induction Hrun; intros Horigin.
  - constructor.
  - pose proof (Params.source_step_preserves_ancestry Horigin) as Hstep.
    rewrite H in Hstep. apply IHHrun. exact Hstep.
  - pose proof (Params.source_step_preserves_ancestry Horigin) as Hstep.
    rewrite H in Hstep. constructor; [exact (proj1 Hstep)|]. apply IHHrun. exact (proj2 Hstep).
Qed.

Theorem complete_source_parameters_have_their_authored_optional_ancestry : forall store root inherited leaves,
  SourceParameters store root inherited leaves ->
  Forall (fun leaf => Params.Origin store root inherited (Params.original_handle leaf) (Params.is_optional leaf)) leaves.
Proof.
  intros. eapply every_semantic_parameter_retains_its_original_handle_and_optional_ancestry; eauto.
  apply Params.initial_ancestry.
Qed.

Inductive SlotSource :=
| ParameterSlot (original : nat)
| TokenTextSlot (kind : nat)
| GuestBodySlot (open close kind : nat).

Record Slot := slot {
  slot_name : nat;
  slot_source : SlotSource;
  slot_optional : bool
}.

Definition ArgumentAssociation (leaves : list Params.Leaf) (slots : list Slot) argument position :=
  exists leaf field,
    nth_error leaves argument = Some leaf /\ nth_error slots position = Some field /\
    slot_source field = ParameterSlot (Params.original_handle leaf) /\
    slot_optional field = Params.is_optional leaf.

Definition CompleteAssociations leaves slots :=
  (forall argument leaf, nth_error leaves argument = Some leaf ->
    exists position, ArgumentAssociation leaves slots argument position) /\
  (forall position field original, nth_error slots position = Some field ->
    slot_source field = ParameterSlot original ->
    exists argument, ArgumentAssociation leaves slots argument position).

Theorem a_semantic_argument_uses_its_exact_parameter_at_an_independent_storage_position :
  forall leaves slots argument position,
  ArgumentAssociation leaves slots argument position ->
  argument < List.length leaves /\ position < List.length slots /\
  exists leaf field,
    nth_error leaves argument = Some leaf /\ nth_error slots position = Some field /\
    slot_source field = ParameterSlot (Params.original_handle leaf) /\
    slot_optional field = Params.is_optional leaf.
Proof.
  intros leaves slots argument position [leaf [field [Hleaf [Hfield Hsource]]]].
  split; [apply nth_error_Some; rewrite Hleaf; discriminate|].
  split; [apply nth_error_Some; rewrite Hfield; discriminate|]. eauto.
Qed.

Theorem auxiliary_capture_slots_do_not_acquire_semantic_parameter_identity :
  forall leaves slots argument position field,
  nth_error slots position = Some field ->
  (forall original, slot_source field <> ParameterSlot original) ->
  ~ ArgumentAssociation leaves slots argument position.
Proof.
  intros leaves slots argument position field Hfield Hcapture [leaf [other [Hleaf [Hother [Hsource Hoptional]]]]].
  assert (field = other) by congruence. subst other. eapply Hcapture. exact Hsource.
Qed.

Theorem a_changed_optional_flag_cannot_bind_the_same_parameter_occurrence :
  forall leaves slots argument position leaf field,
  nth_error leaves argument = Some leaf -> nth_error slots position = Some field ->
  slot_optional field <> Params.is_optional leaf ->
  ~ ArgumentAssociation leaves slots argument position.
Proof.
  intros leaves slots argument position leaf field Hleaf Hfield Hflag
    [other_leaf [other_field [Hother_leaf [Hother_field [Hsource Hoptional]]]]].
  assert (leaf = other_leaf) by congruence. assert (field = other_field) by congruence.
  subst other_leaf other_field. contradiction.
Qed.

Theorem absent_parameter_occurrences_prevent_complete_argument_association :
  forall leaves slots argument leaf,
  nth_error leaves argument = Some leaf ->
  (forall position, ~ ArgumentAssociation leaves slots argument position) ->
  ~ CompleteAssociations leaves slots.
Proof. intros leaves slots argument leaf Hleaf Hmissing Hcomplete.
  destruct (proj1 Hcomplete argument leaf Hleaf) as [position Hposition]. eapply Hmissing. exact Hposition.
Qed.

Theorem every_parameter_storage_slot_retains_a_semantic_source_occurrence :
  forall leaves slots position field original,
  CompleteAssociations leaves slots -> nth_error slots position = Some field ->
  slot_source field = ParameterSlot original ->
  exists argument leaf, nth_error leaves argument = Some leaf /\
    Params.original_handle leaf = original /\ slot_optional field = Params.is_optional leaf /\
    ArgumentAssociation leaves slots argument position.
Proof.
  intros leaves slots position field original [_ Hreverse] Hfield Hsource.
  destruct (Hreverse position field original Hfield Hsource) as [argument Hassociation].
  pose proof Hassociation as [leaf [other [Hleaf [Hother [Horigin Hoptional]]]]].
  assert (other = field) by congruence. subst other.
  exists argument, leaf. split; [exact Hleaf|]. split; [congruence|]. auto.
Qed.

Definition ConsistentArgumentValues leaves slots (arguments : list F.Value)
    (stored : list (option F.Value)) :=
  CompleteAssociations leaves slots /\
  List.length arguments = List.length leaves /\ List.length stored = List.length slots /\
  forall argument position, ArgumentAssociation leaves slots argument position ->
    exists value, nth_error arguments argument = Some value /\ nth_error stored position = Some (Some value).

Theorem every_associated_storage_occurrence_has_the_declared_argument_value :
  forall leaves slots arguments stored argument position value,
  ConsistentArgumentValues leaves slots arguments stored ->
  ArgumentAssociation leaves slots argument position -> nth_error arguments argument = Some value ->
  nth_error stored position = Some (Some value).
Proof.
  intros leaves slots arguments stored argument position value [_ [_ [_ Hall]]] Hassociation Hvalue.
  destruct (Hall argument position Hassociation) as [observed [Hargument Hstored]]. congruence.
Qed.

Theorem repeated_storage_occurrences_cannot_disagree :
  forall leaves slots arguments stored argument first second left right,
  ConsistentArgumentValues leaves slots arguments stored ->
  ArgumentAssociation leaves slots argument first -> ArgumentAssociation leaves slots argument second ->
  nth_error stored first = Some (Some left) -> nth_error stored second = Some (Some right) -> left = right.
Proof.
  intros leaves slots arguments stored argument first second left right [_ [_ [_ Hall]]] Hfirst Hsecond Hleft Hright.
  destruct (Hall argument first Hfirst) as [first_value [Hargument Hstored]].
  destruct (Hall argument second Hsecond) as [second_value [Hargument' Hstored']]. congruence.
Qed.

Theorem an_uninterpreted_parameter_occurrence_refuses_complete_constructor_arguments :
  forall leaves slots arguments stored argument position,
  ArgumentAssociation leaves slots argument position -> nth_error stored position = Some None ->
  ~ ConsistentArgumentValues leaves slots arguments stored.
Proof.
  intros leaves slots arguments stored argument position Hassociation Hmissing [_ [_ [_ Hall]]].
  destruct (Hall argument position Hassociation) as [value [_ Hvalue]]. congruence.
Qed.

Definition MetadataProjection {Metadata : Type} (project : Slot -> Metadata) slots metadata :=
  Forall2 (fun source observed => observed = project source) slots metadata.

Theorem the_refined_metadata_producer_uses_the_existing_complete_layout :
  forall Metadata (project : Slot -> Metadata) slots,
  MetadataProjection project slots (map project slots).
Proof. intros Metadata project slots. induction slots; constructor; auto. Qed.

Theorem complete_metadata_projection_preserves_the_exact_projected_roster :
  forall Metadata (project : Slot -> Metadata) slots metadata,
  MetadataProjection project slots metadata -> metadata = map project slots.
Proof. intros Metadata project slots metadata Hprojection. induction Hprojection; cbn; congruence. Qed.

Definition fixture_first := Params.Build_Leaf (Params.LSimple 10 100 20) false.
Definition fixture_guard := Params.Build_Leaf (Params.LGuardBody 20 200) true.
Definition fixture_binder := Params.Build_Leaf (Params.LAbstraction 12 300 301 30) false.
Definition fixture_second := Params.Build_Leaf (Params.LSimple 11 101 10) false.
Definition fixture_store : Params.SourceStore := Params.Build_SourceStore
  (fun sequence => match sequence with 0 => [10; 11; 12] | 1 => [20; 21] | _ => [] end)
  (fun original => match original with
    | 10 => Params.SSimple 100 20
    | 11 => Params.SOptional 1
    | 12 => Params.SAbstraction 300 301 30
    | 20 => Params.SGuardBody 200
    | 21 => Params.SOptional 2
    | _ => Params.SSimple 0 0 end).

Example the_existing_worklist_counts_guard_and_binder_after_optional_expansion :
  SourceParameters fixture_store 0 false [fixture_first; fixture_guard; fixture_binder].
Proof.
  eapply parameters_yield; [reflexivity|].
  eapply parameters_continue; [reflexivity|].
  eapply parameters_yield; [reflexivity|].
  eapply parameters_continue; [reflexivity|].
  eapply parameters_yield; [reflexivity|]. constructor. reflexivity.
Qed.

Definition fixture_first_slot := slot 100 (ParameterSlot 10) false.
Definition fixture_second_slot := slot 101 (ParameterSlot 11) false.
Definition fixture_guard_slot := slot 200 (ParameterSlot 20) true.
Definition fixture_binder_slot := slot 301 (ParameterSlot 12) false.
Definition fixture_token_slot := slot 400 (TokenTextSlot 9) true.
Definition fixture_guest_slot := slot 401 (GuestBodySlot 21 22 0) false.

Example semantic_parameter_order_can_differ_from_canonical_field_order :
  let leaves := [fixture_first; fixture_second] in
  let slots := [fixture_token_slot; fixture_second_slot; fixture_first_slot; fixture_guest_slot] in
  ArgumentAssociation leaves slots 0 2 /\ ArgumentAssociation leaves slots 1 1 /\
  CompleteAssociations leaves slots /\ List.length leaves <> List.length slots.
Proof.
  cbn zeta. split.
  - exists fixture_first, fixture_first_slot. repeat split; reflexivity.
  - split.
    + exists fixture_second, fixture_second_slot. repeat split; reflexivity.
    + split; [|discriminate]. split.
      * intros [|[|argument]] leaf Hleaf; cbn in Hleaf.
        -- injection Hleaf as <-. exists 2. exists fixture_first, fixture_first_slot. repeat split; reflexivity.
        -- injection Hleaf as <-. exists 1. exists fixture_second, fixture_second_slot. repeat split; reflexivity.
        -- destruct argument; discriminate.
      * intros [|[|[|[|position]]]] field original Hfield Hsource; cbn in Hfield.
        -- injection Hfield as <-. discriminate Hsource.
        -- injection Hfield as <-. exists 1. exists fixture_second, fixture_second_slot. repeat split; reflexivity.
        -- injection Hfield as <-. exists 0. exists fixture_first, fixture_first_slot. repeat split; reflexivity.
        -- injection Hfield as <-. discriminate Hsource.
        -- destruct position; discriminate.
Qed.

Example repeated_parameter_occurrences_keep_every_storage_position :
  ArgumentAssociation [fixture_first] [fixture_first_slot; fixture_token_slot; fixture_first_slot] 0 0 /\
  ArgumentAssociation [fixture_first] [fixture_first_slot; fixture_token_slot; fixture_first_slot] 0 2.
Proof. split; exists fixture_first, fixture_first_slot; repeat split; reflexivity. Qed.

Example an_auxiliary_capture_with_the_same_name_is_not_the_parameter :
  ~ ArgumentAssociation [fixture_first] [slot 100 (TokenTextSlot 9) false] 0 0.
Proof.
  eapply auxiliary_capture_slots_do_not_acquire_semantic_parameter_identity; [reflexivity|].
  intros original H. discriminate.
Qed.

Definition fixture_schema slot := match slot_source slot with
  | ParameterSlot original => Q.SchemaChild (if Nat.eqb original 10 then 8 else 7)
  | TokenTextSlot _ => Q.SchemaToken
  | GuestBodySlot _ _ _ => Q.SchemaOpaque 0
  end.

Example current_capture_free_metadata_order_disagrees_with_reordered_enum_fields :
  map fixture_schema [fixture_first_slot; fixture_second_slot] = [Q.SchemaChild 8; Q.SchemaChild 7] /\
  map fixture_schema [fixture_second_slot; fixture_first_slot] = [Q.SchemaChild 7; Q.SchemaChild 8] /\
  ~ MetadataProjection fixture_schema [fixture_second_slot; fixture_first_slot]
      (map fixture_schema [fixture_first_slot; fixture_second_slot]).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros Hprojection.
  apply complete_metadata_projection_preserves_the_exact_projected_roster in Hprojection. discriminate Hprojection.
Qed.

Example the_shared_layout_refinement_preserves_valid_surface_reordering :
  MetadataProjection fixture_schema [fixture_second_slot; fixture_first_slot]
    [Q.SchemaChild 7; Q.SchemaChild 8] /\
  ArgumentAssociation [fixture_first; fixture_second] [fixture_second_slot; fixture_first_slot] 0 1 /\
  ArgumentAssociation [fixture_first; fixture_second] [fixture_second_slot; fixture_first_slot] 1 0.
Proof.
  split; [repeat constructor|]. split;
    [exists fixture_first, fixture_first_slot|exists fixture_second, fixture_second_slot]; repeat split; reflexivity.
Qed.

Example equal_field_sorts_do_not_establish_parameter_identity :
  let same_sort := fun _ : Slot => Q.SchemaChild 7 in
  map same_sort [fixture_first_slot; fixture_second_slot] =
    map same_sort [fixture_second_slot; fixture_first_slot] /\
  ~ ArgumentAssociation [fixture_first; fixture_second] [fixture_second_slot; fixture_first_slot] 0 0.
Proof.
  cbn zeta. split; [reflexivity|]. intros [leaf [field [Hleaf [Hfield [Hsource Hflag]]]]].
  cbn in Hleaf, Hfield. injection Hleaf as <-. injection Hfield as <-. discriminate Hsource.
Qed.

Example a_parameter_slot_without_an_authored_argument_is_rejected :
  ~ CompleteAssociations [fixture_first] [fixture_first_slot; fixture_second_slot].
Proof.
  intros [_ Hreverse]. destruct (Hreverse 1 fixture_second_slot 11 eq_refl eq_refl)
    as [argument [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]]].
  destruct argument as [|argument]; cbn in Hleaf.
  - injection Hleaf as <-. injection Hfield as <-. discriminate Hsource.
  - destruct argument; discriminate.
Qed.

Example a_conflicting_repeated_occurrence_is_not_hidden_by_a_first_match :
  ~ ConsistentArgumentValues [fixture_first]
    [fixture_first_slot; fixture_token_slot; fixture_first_slot]
    [F.Bound (F.binding 20 20)]
    [Some (F.Bound (F.binding 20 20)); None; Some (F.Bound (F.binding 21 20))].
Proof.
  intros Hvalues. pose proof (repeated_storage_occurrences_cannot_disagree _ _ _ _ 0 0 2
    (F.Bound (F.binding 20 20)) (F.Bound (F.binding 21 20)) Hvalues
    (proj1 repeated_parameter_occurrences_keep_every_storage_position)
    (proj2 repeated_parameter_occurrences_keep_every_storage_position) eq_refl eq_refl) as Hequal.
  discriminate Hequal.
Qed.

Example equal_repeated_occurrences_preserve_the_auxiliary_slot :
  ConsistentArgumentValues [fixture_first]
    [fixture_first_slot; fixture_token_slot; fixture_first_slot]
    [F.Bound (F.binding 20 20)]
    [Some (F.Bound (F.binding 20 20)); None; Some (F.Bound (F.binding 20 20))].
Proof.
  split.
  - split.
    + intros [|argument] leaf Hleaf; cbn in Hleaf.
      * injection Hleaf as <-. exists 0. exact (proj1 repeated_parameter_occurrences_keep_every_storage_position).
      * destruct argument; discriminate.
    + intros [|[|[|position]]] field original Hfield Hsource; cbn in Hfield.
      * injection Hfield as <-. exists 0. exact (proj1 repeated_parameter_occurrences_keep_every_storage_position).
      * injection Hfield as <-. discriminate Hsource.
      * injection Hfield as <-. exists 0. exact (proj2 repeated_parameter_occurrences_keep_every_storage_position).
      * destruct position; discriminate.
  - split; [reflexivity|]. split; [reflexivity|].
    intros [|argument] position [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]]; cbn in Hleaf.
    + injection Hleaf as <-. destruct position as [|[|[|position]]]; cbn in Hfield.
      * exists (F.Bound (F.binding 20 20)). split; reflexivity.
      * injection Hfield as <-. discriminate Hsource.
      * exists (F.Bound (F.binding 20 20)). split; reflexivity.
      * destruct position; discriminate.
    + destruct argument; discriminate.
Qed.

Lemma complete_indexed_typing_preserves_semantic_argument_order :
  forall sorts contract literals scope values domains,
  List.length values = List.length domains ->
  (forall index value domain, nth_error values index = Some value -> nth_error domains index = Some domain ->
    T.RegisteredTyped sorts contract literals scope value domain) ->
  Forall2 (T.RegisteredTyped sorts contract literals scope) values domains.
Proof.
  intros sorts contract literals scope values. induction values as [|value values IH];
    intros [|domain domains] Hlength Htyped; cbn in Hlength; try discriminate.
  - constructor.
  - constructor.
    + exact (Htyped 0 value domain eq_refl eq_refl).
    + apply IH; [lia|]. intros index child expected Hchild Hexpected.
      exact (Htyped (S index) child expected Hchild Hexpected).
Qed.

Record TheoryBinderObservation := theory_binder {
  theory_binder_name : string;
  theory_binder_constructor : string;
  theory_binder_argument : nat;
  theory_binder_bound_sort : string;
  theory_binder_body_sort : string;
  theory_binder_result_sort : string;
  theory_binder_multiple : bool
}.

Section SourceConstructor.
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
Variable sorts : Source -> D.Sorts.
Variable reconstruction_plan : Source -> Category -> Entry -> option R.ConstructorPlan.
Variable descriptors : Source -> list R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.
Variable installed_bindings : Source -> list H.ConstructorBinding.
Variable installed_constructors : Source -> D.Constructors.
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

Definition SelectedConstructor := @B.BoundConstructor Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature
  installed_bindings installed_constructors installed_signature installed_sort recorded_grammar_label category_sort.

Definition SelectedUnaryScope := @U.UnaryScopeAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort sorts Field reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible.

Record BinderParameterAt source variant leaves domain argument original binder body ty metadata
    domain_type body_type domain_name body_name domain_sort body_sort function_sort : Prop := {
  binder_parameter_leaf : nth_error leaves argument = Some (Params.Build_Leaf (Params.LAbstraction original binder body ty) false);
  binder_parameter_arrow : source_type source ty = Types.Arrow domain_type body_type;
  binder_parameter_domain : source_type source domain_type = Types.Base domain_name;
  binder_parameter_body : source_type source body_type = Types.Base body_name;
  binder_parameter_metadata : In metadata (theory_binders source);
  binder_parameter_name : theory_binder_name metadata = String.append (variant_label variant)
    (String.append "::"%string (String.append (source_name source binder) (String.append "."%string (source_name source body))));
  binder_parameter_constructor : theory_binder_constructor metadata = variant_label variant;
  binder_parameter_ordinal : theory_binder_argument metadata = argument;
  binder_parameter_bound_name : theory_binder_bound_sort metadata = source_name source domain_name;
  binder_parameter_body_name : theory_binder_body_sort metadata = source_name source body_name;
  binder_parameter_result_name : theory_binder_result_sort metadata = source_type_name source ty;
  binder_parameter_single : theory_binder_multiple metadata = false;
  binder_parameter_bound_sort : resolve_sort source (theory_binder_bound_sort metadata) = Some domain_sort;
  binder_parameter_body_sort : resolve_sort source (theory_binder_body_sort metadata) = Some body_sort;
  binder_parameter_result_sort : resolve_sort source (theory_binder_result_sort metadata) = Some function_sort;
  binder_parameter_declared_argument : nth_error domain argument = Some function_sort;
  binder_parameter_function : D.unary_view (sorts source) function_sort 1 = Some (domain_sort, body_sort)
}.

Inductive SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient
    (interpret : list O.Frame -> nat -> F.Value -> nat -> Prop) : nat -> nat -> F.Value -> nat -> Prop :=
| required_child_argument : forall argument position original name ty type_name child_category child child_frames value expected,
    nth_error leaves argument = Some (Params.Build_Leaf (Params.LSimple original name ty) false) ->
    source_type source ty = Types.Base type_name ->
    source_type_name source ty = source_name source type_name ->
    grammar_category source (source_name source type_name) = Some child_category ->
    resolve_sort source (source_type_name source ty) = Some expected ->
    category_sort source child_category = Some expected ->
    nth_error domain argument = Some expected ->
    ArgumentAssociation leaves slots argument position ->
    Fields.FieldOccurrenceAt (context source) (nodes source) (codecs source) (category_sort source) (sorts source)
      limits frames ambient [] parent position canonical_source ri row projection
      (Q.SchemaChild child_category) (C.ChildRef child) (G.TypedChild child) 0 child child_category child_frames ->
    interpret child_frames child value expected ->
    SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
      leaves slots domain limits frames ambient interpret argument position value expected
| stored_function_argument : forall argument position original name ty domain_type body_type
    child_category child child_frames value function_sort domain_sort body_sort,
    nth_error leaves argument = Some (Params.Build_Leaf (Params.LSimple original name ty) false) ->
    source_type source ty = Types.Arrow domain_type body_type ->
    resolve_sort source (source_type_name source ty) = Some function_sort ->
    resolve_sort source (source_type_name source domain_type) = Some domain_sort ->
    resolve_sort source (source_type_name source body_type) = Some body_sort ->
    D.unary_view (sorts source) function_sort 1 = Some (domain_sort, body_sort) ->
    nth_error domain argument = Some function_sort ->
    ArgumentAssociation leaves slots argument position ->
    Fields.FieldOccurrenceAt (context source) (nodes source) (codecs source) (category_sort source) (sorts source)
      limits frames ambient [] parent position canonical_source ri row projection
      (Q.SchemaChild child_category) (C.ChildRef child) (G.TypedChild child) 0 child child_category child_frames ->
    interpret child_frames child value function_sort ->
    SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
      leaves slots domain limits frames ambient interpret argument position value function_sort
| unary_binder_argument : forall argument position original binder body_name ty metadata domain_type body_type
    domain_name result_name descriptor actions schemas body_tag schema prefix_fields raw_domain arity body binders
    function_sort domain_sort body_sort extended body_value,
    BinderParameterAt source variant leaves domain argument original binder body_name ty metadata
      domain_type body_type domain_name result_name domain_sort body_sort function_sort ->
    ArgumentAssociation leaves slots argument position ->
    position = List.length actions ->
    SelectedUnaryScope source ci ordinal ri category variant entry row projection descriptor parent canonical_source
      (source_name source domain_name) (source_name source result_name) actions schemas body_tag schema prefix_fields raw_domain arity body binders
      function_sort domain_sort body_sort limits frames ambient extended ->
    interpret extended body body_value body_sort ->
    SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
      leaves slots domain limits frames ambient interpret argument position (F.Bind binders body_value) function_sort.

Theorem source_arguments_retain_their_declared_semantic_sort :
  forall source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected,
  SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected ->
  nth_error domain argument = Some expected.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected Hargument.
  destruct Hargument; try assumption. destruct H. assumption.
Qed.

Theorem a_stored_argument_cannot_change_its_declared_semantic_sort :
  forall source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected other,
  nth_error domain argument = Some expected -> other <> expected ->
  ~ SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value other.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected other Hexpected Hwrong Hargument.
  apply source_arguments_retain_their_declared_semantic_sort in Hargument. congruence.
Qed.

Theorem each_source_argument_derives_typing_from_its_actual_child_or_scope :
  forall source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected contract literals,
  SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected ->
  (forall child_frames child child_value child_sort, child < parent -> interpret child_frames child child_value child_sort ->
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope child_frames ambient) child_value child_sort) ->
  T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient) value expected.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source
    leaves slots domain limits frames ambient interpret argument position value expected contract literals Hargument Hrecursive.
  destruct Hargument as
    [argument position original name ty type_name child_category child child_frames value expected
      Hleaf Htype Hname Hcategory Hsort Hcategory_sort Hdomain Hassociation Hoccurrence Hchild
    |argument position original name ty domain_type body_type child_category child child_frames value function_sort domain_sort body_sort
      Hleaf Htype Hfunction_sort Hdomain_sort Hbody_sort Hfunction Hdomain Hassociation Hoccurrence Hchild
    |argument position original binder body_name ty metadata domain_type body_type domain_name result_name
      descriptor actions schemas body_tag schema prefix_fields raw_domain arity body binders function_sort domain_sort body_sort
      extended body_value Hmetadata Hassociation Hposition Hscope Hbody].
  - pose proof Hoccurrence as [[_ _ _ Hframes] _].
    assert (Hsame : child_frames = frames).
    { eapply Fields.ordinary_fields_keep_the_incoming_lexical_frames; [|exact Hframes].
      unfold Fields.NonScope. intros raw_domain raw_arity raw_body Hequal. discriminate Hequal. }
    pose proof Hoccurrence as Htarget.
    apply Fields.each_field_occurrence_retains_its_actual_backward_source_target in Htarget.
    destruct Htarget as [target [declaration [Hbefore Hrest]]].
    subst child_frames. eapply Hrecursive; eauto.
  - pose proof Hoccurrence as [[_ _ _ Hframes] _].
    assert (Hsame : child_frames = frames).
    { eapply Fields.ordinary_fields_keep_the_incoming_lexical_frames; [|exact Hframes].
      unfold Fields.NonScope. intros raw_domain raw_arity raw_body Hequal. discriminate Hequal. }
    pose proof Hoccurrence as Htarget.
    apply Fields.each_field_occurrence_retains_its_actual_backward_source_target in Htarget.
    destruct Htarget as [target [declaration [Hbefore Hrest]]].
    subst child_frames. eapply Hrecursive; eauto.
  - eapply U.a_source_bound_unary_scope_types_only_its_actual_recursive_body with
      (interpret := interpret) (body_value := body_value) (contract := contract) (literals := literals) in Hscope;
      [|exact Hrecursive|exact Hbody].
    destruct Hscope as [reference [Hbinders [Hbefore Htyped]]]. now rewrite Hbinders.
Qed.

Record ConstructorAt source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret : Prop := {
  constructor_source_binding : SelectedConstructor source ci ordinal ri category variant entry row binding;
  constructor_same_signature : Q.context_signature (context source) = signature source;
  constructor_source_node : nth_error (nodes source) parent = Some canonical_source;
  constructor_source_index : fst canonical_source = ri;
  constructor_selected_row : Q.SelectedProjectionRow (context source) ri row projection;
  constructor_header : Q.HeaderMatches row (C.node_op (snd canonical_source));
  constructor_parameters : SourceParameters (parameter_store source) (parameter_context source category entry) false leaves;
  constructor_same_slots : source_slots source category entry = slots;
  constructor_complete_metadata : MetadataProjection (source_slot_schema source category entry) slots (Q.signature_fields row);
  constructor_canonical_field_count : List.length (C.node_fields (snd canonical_source)) = List.length slots;
  constructor_whole_decode : G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) =
    Some (G.typed_node typed_operator typed_fields);
  constructor_typed_field_count : List.length typed_fields = List.length slots;
  constructor_values : ConsistentArgumentValues leaves slots arguments stored;
  constructor_domain_count : List.length (H.semantic_domain binding) = List.length leaves;
  constructor_every_occurrence : forall argument position value expected,
    ArgumentAssociation leaves slots argument position -> nth_error arguments argument = Some value ->
    nth_error (H.semantic_domain binding) argument = Some expected ->
    SourceArgumentAt source ci ordinal ri category variant entry row projection parent canonical_source
      leaves slots (H.semantic_domain binding) limits frames ambient interpret argument position value expected;
  constructor_registered_result : D.lookup (H.semantic_result binding) (sorts source) = Some D.Syntax;
  constructor_unique_identities : NoDup (map fst (installed_constructors source));
  constructor_lexical_context : NoDup (map F.binder_identity (O.lexical_scope frames ambient))
}.

Theorem a_source_constructor_derives_its_complete_ordered_argument_typing :
  forall source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret literals,
  ConstructorAt source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) (T.ConstructorNodeContract (installed_constructors source)) literals
      (O.lexical_scope child_frames ambient) value expected) ->
  Forall2 (T.RegisteredTyped (sorts source) (T.ConstructorNodeContract (installed_constructors source)) literals
    (O.lexical_scope frames ambient)) arguments (H.semantic_domain binding).
Proof.
  intros source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret literals Hconstructor Hrecursive.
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

Theorem the_actual_source_constructor_has_registered_typing_and_retains_its_complete_decoded_node :
  forall source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret literals,
  ConstructorAt source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) (T.ConstructorNodeContract (installed_constructors source)) literals
      (O.lexical_scope child_frames ambient) value expected) ->
  T.RegisteredTyped (sorts source) (T.ConstructorNodeContract (installed_constructors source)) literals
    (O.lexical_scope frames ambient) (F.Node (H.semantic_constructor binding) arguments) (H.semantic_result binding) /\
  G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) =
    Some (G.typed_node typed_operator typed_fields).
Proof.
  intros source ci ordinal ri category variant entry row projection binding parent canonical_source
    leaves slots arguments stored typed_operator typed_fields limits frames ambient interpret literals Hconstructor Hrecursive.
  assert (Harguments : Forall2 (T.RegisteredTyped (sorts source)
    (T.ConstructorNodeContract (installed_constructors source)) literals (O.lexical_scope frames ambient))
    arguments (H.semantic_domain binding)).
  { eapply a_source_constructor_derives_its_complete_ordered_argument_typing; eauto. }
  destruct Hconstructor as [Hbinding Hsignature Hnode Hindex Hrow Hheader Hparameters Hslots Hmetadata Hfields Hdecode Htypedfields
    Hvalues Hdomains Hoccurrences Hresult Hunique Hscope].
  destruct Hbinding as [Hbound [Hcategory [sig [sort_name [shape [joined [production [recorded
    [Hsig [Hsort [Hjoin [Hproduction [Hrecorded [Hassembly [Hchecked [Hin Hview]]]]]]]]]]]]]]]].
  apply D.constructor_projection_is_exact in Hview; [|exact Hunique].
  destruct Hview as [Hcontract Hrest]. split; [|exact Hdecode].
  eapply T.RegisteredNode; [exact Hscope|exists D.Syntax; exact Hresult| |exact Hcontract|exact Harguments].
  clear -Harguments. induction Harguments; constructor; auto.
  eapply T.registered_typing_requires_known_result_sorts. exact H.
Qed.

Theorem a_binder_metadata_row_cannot_change_its_semantic_argument_ordinal :
  forall source variant leaves domain argument original binder body ty metadata
    domain_type body_type domain_name body_name domain_sort body_sort function_sort,
  theory_binder_argument metadata <> argument ->
  ~ BinderParameterAt source variant leaves domain argument original binder body ty metadata
    domain_type body_type domain_name body_name domain_sort body_sort function_sort.
Proof. intros source variant leaves domain argument original binder body ty metadata
  domain_type body_type domain_name body_name domain_sort body_sort function_sort Hwrong Hmetadata.
  destruct Hmetadata. contradiction.
Qed.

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

Theorem the_actual_generated_hol_entry_derives_standalone_function_typing :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body binders function_sort domain_sort body_sort limits frames ambient extended
    (interpret : list O.Frame -> nat -> F.Value -> nat -> Prop) body_value contract literals,
  SelectedHol source ci ordinal ri category variant entry row prefix hol final pair_index selected_domain ->
  CanonicalHolPair source category variant ->
  SelectedUnaryScope source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body binders
    function_sort domain_sort body_sort limits frames ambient extended ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope child_frames ambient) value expected) ->
  interpret extended body body_value body_sort ->
  exists reference, binders = [reference] /\ actions = [] /\ prefix_fields = [] /\
    C.node_fields (snd canonical_source) = [C.ScopeRef domain arity body] /\
    selected_domain = O.scope_domain schema /\ raw_result source category = O.scope_body_category schema /\
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient)
      (F.Bind [reference] body_value) function_sort.
Proof.
  intros source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body binders function_sort domain_sort body_sort limits frames ambient extended
    interpret body_value contract literals Hhol Hpair Hscope Hrecursive Hbody.
  pose proof Hhol as Hshape. apply B.actual_callback_provenance_derives_the_selected_unary_shape in Hshape.
  destruct Hshape as [_ [Hraw [Hraw_pair Hrest]]].
  pose proof Hscope as [Hsource Hsignature Hkind Hfields Hprefix].
  pose proof Hsource as Hjoins.
  apply Bridge.the_same_selected_source_entry_supplies_the_complete_binder_field_join in Hjoins.
  destruct Hjoins as [_ [Hnames [Hdomain [Hbody_category Hprefix_fields]]]].
  destruct Hpair as [actual_domain_name [actual_body_name [actual_domain [actual_body
    [Hactual_names [Hactual_body_name [Hactual_domain [Hactual_body Hactual_pair]]]]]]]].
  assert (Hdomain_equal : selected_domain = O.scope_domain schema) by congruence.
  assert (Hbody_equal : raw_result source category = O.scope_body_category schema) by congruence.
  apply Bridge.the_source_binder_preserves_both_complete_prefix_lengths in Hsource.
  destruct Hsource as [Hactions Hschemas]. rewrite Hraw in Hactions. cbn in Hactions.
  apply length_zero_iff_nil in Hactions. subst actions. cbn in Hprefix.
  apply length_zero_iff_nil in Hprefix. subst prefix_fields.
  eapply U.a_source_bound_unary_scope_types_only_its_actual_recursive_body with
    (interpret := interpret) (body_value := body_value) (contract := contract) (literals := literals) in Hscope;
    [|exact Hrecursive|exact Hbody].
  destruct Hscope as [reference [Hbinders [Hbefore Htyped]]].
  exists reference. split; [exact Hbinders|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hfields|]. split; [exact Hdomain_equal|]. split; assumption.
Qed.

Theorem source_derived_hol_application_reuses_existing_capture_avoiding_substitution :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body selected function_sort domain_sort body_sort limits frames ambient extended
    (interpret : list O.Frame -> nat -> F.Value -> nat -> Prop) body_value contract literals observe argument argument_object body_object,
  SelectedHol source ci ordinal ri category variant entry row prefix hol final pair_index selected_domain ->
  CanonicalHolPair source category variant ->
  SelectedUnaryScope source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body [selected]
    function_sort domain_sort body_sort limits frames ambient extended ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope child_frames ambient) value expected) ->
  interpret extended body body_value body_sort ->
  T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient) argument domain_sort ->
  T.ReplacementRostersFit argument (O.lexical_scope frames ambient) body_value ->
  T.encode_unary observe (T.unary_frames (rev (O.lexical_scope frames ambient))) argument = Some argument_object ->
  T.encode_unary observe (T.unary_frames (selected :: rev (O.lexical_scope frames ambient))) body_value = Some body_object ->
  T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient)
    (T.replace_lexical selected argument body_value) body_sort /\
  T.encode_unary observe (T.unary_frames (rev (O.lexical_scope frames ambient)))
    (T.replace_lexical selected argument body_value) = Some (DeBruijnSubstTRS.odbeta argument_object body_object).
Proof.
  intros source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    prefix hol final pair_index selected_domain domain_name body_name actions schemas body_tag schema prefix_fields
    domain arity body selected function_sort domain_sort body_sort limits frames ambient extended
    interpret body_value contract literals observe argument argument_object body_object
    Hhol Hpair Hscope Hrecursive Hbody Hargument Hfits Hargument_encoding Hbody_encoding.
  assert (Hview : D.unary_view (sorts source) function_sort 1 = Some (domain_sort, body_sort)).
  { destruct Hscope. assumption. }
  assert (Hfunction : T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient)
    (F.Bind [selected] body_value) function_sort).
  { pose proof Hscope as Hfunction.
    eapply the_actual_generated_hol_entry_derives_standalone_function_typing with
      (interpret := interpret) (body_value := body_value) (contract := contract) (literals := literals)
      in Hfunction; [|exact Hhol|exact Hpair|exact Hrecursive|exact Hbody].
    destruct Hfunction as (reference & Hroster & Ha & Hp & Hf & Hd & Hb & Htyped).
    injection Hroster as <-. exact Htyped. }
  eapply T.registered_unary_beta_refines_existing_capture_avoiding_substitution; eauto.
Qed.

End SourceConstructor.

Definition composed_name_label := list_ascii_of_string "Fixture::Name::Var"%string.
Definition composed_name_row := Q.signature_row 7 (RewriteProducerBinding.A.operator_layout 8 50 7 None)
  composed_name_label (inr (list_ascii_of_string "implicit-variable"%string, 0)) None [Q.SchemaVariable 8].
Definition composed_signature := map B.fixture_row B.fixture_accepted ++ [composed_name_row].
Definition composed_name_projection := Q.machine_row 7 (7%N, []) composed_name_label
  [Q.field_observation (RewriteSourceBoundTyping.P.ProjectVariable (Q.abstract_template Q.example_variable_template))
    [Q.example_variable_template] false].
Definition composed_context : Q.ProjectionContext unit unit := Q.projection_context unit unit tt tt
  composed_signature (map U.fixture_projection B.fixture_accepted ++ [composed_name_projection]).
Definition composed_roster (_ : unit) category := if Nat.eqb category 1 then [2] else B.fixture_roster.
Definition composed_layout (_ : unit) category := if Nat.eqb category 1 then [102] else B.fixture_roster.
Definition composed_variant entry := if Nat.eqb entry 102 then 2 else entry.
Definition composed_tag entry := if Nat.eqb entry 102 then 0 else entry.
Definition composed_discriminant entry := if Nat.eqb entry 102 then Some 7 else B.fixture_discriminant entry.
Definition composed_generated (_ : unit) (_ entry : nat) := if Nat.eqb entry 102 then Some 50 else Some (41 + entry).
Definition composed_qualified (_ : unit) category variant :=
  if Nat.eqb category 1 then composed_name_label else B.fixture_qualified variant.
Definition composed_fields (_ : unit) (_ entry : nat) :=
  Some (if Nat.eqb entry 102 then [Q.SchemaVariable 8] else B.fixture_fields entry).
Definition composed_payload (_ : unit) (_ entry : nat) :=
  Some (if Nat.eqb entry 102 then None else B.fixture_payload entry).
Definition composed_plan (_ : unit) (_ entry : nat) :=
  Some (if Nat.eqb entry 102 then R.DirectLeafPlan else B.fixture_plan entry).
Definition composed_descriptors := map (fun entry => R.ConstructorSlot (B.fixture_descriptor entry)) B.fixture_accepted ++
  [R.ConstructorSlot (R.descriptor 1 0 7 R.DirectLeafPlan)].
Definition composed_name_node := C.node (C.core_op 8 50 7 None) [C.VariableField (C.BoundVariable 0 0)].
Definition composed_proc_node := U.fixture_variable_node (C.BoundVariable 2 0).
Definition composed_ordinary_node := C.node (C.core_op 7 41 0 None) [C.ChildRef 0; C.ScopeRef 8 1 1].
Definition composed_hol_node := C.node (C.core_op 7 45 3 None) [C.ScopeRef 8 1 1].
Definition composed_nodes := [(7, composed_name_node); (1, composed_proc_node); (0, composed_ordinary_node); (3, composed_hol_node)].
Definition composed_category_sort (_ : unit) category :=
  if Nat.eqb category 7 then Some 10 else if Nat.eqb category 8 then Some 20 else None.
Definition composed_sorts : D.Sorts := [(10, D.Syntax); (20, D.Syntax); (30, D.Function 20 10 false)].
Definition composed_name_frame := O.frame 8 [F.binding 20 20].
Definition composed_proc_frame := O.frame 7 [F.binding 30 10].
Definition composed_local_frame := O.frame 8 [F.binding 10 20].
Definition composed_frames := [composed_name_frame; composed_proc_frame].
Definition composed_extended := composed_local_frame :: composed_frames.

Lemma composed_rows_are_completely_checked : Q.RowsChecked composed_context.
Proof. repeat constructor; vm_compute; reflexivity. Qed.

Lemma composed_rows_have_unique_grammar_operator_pairs : Q.UniqueOperatorPairs composed_signature.
Proof. unfold Q.UniqueOperatorPairs. cbn. repeat constructor; cbn; intuition discriminate. Qed.

Lemma composed_references_are_strictly_backward : C.well_formed_arena (map snd composed_nodes).
Proof.
  intros [|[|[|[|index]]]] references Hreferences; cbn in Hreferences.
  - injection Hreferences as <-. constructor.
  - injection Hreferences as <-. constructor.
  - injection Hreferences as <-. repeat constructor; lia.
  - injection Hreferences as <-. repeat constructor; lia.
  - destruct index; discriminate.
Qed.

Definition ComposedVariableAt codecs := @U.VariableAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => composed_nodes) (fun _ => codecs)
  composed_category_sort (fun _ => composed_sorts).

Example composed_name_variable_uses_the_actual_name_producer : forall codecs,
  ComposedVariableAt codecs tt 1 0 7 1 2 102 composed_name_row composed_name_projection 0 (7, composed_name_node)
    (C.BoundVariable 0 0) (F.binding 20 20) 20 (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None).
Proof.
  intros codecs. constructor; try reflexivity.
  - constructor; try reflexivity; try discriminate. split; reflexivity.
  - constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
        reflexivity.
      * repeat split; reflexivity.
      * split; [|constructor]. split; [exact I|].
        unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits.
        split; vm_compute; reflexivity.
    + exact composed_references_are_strictly_backward.
    + exact composed_rows_have_unique_grammar_operator_pairs.
    + constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
  - split.
    + intros left right left_reference right_reference Hleft. discriminate Hleft.
    + split.
      * change (NoDup [30; 20]). repeat constructor; cbn; intuition discriminate.
      * eapply O.reference_bound with (selected := composed_name_frame); try reflexivity.
        -- lia.
        -- exists D.Syntax. reflexivity.
Qed.

Example composed_proc_variable_uses_the_outer_proc_under_the_local_name_binder : forall codecs,
  ComposedVariableAt codecs tt 0 2 1 0 2 2 (B.fixture_row 2) (U.fixture_projection 2) 1 (1, composed_proc_node)
    (C.BoundVariable 2 0) (F.binding 30 10) 10 (O.scope_limits 8 8) 8 composed_extended [] (fun _ => None).
Proof.
  intros codecs. constructor; try reflexivity.
  - constructor; try reflexivity; try discriminate. split; reflexivity.
  - constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
        reflexivity.
      * repeat split; reflexivity.
      * split; [|constructor]. split; [exact I|].
        unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits.
        split; vm_compute; reflexivity.
    + exact composed_references_are_strictly_backward.
    + exact composed_rows_have_unique_grammar_operator_pairs.
    + constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
  - split.
    + intros left right left_reference right_reference Hleft. discriminate Hleft.
    + split.
      * change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
      * eapply O.reference_bound with (selected := composed_proc_frame); try reflexivity.
        -- lia.
        -- exists D.Syntax. reflexivity.
Qed.

Definition ComposedVariableInterpretation codecs frames root value expected :=
  exists ci ordinal ri category variant entry row projection canonical_source variable reference,
    value = F.Bound reference /\ ComposedVariableAt codecs tt ci ordinal ri category variant entry row projection root canonical_source
      variable reference expected (O.scope_limits 8 8) 8 frames [] (fun _ => None).

Lemma composed_variable_interpretation_derives_registered_typing : forall codecs frames root value expected contract literals,
  ComposedVariableInterpretation codecs frames root value expected ->
  T.RegisteredTyped composed_sorts contract literals (O.lexical_scope frames []) value expected.
Proof.
  intros codecs frames root value expected contract literals
    [ci [ordinal [ri [category [variant [entry [row [projection [canonical_source [variable [reference [Hvalue Hsource]]]]]]]]]]]].
  subst value. eapply U.a_source_variable_retains_its_actual_reference_field_and_registered_sort in Hsource.
  exact (proj2 (proj2 Hsource)).
Qed.

Definition ComposedUnaryScopeAt codecs := @U.UnaryScopeAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => composed_nodes) (fun _ => codecs)
  composed_category_sort (fun _ => composed_sorts) (nat * bool)%type composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true).

Example composed_ordinary_scope_retains_its_actual_name_prefix_and_proc_body : forall codecs,
  ComposedUnaryScopeAt codecs tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) (B.fixture_descriptor 0)
    2 (0, composed_ordinary_node) "Name"%string "Proc"%string [R.CategoryField 1 R.Required] [Q.SchemaChild 8] 0
    (O.scope_schema 8 7 1 (Some 1)) [C.ChildRef 0] 8 1 1 [F.binding 10 20] 30 20 10
    (O.scope_limits 8 8) composed_frames [] composed_extended.
Proof.
  intros codecs. constructor; try reflexivity.
  - constructor; try reflexivity.
    + constructor; try reflexivity. constructor; try reflexivity; try discriminate. split; reflexivity.
    + constructor; [reflexivity|constructor].
    + constructor; [reflexivity|constructor].
    + constructor; [constructor; exists "Name"%string; split; reflexivity|constructor].
    + constructor.
  - split; [|split; reflexivity]. constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
        reflexivity.
      * repeat split; reflexivity.
      * split.
        -- split.
           ++ split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. injection Hmaximum as <-. lia.
           ++ unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.U32Fits, Bytes.WordFits. vm_compute. reflexivity.
        -- constructor; [|constructor]. split; [lia|]. exists (1, composed_proc_node), (B.fixture_row 2). repeat split; reflexivity.
    + exact composed_references_are_strictly_backward.
    + exact composed_rows_have_unique_grammar_operator_pairs.
    + constructor. eapply O.scope_checked with (body_node := composed_proc_node) (domain_sort := 20) (body_sort := 10);
        try reflexivity.
      * exists D.Syntax. reflexivity.
      * exists D.Syntax. reflexivity.
      * intros maximum Hmaximum. injection Hmaximum as <-. lia.
      * cbn. lia.
      * cbn. lia.
      * constructor; [reflexivity|constructor].
      * change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
  - exists [G.TypedChild 0], (G.typed_op 7 41 0 None). split; reflexivity.
Qed.

Definition composed_parameters : Params.SourceStore := Params.Build_SourceStore
  (fun context => if Nat.eqb context 0 then [10; 12] else [])
  (fun original => if Nat.eqb original 10 then Params.SSimple 100 20 else Params.SAbstraction 300 301 30).
Definition composed_leaves := [fixture_first; fixture_binder].
Definition composed_slots := [fixture_first_slot; fixture_binder_slot].
Definition composed_values := [F.Bound (F.binding 20 20); F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10))].
Definition composed_slot_schema (_ : unit) (_ _ : nat) field :=
  match slot_source field with
  | ParameterSlot 12 => Q.SchemaScope (O.scope_schema 8 7 1 (Some 1))
  | _ => fixture_schema field
  end.
Definition composed_source_type (_ : unit) ty :=
  match ty with 20 => Types.Base 8 | 30 => Types.Arrow 20 10 | _ => Types.Base 7 end.
Definition composed_source_name (_ : unit) name :=
  match name with 8 => "Name"%string | 300 => "x"%string | 301 => "body"%string | _ => "Proc"%string end.
Definition composed_type_name (_ : unit) ty :=
  match ty with 20 => "Name"%string | 30 => "[Name -> Proc]"%string | _ => "Proc"%string end.
Definition composed_resolve_sort (_ : unit) name :=
  if String.eqb name "Name"%string then Some 20 else
  if String.eqb name "Proc"%string then Some 10 else
  if String.eqb name "[Name -> Proc]"%string then Some 30 else None.
Definition composed_binder_metadata := theory_binder "Ordinary::x.body"%string "Ordinary"%string 1
  "Name"%string "Proc"%string "[Name -> Proc]"%string false.

Definition ComposedConstructorAt codecs := @ConstructorAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => composed_nodes) (fun _ => codecs)
  composed_category_sort (fun _ => composed_sorts) composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true)
  (fun _ => [B.fixture_installed_binding]) (fun _ => [(99, ([20; 30], 10))])
  (fun _ constructor => if Nat.eqb constructor 99 then Some B.fixture_installed_signature else None)
  (fun _ sort => if Nat.eqb sort 10 then Some ("Proc"%string, E.SyntaxShape None) else None)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => composed_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then composed_slots else [])
  composed_slot_schema composed_source_type composed_source_name composed_type_name composed_resolve_sort (fun _ => [composed_binder_metadata]).

Lemma composed_arguments_cover_each_source_and_storage_occurrence :
  ConsistentArgumentValues composed_leaves composed_slots composed_values (map (@Some F.Value) composed_values).
Proof.
  split.
  - split.
    + intros [|[|argument]] leaf Hleaf; cbn in Hleaf.
      * injection Hleaf as <-. exists 0, fixture_first, fixture_first_slot. repeat split; reflexivity.
      * injection Hleaf as <-. exists 1, fixture_binder, fixture_binder_slot. repeat split; reflexivity.
      * destruct argument; discriminate.
    + intros [|[|position]] field original Hfield Hsource; cbn in Hfield.
      * injection Hfield as <-. exists 0, fixture_first, fixture_first_slot. repeat split; reflexivity.
      * injection Hfield as <-. exists 1, fixture_binder, fixture_binder_slot. repeat split; reflexivity.
      * destruct position; discriminate.
  - split; [reflexivity|]. split; [reflexivity|].
    intros [|[|argument]] [|[|position]] [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]];
      cbn in Hleaf, Hfield; try (destruct argument; discriminate); try (destruct position; discriminate);
      injection Hleaf as <-; injection Hfield as <-; try discriminate Hsource.
    + exists (F.Bound (F.binding 20 20)). split; reflexivity.
    + exists (F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10))). split; reflexivity.
Qed.

Example the_complete_ordinary_constructor_has_its_source_bound_argument_observations : forall codecs,
  ComposedConstructorAt codecs tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) B.fixture_installed_binding
    2 (0, composed_ordinary_node) composed_leaves composed_slots composed_values (map (@Some F.Value) composed_values)
    (G.typed_op 7 41 0 None) [G.TypedChild 0; G.TypedScope 8 1 1] (O.scope_limits 8 8) composed_frames []
    (ComposedVariableInterpretation codecs).
Proof.
  intros codecs. constructor; try reflexivity.
  - split.
    + constructor; try reflexivity; try discriminate. split; reflexivity.
    + split; [reflexivity|]. exists B.fixture_installed_signature, "Proc"%string, (E.SyntaxShape None),
        (E.sort_binding 7 10 None), 11, "Ordinary"%string. repeat split; try reflexivity.
      left. reflexivity.
  - apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
    reflexivity.
  - repeat split; reflexivity.
  - eapply parameters_yield; [reflexivity|]. eapply parameters_yield; [reflexivity|]. constructor. reflexivity.
  - repeat constructor.
  - exact composed_arguments_cover_each_source_and_storage_occurrence.
  - intros argument position value expected Hassociation Hvalue Hexpected.
    pose proof Hassociation as [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]].
    destruct argument as [|[|argument]]; cbn in Hvalue, Hexpected, Hleaf.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * eapply required_child_argument with (original := 10) (name := 100) (ty := 20) (type_name := 8)
          (child_category := 8) (child := 0) (child_frames := composed_frames); try reflexivity.
        -- exact Hassociation.
        -- split; [|split; reflexivity]. constructor.
           ++ constructor; try reflexivity.
              ** apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
                 reflexivity.
              ** repeat split; reflexivity.
              ** split; [split; exact I|]. constructor; [|constructor]. split; [lia|].
                 exists (7, composed_name_node), composed_name_row. repeat split; reflexivity.
           ++ exact composed_references_are_strictly_backward.
           ++ exact composed_rows_have_unique_grammar_operator_pairs.
           ++ constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
        -- do 11 eexists. split; [reflexivity|]. apply composed_name_variable_uses_the_actual_name_producer.
      * injection Hfield as <-. discriminate Hsource.
      * destruct position; discriminate.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * injection Hfield as <-. discriminate Hsource.
      * eapply unary_binder_argument with (original := 12) (binder := 300) (body_name := 301) (ty := 30)
          (metadata := composed_binder_metadata) (domain_type := 20) (body_type := 10) (domain_name := 8) (result_name := 7)
          (descriptor := B.fixture_descriptor 0) (actions := [R.CategoryField 1 R.Required]) (schemas := [Q.SchemaChild 8])
          (body_tag := 0) (schema := O.scope_schema 8 7 1 (Some 1)) (prefix_fields := [C.ChildRef 0])
          (raw_domain := 8) (arity := 1) (body := 1) (domain_sort := 20) (body_sort := 10) (extended := composed_extended).
        -- constructor; try reflexivity. left. reflexivity.
        -- exact Hassociation.
        -- reflexivity.
        -- apply composed_ordinary_scope_retains_its_actual_name_prefix_and_proc_body.
        -- do 11 eexists. split; [reflexivity|]. apply composed_proc_variable_uses_the_outer_proc_under_the_local_name_binder.
      * destruct position; discriminate.
    + destruct argument; discriminate.
  - change (NoDup [99]). repeat constructor; cbn; intuition discriminate.
  - change (NoDup [30; 20]). repeat constructor; cbn; intuition discriminate.
Qed.

Example the_actual_ordinary_constructor_composes_its_name_and_scoped_proc_arguments : forall (codecs : G.CodecEnvironment) literals,
  T.RegisteredTyped composed_sorts (T.ConstructorNodeContract [(99, ([20; 30], 10))]) literals
    (O.lexical_scope composed_frames []) (F.Node 99 composed_values) 10.
Proof.
  intros codecs literals.
  pose proof (the_complete_ordinary_constructor_has_its_source_bound_argument_observations codecs) as Hconstructor.
  eapply the_actual_source_constructor_has_registered_typing_and_retains_its_complete_decoded_node with
    (literals := literals) in Hconstructor.
  - exact (proj1 Hconstructor).
  - intros child_frames child value expected Hbefore Hinterpreted.
    eapply composed_variable_interpretation_derives_registered_typing. exact Hinterpreted.
Qed.

Definition ComposedHolBound := @B.BoundHolUnary unit nat nat nat
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) nat (nat * bool)%type
  (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (B.fixture_hol, S state))
  B.fixture_raw_fields B.fixture_pair B.fixture_plain B.fixture_sequence
  (fun _ _ => 7) (fun _ => [8]) (fun _ _ domain => Nat.eqb domain 8).

Lemma composed_hol_entry_retains_its_actual_callback_provenance :
  ComposedHolBound tt 0 4 3 0 4 4 (B.fixture_row 4) B.fixture_prefix B.fixture_hol 4 0 8.
Proof.
  pose proof B.the_generated_unary_fixture_is_bound_to_its_actual_callbacks_and_signature_row
    as [Hrow Htrace Hroster Hblocks Hpair Hordinal].
  constructor; try assumption; try reflexivity.
  constructor; try reflexivity; try discriminate. split; reflexivity.
Qed.

Example composed_hol_scope_retains_its_empty_prefix_and_actual_proc_body : forall codecs,
  ComposedUnaryScopeAt codecs tt 0 4 3 0 4 4 (B.fixture_row 4) (U.fixture_projection 4) (B.fixture_descriptor 4)
    3 (3, composed_hol_node) "Name"%string "Proc"%string [] [] 0
    (O.scope_schema 8 7 1 (Some 1)) [] 8 1 1 [F.binding 10 20] 30 20 10
    (O.scope_limits 8 8) composed_frames [] composed_extended.
Proof.
  intros codecs. constructor; try reflexivity.
  - constructor; try reflexivity.
    + constructor; try reflexivity. constructor; try reflexivity; try discriminate. split; reflexivity.
    + constructor.
    + constructor.
    + constructor.
    + constructor.
  - split; [|split; reflexivity]. constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
        reflexivity.
      * repeat split; reflexivity.
      * split.
        -- split.
           ++ split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. injection Hmaximum as <-. lia.
           ++ unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.U32Fits, Bytes.WordFits. vm_compute. reflexivity.
        -- constructor; [|constructor]. split; [lia|]. exists (1, composed_proc_node), (B.fixture_row 2). repeat split; reflexivity.
    + exact composed_references_are_strictly_backward.
    + exact composed_rows_have_unique_grammar_operator_pairs.
    + constructor. eapply O.scope_checked with (body_node := composed_proc_node) (domain_sort := 20) (body_sort := 10);
        try reflexivity.
      * exists D.Syntax. reflexivity.
      * exists D.Syntax. reflexivity.
      * intros maximum Hmaximum. injection Hmaximum as <-. lia.
      * cbn. lia.
      * cbn. lia.
      * constructor; [reflexivity|constructor].
      * change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
  - exists [], (G.typed_op 7 45 3 None). split; reflexivity.
Qed.

Example the_actual_hol_producer_composes_with_the_same_outer_proc_body : forall (codecs : G.CodecEnvironment) contract literals,
  T.RegisteredTyped composed_sorts contract literals (O.lexical_scope composed_frames [])
    (F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10))) 30.
Proof.
  intros codecs contract literals.
  pose proof (composed_hol_scope_retains_its_empty_prefix_and_actual_proc_body codecs) as Hscope.
  eapply the_actual_generated_hol_entry_derives_standalone_function_typing with
    (interpret := ComposedVariableInterpretation codecs) (body_value := F.Bound (F.binding 30 10))
    (contract := contract) (literals := literals) in Hscope.
  - destruct Hscope as (reference & Hroster & Ha & Hp & Hf & Hd & Hb & Htyped).
    injection Hroster as <-. exact Htyped.
  - exact composed_hol_entry_retains_its_actual_callback_provenance.
  - exists "Name"%string, "Proc"%string, 8, 7. repeat split; reflexivity.
  - intros child_frames child value expected Hbefore Hinterpreted.
    eapply composed_variable_interpretation_derives_registered_typing. exact Hinterpreted.
  - do 11 eexists. split; [reflexivity|]. apply composed_proc_variable_uses_the_outer_proc_under_the_local_name_binder.
Qed.

Example the_actual_hol_application_preserves_the_outer_proc_reference : forall (codecs : G.CodecEnvironment) contract literals,
  T.RegisteredTyped composed_sorts contract literals (O.lexical_scope composed_frames [])
    (T.replace_lexical (F.binding 10 20) (F.Bound (F.binding 20 20)) (F.Bound (F.binding 30 10))) 10 /\
  T.replace_lexical (F.binding 10 20) (F.Bound (F.binding 20 20)) (F.Bound (F.binding 30 10)) = F.Bound (F.binding 30 10).
Proof.
  intros codecs contract literals. split; [|reflexivity].
  pose proof (composed_hol_scope_retains_its_empty_prefix_and_actual_proc_body codecs) as Hscope.
  eapply source_derived_hol_application_reuses_existing_capture_avoiding_substitution with
    (interpret := ComposedVariableInterpretation codecs) (body_value := F.Bound (F.binding 30 10))
    (contract := contract) (literals := literals) (observe := fun _ => Some []) (argument := F.Bound (F.binding 20 20)) in Hscope.
  - exact (proj1 Hscope).
  - exact composed_hol_entry_retains_its_actual_callback_provenance.
  - exists "Name"%string, "Proc"%string, 8, 7. repeat split; reflexivity.
  - intros child_frames child value expected Hbefore Hinterpreted.
    eapply composed_variable_interpretation_derives_registered_typing. exact Hinterpreted.
  - do 11 eexists. split; [reflexivity|]. apply composed_proc_variable_uses_the_outer_proc_under_the_local_name_binder.
  - pose proof (composed_name_variable_uses_the_actual_name_producer codecs) as Hname.
    eapply U.a_source_variable_retains_its_actual_reference_field_and_registered_sort in Hname.
    exact (proj2 (proj2 Hname)).
  - constructor.
  - reflexivity.
  - reflexivity.
Qed.

Example the_name_variable_cannot_be_reclassified_as_a_proc : forall codecs,
  ~ ComposedVariableAt codecs tt 1 0 7 1 2 102 composed_name_row composed_name_projection 0 (7, composed_name_node)
    (C.BoundVariable 0 0) (F.binding 20 20) 10 (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None).
Proof. intros codecs [_ _ _ _ _ _ _ _ _ Hexpected]. discriminate Hexpected. Qed.

Example the_ordinary_constructor_cannot_select_an_unrelated_scope_body : forall codecs,
  ~ ComposedUnaryScopeAt codecs tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) (B.fixture_descriptor 0)
    2 (0, composed_ordinary_node) "Name"%string "Proc"%string [R.CategoryField 1 R.Required] [Q.SchemaChild 8] 0
    (O.scope_schema 8 7 1 (Some 1)) [C.ChildRef 0] 8 1 0 [F.binding 10 20] 30 20 10
    (O.scope_limits 8 8) composed_frames [] composed_extended.
Proof. intros codecs [_ _ _ Hfields]. discriminate Hfields. Qed.

Example the_ordinary_constructor_cannot_swap_semantic_arguments :
  ~ ConsistentArgumentValues composed_leaves composed_slots (rev composed_values) (map (@Some F.Value) composed_values).
Proof.
  intros Hvalues.
  assert (Hassociation : ArgumentAssociation composed_leaves composed_slots 0 0).
  { exists fixture_first, fixture_first_slot. repeat split; reflexivity. }
  pose proof (every_associated_storage_occurrence_has_the_declared_argument_value _ _ _ _ 0 0
    (F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10))) Hvalues Hassociation eq_refl) as Hstored.
  discriminate Hstored.
Qed.

Definition ComposedBinderParameterAt := @BinderParameterAt unit nat B.fixture_label (fun _ => composed_sorts)
  composed_source_type composed_source_name composed_type_name composed_resolve_sort (fun _ => [composed_binder_metadata]).

Example the_binder_metadata_cannot_use_the_prefix_argument_ordinal :
  ~ ComposedBinderParameterAt tt 0 composed_leaves [20; 30] 0 12 300 301 30 composed_binder_metadata 20 10 8 7 20 10 30.
Proof. eapply a_binder_metadata_row_cannot_change_its_semantic_argument_ordinal. discriminate. Qed.

Example the_authored_constructor_cannot_acquire_the_generated_hol_role : forall prefix hol final pair_index domain,
  ~ ComposedHolBound tt 0 0 0 0 0 0 (B.fixture_row 0) prefix hol final pair_index domain.
Proof.
  intros prefix hol final pair_index domain.
  eapply B.no_authored_position_can_be_reclassified_by_an_arbitrary_suffix_split. cbn. lia.
Qed.

End RewriteConstructorArguments.
