From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteSourceHeadOrigin RewriteFieldOccurrences
  RewriteCanonicalFieldReadback
  RewriteReflectedNativeSourceCalls.
From RuntimeGrammar Require Import InstalledFltTraversal.
Import ListNotations.
Module H := RewriteSourceHeadOrigin.RewriteSourceHeadOrigin.
Module Arena := RewriteSourceHeadOrigin.Arena.
Module Q := RewriteSourceHeadOrigin.Q.
Module C := RewriteSourceHeadOrigin.C.
Module P := RewriteSourceHeadOrigin.P.
Module E := RewriteSourceHeadOrigin.E.
Module U := RewriteSourceHeadOrigin.U.
Module V := RewriteSourceHeadOrigin.V.
Module B := RewriteSourceHeadOrigin.B.
Module EG := RewriteSourceHeadOrigin.EG.
Module Member := RewriteSourceHeadOrigin.Member.
Module K := RewriteSourceHeadOrigin.K.
Module Fields := RewriteFieldOccurrences.RewriteFieldOccurrences.
Module G := RewriteFieldOccurrences.G.
Module O := RewriteFieldOccurrences.O.
Module Readback := RewriteCanonicalFieldReadback.RewriteCanonicalFieldReadback.
Module T := RewriteCanonicalFieldReadback.T.
Module F := RewriteCanonicalFieldReadback.F.
Module D := RewriteCanonicalFieldReadback.D.
Module Admission := RewriteProjectionAdmission.RewriteProjectionAdmission.
Module Calls := RewriteReflectedNativeSourceCalls.RewriteReflectedNativeSourceCalls.
Module Traversal := InstalledFltTraversal.InstalledFltTraversal.

Module RewriteInstalledValueAdoption.

Record PublishedInput := published_input {
  input_graph : K.PublicationGraph;
  input_root : nat
}.

Definition PhysicalPublicationView graph publication := forall class node,
  publication class = Some node ->
  Member.NodeMember graph class (K.publication_label node) (K.publication_children node).

Record InputAdmissionAt graph publication root input : Prop := {
  admitted_physical_view : PhysicalPublicationView graph publication;
  admitted_source_closed : forall class, K.ReachableFrom publication [root] class ->
    exists node, publication class = Some node;
  admitted_exact_projection : exists projection : K.ReachabilityProjection publication [root],
    input_graph input = K.projection_graph _ _ projection /\
    K.projection_remap _ _ projection root = Some (input_root input) /\
    forall target node, input_graph input target = Some node ->
      exists original, K.projection_remap _ _ projection original = Some target
}.

Theorem an_admitted_input_has_the_same_physical_root_head_and_ordered_children :
  forall graph publication root input,
  InputAdmissionAt graph publication root input ->
  exists original children,
    publication root = Some original /\
    Member.NodeMember graph root (K.publication_label original) (K.publication_children original) /\
    input_graph input (input_root input) =
      Some {| K.publication_label := K.publication_label original; K.publication_children := children |} /\
    length children = length (K.publication_children original).
Proof.
  intros graph publication root input [Hphysical Hclosed [projection [Hgraph [Hroot Hcovered]]]].
  destruct (K.projection_roots_valid _ _ projection root (or_introl eq_refl)) as [original Horiginal].
  destruct (K.projection_nodes_exact _ _ projection root (input_root input) original Hroot Horiginal)
    as [children [Hchildren Hnode]].
  exists original, children. split; [exact Horiginal|]. split; [now apply Hphysical|].
  split; [now rewrite Hgraph|]. symmetry. now apply K.projected_children_preserve_order_and_arity in Hchildren.
Qed.

Theorem a_missing_reachable_source_node_refuses_input_admission : forall graph publication root input child,
  K.ReachableFrom publication [root] child -> publication child = None ->
  ~ InputAdmissionAt graph publication root input.
Proof.
  intros graph publication root input child Hreachable Hmissing [_ Hclosed _].
  destruct (Hclosed child Hreachable) as [node Hnode]. congruence.
Qed.

Theorem every_published_node_has_an_actual_reachable_original_head : forall graph publication root input target node,
  InputAdmissionAt graph publication root input -> input_graph input target = Some node ->
  exists original source,
    K.ReachableFrom publication [root] original /\ publication original = Some source /\
    Member.NodeMember graph original (K.publication_label source) (K.publication_children source) /\
    K.publication_label source = K.publication_label node /\
    length (K.publication_children source) = length (K.publication_children node).
Proof.
  intros graph publication root input target node [Hphysical Hclosed [projection [Hgraph [Hroot Hcovered]]]] Hnode.
  destruct (Hcovered target node Hnode) as [original Horiginal].
  assert (Hreachable : K.ReachableFrom publication [root] original).
  { apply (proj2 (K.projection_domain_exact _ _ projection original)). now exists target. }
  destruct (Hclosed original Hreachable) as [source Hsource].
  destruct (K.projection_nodes_exact _ _ projection original target source Horiginal Hsource)
    as [children [Hchildren Htarget]].
  rewrite Hgraph, Htarget in Hnode. injection Hnode as <-.
  exists original, source. split; [exact Hreachable|]. split; [exact Hsource|].
  split; [now apply Hphysical|]. split; [reflexivity|]. cbn.
  eapply K.projected_children_preserve_order_and_arity. exact Hchildren.
Qed.

Definition finish_adoption {Input : Type} tasks values
    (stage : Calls.Reply (K.Decision Input)) : option Input :=
  match Traversal.completed_root tasks values, stage with
  | Some _, Calls.Value (K.Proven input) => Some input
  | _, _ => None
  end.

Section StructuralAdoption.
Context {Owner Grammar Bindings Key : Type}.
Variable compare_key : Key -> Key -> comparison.
Variable canonical_class_key : EG.EGraph -> EG.ClassId -> Key.
Variable graph_head : EG.Symbol -> option B.OperatorObservation.
Variable concrete : list E.NodeObservation.
Variable source_owner installed_owner : Owner.
Variable context installed_context : Q.ProjectionContext Grammar Bindings.
Variable sources : list Q.SourceNode.
Variable codecs : G.CodecEnvironment.
Variable category_sorts : O.CategorySorts.
Variable sorts : D.Sorts.
Variable limits : O.ScopeLimits.
Variable frames : list O.Frame.
Variable ambient : list F.Binding.
Variable binder_roster : nat -> list F.Binding.
Variable roots : list nat.
Variable chunks : list Arena.SourceChunk.
Variable emitted : list P.MachineNode.
Variable graph : EG.EGraph.
Variable classes : list nat.

Definition CompleteFields parent source row projection typed :=
  forall position field, nth_error (C.node_fields (snd source)) position = Some field ->
  exists schema typed_field extended,
    nth_error (G.typed_node_fields typed) position = Some typed_field /\
    @Fields.FieldCarrierAt Grammar Bindings context sources codecs category_sorts sorts limits frames ambient
      (binder_roster position) parent position source (fst source) row projection schema field typed_field extended.

Record TypedSourceAt parent source row projection typed : Prop := {
  typed_source_selected : nth_error sources parent = Some source;
  typed_row_selected : Q.SelectedProjectionRow context (fst source) row projection;
  typed_source_header : Q.HeaderMatches row (C.node_op (snd source));
  typed_source_decoded : G.decode_typed_node codecs (Readback.selected_layout row) (snd source) = Some typed;
  typed_source_fields : CompleteFields parent source row projection typed
}.

Record StructuralAdoptionAt parent source row projection typed output : Prop := {
  adoption_owner : source_owner = installed_owner;
  adoption_context : context = installed_context;
  adoption_typed_source : TypedSourceAt parent source row projection typed;
  adoption_physical_source : H.SourceHeadAt compare_key canonical_class_key graph_head concrete context
    sources roots chunks emitted graph classes parent source output
}.

Theorem independent_source_and_loader_observations_construct_adoption :
  forall memo_lookup projection_limits max_nodes allocate machine_labels operator_labels labels
    requested machine_requested returned payload children count parent source row projection typed,
  H.SourceLoadObserved compare_key canonical_class_key graph_head memo_lookup projection_limits max_nodes allocate
    concrete machine_labels operator_labels source_owner installed_owner context installed_context labels
    sources roots chunks emitted requested machine_requested returned graph classes payload children count ->
  TypedSourceAt parent source row projection typed ->
  exists output, StructuralAdoptionAt parent source row projection typed output.
Proof.
  intros memo_lookup projection_limits max_nodes allocate machine_labels operator_labels labels
    requested machine_requested returned payload children count parent source row projection typed Hload Htyped.
  destruct (H.a_complete_source_call_derives_every_selected_main_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hload
    (typed_source_selected _ _ _ _ _ Htyped)) as [output Hhead].
  pose proof Hload as [[Howner Hcontext] Hrest].
  exists output. constructor; assumption.
Qed.

Theorem adoption_retains_the_exact_invocation_owner_and_context : forall parent source row projection typed output,
  StructuralAdoptionAt parent source row projection typed output ->
  source_owner = installed_owner /\ context = installed_context.
Proof. intros parent source row projection typed output Hvalue. destruct Hvalue; auto. Qed.

Theorem foreign_owner_cannot_supply_adoption : forall parent source row projection typed output,
  source_owner <> installed_owner -> ~ StructuralAdoptionAt parent source row projection typed output.
Proof. intros parent source row projection typed output Hforeign Hvalue. destruct Hvalue; contradiction. Qed.

Theorem another_installed_context_cannot_supply_adoption : forall parent source row projection typed output,
  context <> installed_context -> ~ StructuralAdoptionAt parent source row projection typed output.
Proof. intros parent source row projection typed output Hforeign Hvalue. destruct Hvalue; contradiction. Qed.

Theorem adoption_recovers_the_entire_original_typed_carrier : forall parent source row projection typed output,
  StructuralAdoptionAt parent source row projection typed output ->
  G.encode_typed_node codecs (Readback.selected_layout row) typed = Some (snd source).
Proof.
  intros parent source row projection typed output Hvalue. destruct Hvalue as [_ _ Htyped _].
  destruct Htyped. now apply G.canonical_node_round_trip.
Qed.

Theorem malformed_whole_payload_cannot_supply_adoption : forall parent source row projection typed output,
  G.decode_typed_node codecs (Readback.selected_layout row) (snd source) = None ->
  ~ StructuralAdoptionAt parent source row projection typed output.
Proof.
  intros parent source row projection typed output Hnone Hvalue.
  destruct Hvalue as [_ _ Htyped _]. destruct Htyped. congruence.
Qed.

Theorem fixed_source_decode_cannot_change_the_complete_typed_fields :
  forall parent source row projection first second first_class second_class,
  StructuralAdoptionAt parent source row projection first first_class ->
  StructuralAdoptionAt parent source row projection second second_class -> first = second.
Proof. intros parent source row projection first second first_class second_class Hleft Hright. destruct Hleft as [_ _ Hfirst _]. destruct Hright as [_ _ Hsecond _]. destruct Hfirst; destruct Hsecond; congruence. Qed.

Theorem adoption_composes_source_machine_and_class_coordinates : forall parent source row projection typed output,
  StructuralAdoptionAt parent source row projection typed output ->
  exists machine, nth_error roots parent = Some machine /\ nth_error classes machine = Some output.
Proof.
  intros parent source row projection typed output Hvalue. destruct Hvalue as [_ _ _ Hhead].
  destruct Hhead as [root [main [observation [Hsource [Hroot [Hclass Hrest]]]]]].
  now apply H.source_class_retains_both_exact_lookup_coordinates in Hclass.
Qed.

Theorem a_missing_source_root_cannot_return_a_class : forall parent source row projection typed output,
  nth_error roots parent = None -> ~ StructuralAdoptionAt parent source row projection typed output.
Proof.
  intros parent source row projection typed output Hnone Hvalue.
  destruct (adoption_composes_source_machine_and_class_coordinates _ _ _ _ _ _ Hvalue) as [machine [Hroot Hclass]]. congruence.
Qed.

Theorem adoption_retains_a_real_complete_physical_head : forall parent source row projection typed output,
  StructuralAdoptionAt parent source row projection typed output ->
  exists machine observation before prior_classes suffix mapped prepared symbol,
    nth_error roots parent = Some machine /\ nth_error concrete machine = Some observation /\
    length prior_classes = machine /\ classes = prior_classes ++ suffix /\
    K.ChildrenRemapped (nth_error prior_classes) (U.observation_children observation) mapped /\
    H.ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped prepared /\
    graph_head symbol = Some (fst (fst observation)) /\ Member.NodeMember graph output symbol prepared.
Proof.
  intros parent source row projection typed output Hvalue. destruct Hvalue as [_ _ _ Hhead].
  destruct Hhead as [machine [main [observed [Hsource [Hroot [Hclass [Hmain [Hobservation [Horigin Hloaded]]]]]]]]].
  destruct Hloaded as [observation [before [prior [suffix [mapped [prepared [symbol Hloaded]]]]]]].
  exists machine, observation, before, prior, suffix, mapped, prepared, symbol. tauto.
Qed.

Theorem complete_adoption_retains_each_original_field :
  forall parent source row projection typed output position field,
  StructuralAdoptionAt parent source row projection typed output ->
  nth_error (C.node_fields (snd source)) position = Some field ->
  exists schema typed_field extended,
    nth_error (G.typed_node_fields typed) position = Some typed_field /\
    @Fields.FieldCarrierAt Grammar Bindings context sources codecs category_sorts sorts limits frames ambient
      (binder_roster position) parent position source (fst source) row projection schema field typed_field extended.
Proof. intros parent source row projection typed output position field Hvalue Hfield. destruct Hvalue as [_ _ Htyped _]. destruct Htyped. eauto. Qed.

Theorem complete_adoption_retains_each_reference_category_and_frame :
  forall parent source row projection typed output position field occurrence reference,
  StructuralAdoptionAt parent source row projection typed output ->
  nth_error (C.node_fields (snd source)) position = Some field ->
  nth_error (C.field_refs field) occurrence = Some reference ->
  exists schema typed_field extended category,
    nth_error (G.typed_node_fields typed) position = Some typed_field /\
    @Fields.FieldOccurrenceAt Grammar Bindings context sources codecs category_sorts sorts limits frames ambient
      (binder_roster position) parent position source (fst source) row projection schema field typed_field
      occurrence reference category extended /\ Admission.TypedReference context sources parent category reference.
Proof.
  intros parent source row projection typed output position field occurrence reference Hvalue Hfield Hreference.
  destruct (complete_adoption_retains_each_original_field _ _ _ _ _ _ _ _ Hvalue Hfield)
    as [schema [typed_field [extended [Htyped Hcarrier]]]].
  destruct (@Fields.every_original_reference_has_its_exact_category_and_frame_transition Grammar Bindings context sources codecs
    category_sorts sorts limits frames ambient (binder_roster position) parent position source (fst source) row projection
    schema field typed_field extended occurrence reference Hcarrier Hreference) as [category Hcategory].
  exists schema, typed_field, extended, category. auto.
Qed.

Theorem ordinary_adopted_fields_keep_outer_frames :
  forall parent source row projection typed output position field,
  StructuralAdoptionAt parent source row projection typed output ->
  nth_error (C.node_fields (snd source)) position = Some field -> Fields.NonScope field ->
  exists schema typed_field,
    @Fields.FieldCarrierAt Grammar Bindings context sources codecs category_sorts sorts limits frames ambient
      (binder_roster position) parent position source (fst source) row projection schema field typed_field frames.
Proof.
  intros parent source row projection typed output position field Hvalue Hfield Hordinary.
  destruct (complete_adoption_retains_each_original_field _ _ _ _ _ _ _ _ Hvalue Hfield)
    as [schema [typed_field [extended [Htyped Hcarrier]]]].
  assert (Eframes : extended = frames).
  { destruct Hcarrier. eapply Fields.ordinary_fields_keep_the_incoming_lexical_frames; eassumption. }
  subst extended. eauto.
Qed.

Theorem adopted_scope_extends_exactly_one_ordered_roster :
  forall parent source row projection typed output position domain arity body,
  StructuralAdoptionAt parent source row projection typed output ->
  nth_error (C.node_fields (snd source)) position = Some (C.ScopeRef domain arity body) ->
  arity = length (binder_roster position) /\
  exists schema typed_field,
    @Fields.FieldCarrierAt Grammar Bindings context sources codecs category_sorts sorts limits frames ambient
      (binder_roster position) parent position source (fst source) row projection schema (C.ScopeRef domain arity body)
      typed_field (O.frame domain (binder_roster position) :: frames).
Proof.
  intros parent source row projection typed output position domain arity body Hvalue Hfield.
  destruct (complete_adoption_retains_each_original_field _ _ _ _ _ _ _ _ Hvalue Hfield)
    as [schema [typed_field [extended [Htyped Hcarrier]]]].
  assert (Eframes : extended = O.frame domain (binder_roster position) :: frames /\ arity = length (binder_roster position)).
  { destruct Hcarrier. eapply Fields.scope_fields_use_exactly_the_fixed_binder_roster; eassumption. }
  destruct Eframes as [-> Harity]. split; [exact Harity|]. eauto.
Qed.

Theorem wrong_scope_roster_length_refuses : forall parent source row projection typed output position domain arity body,
  nth_error (C.node_fields (snd source)) position = Some (C.ScopeRef domain arity body) ->
  arity <> length (binder_roster position) -> ~ StructuralAdoptionAt parent source row projection typed output.
Proof.
  intros parent source row projection typed output position domain arity body Hfield Hwrong Hvalue.
  apply Hwrong. exact (proj1 (adopted_scope_extends_exactly_one_ordered_roster _ _ _ _ _ _ _ _ _ _ Hvalue Hfield)).
Qed.

Record ReferenceAdoptionAt parent source row projection typed output position category variable reference ambient_lookup : Prop := {
  reference_structural : StructuralAdoptionAt parent source row projection typed output;
  reference_original_field : nth_error (C.node_fields (snd source)) position = Some (C.VariableField variable);
  reference_original_schema : nth_error (Q.signature_fields row) position = Some (Q.SchemaVariable category);
  reference_checked : O.CheckedReferenceView category_sorts sorts (O.limit_scope_depth limits)
    frames ambient ambient_lookup category variable reference
}.

Theorem adopted_object_references_have_their_actual_lexical_type :
  forall parent source row projection typed output position category variable reference ambient_lookup contract literals,
  ReferenceAdoptionAt parent source row projection typed output position category variable reference ambient_lookup ->
  T.RegisteredTyped sorts contract literals (O.lexical_scope frames ambient)
    (F.Bound reference) (F.binder_category reference).
Proof.
  intros parent source row projection typed output position category variable reference ambient_lookup contract literals Hreference.
  destruct Hreference as [_ _ _ [Hfaithful [Hunique Hview]]].
  eapply O.checked_object_references_derive_registered_typing; eassumption.
Qed.

Theorem an_adopted_reference_cannot_change_its_lexical_identity :
  forall parent source row projection typed output position category variable first second ambient_lookup,
  ReferenceAdoptionAt parent source row projection typed output position category variable first ambient_lookup ->
  ReferenceAdoptionAt parent source row projection typed output position category variable second ambient_lookup -> first = second.
Proof.
  intros parent source row projection typed output position category variable first second ambient_lookup Hfirst Hsecond.
  destruct Hfirst as [_ _ _ [_ [_ Hfirst]]], Hsecond as [_ _ _ [_ [_ Hsecond]]].
  eapply O.a_checked_reference_is_determined_by_its_environment; eassumption.
Qed.

Theorem an_invalid_bound_slot_cannot_supply_adoption :
  forall parent source row projection typed output position category depth slot selected reference ambient_lookup,
  nth_error frames depth = Some selected -> nth_error (O.frame_roster selected) slot = None ->
  ~ ReferenceAdoptionAt parent source row projection typed output position category
      (C.BoundVariable depth slot) reference ambient_lookup.
Proof.
  intros parent source row projection typed output position category depth slot selected reference ambient_lookup Hframe Hslot Hreference.
  destruct Hreference as [_ _ _ [_ [_ Hview]]].
  eapply O.a_missing_frame_slot_cannot_supply_an_object_reference; eassumption.
Qed.

Theorem an_unknown_ambient_reference_cannot_supply_adoption :
  forall parent source row projection typed output position category identity reference ambient_lookup,
  ambient_lookup identity = None ->
  ~ ReferenceAdoptionAt parent source row projection typed output position category
      (C.FreeVariable identity) reference ambient_lookup.
Proof.
  intros parent source row projection typed output position category identity reference ambient_lookup Hmissing Hreference.
  destruct Hreference as [_ _ _ [_ [_ Hview]]].
  eapply O.unknown_ambient_bytes_cannot_supply_an_object_reference; eassumption.
Qed.

Theorem adopted_scopes_retain_the_exact_existing_scope_judgment :
  forall parent source row projection typed output position domain arity body,
  StructuralAdoptionAt parent source row projection typed output ->
  nth_error (C.node_fields (snd source)) position = Some (C.ScopeRef domain arity body) ->
  exists schema,
    O.ScopeView category_sorts sorts (map snd sources) schema limits frames ambient (binder_roster position)
      (C.ScopeRef domain arity body) body (O.frame domain (binder_roster position) :: frames).
Proof.
  intros parent source row projection typed output position domain arity body Hadoption Hfield.
  destruct (complete_adoption_retains_each_original_field _ _ _ _ _ _ _ _ Hadoption Hfield)
    as [schema [typed_field [extended [Htyped Hcarrier]]]].
  destruct Hcarrier as [_ _ _ Hframes]. inversion Hframes; subst.
  - exfalso. match goal with H : Fields.NonScope _ |- _ => eapply H; reflexivity end.
  - match goal with H : O.ScopeView _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (O.a_scope_view_preserves_its_exact_body_and_single_frame _ _ _ _ _ _ _ _ _ _ _ _ _ H)
        as [_ [Hequal _]]; subst extended; eauto end.
Qed.

Definition RootPublicationAt parent (output : nat) (publication : K.PublicationGraph) : Prop :=
  exists machine observation before prior suffix mapped prepared node,
    nth_error roots parent = Some machine /\ nth_error concrete machine = Some observation /\
    length prior = machine /\ classes = prior ++ suffix /\
    K.ChildrenRemapped (nth_error prior) (U.observation_children observation) mapped /\
    H.ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped prepared /\
    publication output = Some node /\ graph_head (K.publication_label node) = Some (fst (fst observation)) /\
    K.publication_children node = prepared.

Theorem publication_keeps_the_complete_prepared_root_child_vector : forall parent output publication,
  RootPublicationAt parent output publication ->
  exists machine observation before prior suffix mapped node,
    nth_error roots parent = Some machine /\ nth_error concrete machine = Some observation /\
    length prior = machine /\ classes = prior ++ suffix /\
    K.ChildrenRemapped (nth_error prior) (U.observation_children observation) mapped /\
    H.ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped (K.publication_children node) /\
    publication output = Some node /\ graph_head (K.publication_label node) = Some (fst (fst observation)).
Proof.
  intros parent output publication [machine [observation [before [prior [suffix [mapped [prepared [node H]]]]]]]].
  destruct H as [Hmachine [Hobservation [Hlength [Hclasses [Hremap [Hprepare [Hnode [Hhead Hchildren]]]]]]]].
  exists machine, observation, before, prior, suffix, mapped, node. rewrite Hchildren. tauto.
Qed.

Definition CompleteAdoptionAt parent source row projection typed output publication tasks values stage input :=
  StructuralAdoptionAt parent source row projection typed output /\
  Traversal.completed_root tasks values = Some output /\
  stage = Calls.Value (K.Proven input) /\
  InputAdmissionAt graph publication output input /\ RootPublicationAt parent output publication.

Theorem completed_adoption_joins_the_source_root_to_the_exact_published_input :
  forall parent source row projection typed output publication tasks values stage input,
  CompleteAdoptionAt parent source row projection typed output publication tasks values stage input ->
  tasks = [] /\ values = [output] /\ stage = Calls.Value (K.Proven input) /\
  source_owner = installed_owner /\ context = installed_context /\
  exists machine observation original children,
    nth_error roots parent = Some machine /\ nth_error classes machine = Some output /\
    nth_error concrete machine = Some observation /\
    graph_head (K.publication_label original) = Some (fst (fst observation)) /\
    Member.NodeMember graph output (K.publication_label original) (K.publication_children original) /\
    input_graph input (input_root input) =
      Some {| K.publication_label := K.publication_label original; K.publication_children := children |} /\
    length children = length (K.publication_children original).
Proof.
  intros parent source row projection typed output publication tasks values stage input
    [Hadopt [Hcomplete [Hstage [Hadmit [machine [observation [before [prior [suffix [mapped [prepared [node [Hmachine [Hobservation [Hprior_length [Hclasses [Hremap [Hprepare [Hnode [Hhead Hprepared]]]]]]]]]]]]]]]]]]]].
  pose proof (adoption_composes_source_machine_and_class_coordinates _ _ _ _ _ _ Hadopt) as [other [Hother Hclass]].
  assert (other = machine) by congruence. subst other.
  pose proof (adoption_retains_the_exact_invocation_owner_and_context _ _ _ _ _ _ Hadopt) as [Howner Hcontext].
  pose proof (Traversal.successful_root_requires_complete_unique_result _ _ _ Hcomplete) as [Htasks Hvalues].
  destruct (an_admitted_input_has_the_same_physical_root_head_and_ordered_children _ _ _ _ Hadmit)
    as [original [children [Horiginal [Hmember [Hinput Hlength]]]]].
  assert (original = node) by congruence. subst original.
  split; [exact Htasks|]. split; [exact Hvalues|]. split; [exact Hstage|].
  split; [exact Howner|]. split; [exact Hcontext|]. exists machine, observation, node, children. tauto.
Qed.

Theorem completed_adoption_returns_only_the_bound_input :
  forall parent source row projection typed output publication tasks values stage input,
  CompleteAdoptionAt parent source row projection typed output publication tasks values stage input ->
  finish_adoption tasks values stage = Some input.
Proof.
  intros parent source row projection typed output publication tasks values stage input [_ [Hroot [Hstage _]]].
  unfold finish_adoption. now rewrite Hroot, Hstage.
Qed.

Theorem another_private_root_cannot_supply_completed_adoption :
  forall parent source row projection typed output publication tasks values stage input other,
  Traversal.completed_root tasks values = Some other -> other <> output ->
  ~ CompleteAdoptionAt parent source row projection typed output publication tasks values stage input.
Proof. intros parent source row projection typed output publication tasks values stage input other Hother Hwrong [_ [Hroot _]]. congruence. Qed.

Theorem a_changed_full_root_head_cannot_supply_completed_adoption :
  forall parent source row projection typed output publication tasks values stage input machine observation node,
  nth_error roots parent = Some machine -> nth_error concrete machine = Some observation ->
  publication output = Some node -> graph_head (K.publication_label node) <> Some (fst (fst observation)) ->
  ~ CompleteAdoptionAt parent source row projection typed output publication tasks values stage input.
Proof.
  intros parent source row projection typed output publication tasks values stage input machine observation node
    Hmachine Hobservation Hnode Hwrong [_ [_ [_ [_ [other [observed [before [prior [suffix [mapped [prepared [actual [Hother [Hobserved [Hprior_length [Hclasses [Hremap [Hprepare [Hactual [Hhead Hprepared]]]]]]]]]]]]]]]]]]]].
  assert (other = machine) by congruence. subst other.
  assert (observed = observation) by congruence. subst observed.
  assert (actual = node) by congruence. subst actual. contradiction.
Qed.

End StructuralAdoption.

Definition fixture_source := (0, RewriteProjectionArena.R.example_variable_source).
Definition fixture_typed := G.typed_node (G.typed_op 0 0 0 None) [G.TypedVariable (C.BoundVariable 0 1)].
Definition fixture_codecs : G.CodecEnvironment := fun _ => None.
Definition FixtureTypedSource := @TypedSourceAt unit unit Q.example_context H.direct_fixture_sources fixture_codecs
  O.example_category_sorts O.example_sorts (O.scope_limits 8 8) [O.example_two_binder_frame] [] (fun _ => []).

Theorem the_existing_repeated_variable_has_a_complete_typed_source :
  FixtureTypedSource 0 fixture_source Q.example_variable_declaration Q.example_variable_projection fixture_typed.
Proof.
  constructor; try reflexivity.
  - exact (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)).
  - repeat split; reflexivity.
  - intros [|position] field Hfield; cbn in Hfield; try (destruct position; discriminate).
    injection Hfield as <-.
    exists (Q.SchemaVariable 0), (G.TypedVariable (C.BoundVariable 0 1)), [O.example_two_binder_frame].
    split; [reflexivity|]. constructor.
    + constructor; try reflexivity.
      * exact (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)).
      * repeat split; reflexivity.
      * split; [split; [exact I|unfold RewriteProjectionAdmission.E.FieldPayloadFits, RewriteProjectionAdmission.B.U32Fits, RewriteProjectionAdmission.B.WordFits; vm_compute; repeat split; reflexivity]|constructor].
    + intros [|[|index]] refs Hrefs; cbn in Hrefs; try (destruct index; discriminate);
        injection Hrefs as <-; constructor.
    + exact Q.the_example_source_roster_has_unique_operator_pairs.
    + constructor. unfold Fields.NonScope. intros. discriminate.
Qed.

Definition FixtureAdoption owner := @StructuralAdoptionAt nat unit unit nat Nat.compare (fun _ class => class)
  H.direct_fixture_head H.repeated_variable_observations owner owner Q.example_context Q.example_context
  H.direct_fixture_sources fixture_codecs O.example_category_sorts O.example_sorts (O.scope_limits 8 8)
  [O.example_two_binder_frame] [] (fun _ => []) [1;3] H.direct_fixture_chunks H.direct_fixture_emitted
  (H.direct_fixture_graph 2) [0;1;0;1].

Theorem actual_source_loading_constructs_an_inhabited_typed_adoption : forall owner,
  exists output, FixtureAdoption owner 0 fixture_source Q.example_variable_declaration Q.example_variable_projection fixture_typed output.
Proof.
  intros owner. eapply independent_source_and_loader_observations_construct_adoption.
  - apply H.the_complete_direct_fixture_joins_source_labels_owner_and_returned_roots with (word := 64). lia.
  - exact the_existing_repeated_variable_has_a_complete_typed_source.
Qed.

Theorem the_adopted_reference_retains_its_original_second_slot : forall owner,
  exists output,
    @ReferenceAdoptionAt nat unit unit nat Nat.compare (fun _ class => class)
      H.direct_fixture_head H.repeated_variable_observations owner owner Q.example_context Q.example_context
      H.direct_fixture_sources fixture_codecs O.example_category_sorts O.example_sorts (O.scope_limits 8 8)
      [O.example_two_binder_frame] [] (fun _ => []) [1;3] H.direct_fixture_chunks H.direct_fixture_emitted
      (H.direct_fixture_graph 2) [0;1;0;1]
      0 fixture_source Q.example_variable_declaration Q.example_variable_projection fixture_typed output
      0 0 (C.BoundVariable 0 1) (F.binding 11 0) (fun _ => None).
Proof.
  intros owner. destruct (actual_source_loading_constructs_an_inhabited_typed_adoption owner) as [output Hadopt].
  exists output. constructor; try reflexivity; [exact Hadopt|].
  destruct O.the_two_binder_reference_body_selects_its_second_binding
    as [_ [node [category [variable [Hnode [Hfield [Hschema Hchecked]]]]]]].
  cbn in Hnode. injection Hnode as <-. cbn in Hfield. injection Hfield as <-.
  cbn in Hschema. injection Hschema as <-. exact Hchecked.
Qed.

Theorem the_inhabited_adoption_retains_distinct_source_machine_and_class_indices : forall owner output,
  FixtureAdoption owner 0 fixture_source Q.example_variable_declaration Q.example_variable_projection fixture_typed output ->
  nth_error [1;3] 0 = Some 1 /\ nth_error [0;1;0;1] 1 = Some output /\ output = 1.
Proof.
  intros owner output Hadopt.
  apply adoption_composes_source_machine_and_class_coordinates in Hadopt.
  destruct Hadopt as [machine [Hmachine Hclass]]. cbn in Hmachine. injection Hmachine as <-.
  cbn in Hclass. injection Hclass as <-. repeat split; reflexivity.
Qed.

Definition fixture_publication : K.PublicationGraph := fun class =>
  match class with
  | 0 => Some {| K.publication_label := 1; K.publication_children := [] |}
  | 1 => Some {| K.publication_label := 2; K.publication_children := [0] |}
  | _ => None
  end.
Definition fixture_remap class := match class with 0 => Some 7 | 1 => Some 9 | _ => None end.
Definition fixture_target : K.PublicationGraph := fun class =>
  if Nat.eqb class 7 then Some {| K.publication_label := 1; K.publication_children := [] |} else
  if Nat.eqb class 9 then Some {| K.publication_label := 2; K.publication_children := [7] |} else None.

Lemma the_fixture_reaches_exactly_its_two_original_classes : forall class,
  K.ReachableFrom fixture_publication [1] class <-> class = 0 \/ class = 1.
Proof.
  intros class. split.
  - intros Hreach. induction Hreach as [root Hin|parent node child Hparent IH Hnode Hchild].
    + cbn in Hin. destruct Hin as [<-|Hfalse]; [now right|contradiction].
    + destruct parent as [|[|parent]]; cbn in Hnode; try discriminate;
        injection Hnode as <-; cbn in Hchild; intuition lia.
  - intros [Hequal|Hequal]; subst class.
    + eapply K.ReachableChild with (parent := 1) (node := {| K.publication_label := 2; K.publication_children := [0] |}).
      * constructor. now left.
      * reflexivity.
      * now left.
    + constructor. now left.
Qed.

Definition fixture_projection : K.ReachabilityProjection fixture_publication [1].
Proof.
  refine {| K.projection_remap := fixture_remap; K.projection_graph := fixture_target |}.
  - intros source_id [<-|Hfalse]; [eexists; reflexivity|contradiction].
  - intros source_id. rewrite the_fixture_reaches_exactly_its_two_original_classes.
    destruct source_id as [|[|source_id]]; cbn.
    + split; intros H; [exists 7; reflexivity|now left].
    + split; intros H; [exists 9; reflexivity|now right].
    + split; [intros [H|H]; discriminate|intros [target Htarget]; discriminate].
  - intros source_id target_id node Hmap Hnode.
    destruct source_id as [|[|source_id]]; cbn in Hmap, Hnode; try discriminate;
      injection Hmap as <-; injection Hnode as <-.
    + exists []. split; [constructor|reflexivity].
    + exists [7]. split; [repeat constructor|reflexivity].
Defined.

Definition fixture_input := published_input fixture_target 9.

Theorem the_fixture_projection_uses_actual_physical_heads_and_explicit_renumbering :
  InputAdmissionAt (H.direct_fixture_graph 2) fixture_publication 1 fixture_input.
Proof.
  constructor.
  - intros [|[|class]] node Hnode; cbn in Hnode; try discriminate; injection Hnode as <-.
    + apply H.the_direct_fixture_retains_its_exact_variable_node. lia.
    + apply H.the_direct_fixture_retains_its_exact_main_node. lia.
  - intros class Hreach. apply the_fixture_reaches_exactly_its_two_original_classes in Hreach.
    destruct Hreach as [->|Hequal]; [eexists; reflexivity|subst class; eexists; reflexivity].
  - exists fixture_projection. split; [reflexivity|]. split; [reflexivity|].
    intros target node Hnode. unfold fixture_input, input_graph, fixture_target in Hnode.
    destruct (Nat.eqb target 7) eqn:Hseven.
    + apply Nat.eqb_eq in Hseven. subst target. exists 0. reflexivity.
    + destruct (Nat.eqb target 9) eqn:Hnine; [|discriminate].
      apply Nat.eqb_eq in Hnine. subst target. exists 1. reflexivity.
Qed.

Theorem the_actual_source_typed_carrier_and_publication_compose : forall owner,
  @CompleteAdoptionAt nat unit unit nat Nat.compare (fun _ class => class)
    H.direct_fixture_head H.repeated_variable_observations owner owner Q.example_context Q.example_context
    H.direct_fixture_sources fixture_codecs O.example_category_sorts O.example_sorts (O.scope_limits 8 8)
    [O.example_two_binder_frame] [] (fun _ => []) [1;3] H.direct_fixture_chunks H.direct_fixture_emitted
    (H.direct_fixture_graph 2) [0;1;0;1]
    0 fixture_source Q.example_variable_declaration Q.example_variable_projection fixture_typed 1
    fixture_publication [] [1] (Calls.Value (K.Proven fixture_input)) fixture_input.
Proof.
  intros owner.
  destruct (actual_source_loading_constructs_an_inhabited_typed_adoption owner) as [output Hadopt].
  pose proof (the_inhabited_adoption_retains_distinct_source_machine_and_class_indices owner output Hadopt) as [_ [_ ->]].
  split; [exact Hadopt|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact the_fixture_projection_uses_actual_physical_heads_and_explicit_renumbering|].
  exists 1, (U.push_observation (Q.machine_main Q.example_variable_projection) [] [0] false),
    (H.direct_fixture_graph 1), [0], [1;0;1], [0], [0],
    {| K.publication_label := 2; K.publication_children := [0] |}.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [repeat constructor|]. split; [constructor|]. repeat split; reflexivity.
Qed.

Theorem a_published_input_with_an_unmapped_root_cannot_replace_the_fixture_input :
  ~ InputAdmissionAt (H.direct_fixture_graph 2) fixture_publication 1 (published_input (fun _ => None) 9).
Proof.
  intros Hadmit. destruct (an_admitted_input_has_the_same_physical_root_head_and_ordered_children _ _ _ _ Hadmit)
    as [original [children [_ [_ [Hnode _]]]]]. discriminate.
Qed.

Definition wrong_child_publication : K.PublicationGraph := fun class =>
  if Nat.eqb class 1 then Some {| K.publication_label := 2; K.publication_children := [1] |}
  else fixture_publication class.

Theorem another_child_vector_with_the_same_head_refuses_root_publication :
  ~ @RootPublicationAt nat Nat.compare (fun _ class => class) H.direct_fixture_head
      H.repeated_variable_observations [1;3] [0;1;0;1] 0 1 wrong_child_publication.
Proof.
  intros [machine [observation [before [prior [suffix [mapped [prepared [node
    [Hmachine [Hobservation [Hlength [Hclasses [Hremap [Hprepare [Hnode [Hhead Hchildren]]]]]]]]]]]]]]]].
  cbn in Hmachine. injection Hmachine as <-.
  cbn in Hobservation. injection Hobservation as <-.
  destruct prior as [|first [|second rest]]; cbn in Hlength; try discriminate; try lia.
  cbn in Hclasses. injection Hclasses as Hfirst Hsuffix. subst first suffix.
  cbn in Hnode. injection Hnode as <-. cbn in Hchildren. subst prepared.
  inversion Hprepare; subst. inversion Hremap; subst.
  match goal with H : nth_error [0] 0 = Some 1 |- _ => discriminate H end.
Qed.

Theorem returned_input_requires_the_complete_single_root_and_proven_admission :
  forall (Input : Type) tasks values stage (input : Input),
  finish_adoption tasks values stage = Some input ->
  exists root, tasks = [] /\ values = [root] /\ stage = Calls.Value (K.Proven input).
Proof.
  intros Input tasks values stage input Hfinish. unfold finish_adoption in Hfinish.
  destruct (Traversal.completed_root tasks values) as [root|] eqn:Hroot;
    destruct stage as [decision|failure]; try discriminate;
    destruct decision; try discriminate.
  injection Hfinish as <-.
  apply Traversal.successful_root_requires_complete_unique_result in Hroot.
  exists root. tauto.
Qed.

Theorem late_accounting_failure_cannot_return_a_partial_input :
  forall (Input : Type) tasks values failure,
  @finish_adoption Input tasks values (Calls.Error failure) = None.
Proof. intros. unfold finish_adoption. destruct (Traversal.completed_root tasks values); reflexivity. Qed.

Theorem late_kernel_refusal_cannot_return_a_partial_input :
  forall (Input : Type) tasks values reason,
  @finish_adoption Input tasks values (Calls.Value (K.Refuted reason)) = None.
Proof. intros. unfold finish_adoption. destruct (Traversal.completed_root tasks values); reflexivity. Qed.

Theorem late_kernel_cut_cannot_return_a_partial_input :
  forall (Input : Type) tasks values reason,
  @finish_adoption Input tasks values (Calls.Value (K.Undetermined reason)) = None.
Proof. intros. unfold finish_adoption. destruct (Traversal.completed_root tasks values); reflexivity. Qed.

Theorem pending_work_cannot_export_a_completed_child :
  forall (Input : Type) task tasks values stage,
  @finish_adoption Input (task :: tasks) values stage = None.
Proof. intros. reflexivity. Qed.

Theorem multiple_private_results_cannot_export_one_of_them :
  forall (Input : Type) first second values stage,
  @finish_adoption Input [] (first :: second :: values) stage = None.
Proof. intros. reflexivity. Qed.

Theorem final_admission_retains_every_reachable_head_and_child_position :
  forall source root (projection : K.ReachabilityProjection source [root]),
  exists target node children,
    source root = Some node /\
    K.projection_remap _ _ projection root = Some target /\
    K.ChildrenRemapped (K.projection_remap _ _ projection) (K.publication_children node) children /\
    K.projection_graph _ _ projection target =
      Some {| K.publication_label := K.publication_label node; K.publication_children := children |}.
Proof.
  intros source root projection.
  destruct (K.projection_roots_valid _ _ projection root (or_introl eq_refl)) as [node Hnode].
  destruct (K.every_publication_root_receives_an_identifier _ _ projection root (or_introl eq_refl)) as [target Htarget].
  destruct (K.projection_nodes_exact _ _ projection root target node Htarget Hnode) as [children Hchildren].
  exists target, node, children. tauto.
Qed.

Theorem final_admission_does_not_export_unreachable_private_nodes :
  forall source root (projection : K.ReachabilityProjection source [root]) private,
  ~ K.ReachableFrom source [root] private -> K.projection_remap _ _ projection private = None.
Proof. intros. eapply K.unreachable_private_node_has_no_published_identifier; eassumption. Qed.

Theorem adoption_charge_preserves_prior_work_and_exact_payload_use :
  forall bounds cancelled before units bytes after,
  Calls.ChargeObserved bounds cancelled before (units, bytes) after None ->
  cancelled = false /\ Calls.work_used after = Calls.work_used before + units /\
  Calls.remaining_bytes before = Calls.remaining_bytes after + bytes /\
  Calls.work_used after <= Calls.work_limit bounds /\ Calls.StateFits bounds after.
Proof. exact Calls.an_accepted_charge_retains_exact_work_and_payload_cost. Qed.

Theorem a_late_failed_charge_preserves_the_consumed_prefix :
  forall bounds cancelled before event after failure,
  Calls.ChargeObserved bounds cancelled before event after (Some failure) -> after = before.
Proof. exact Calls.a_failed_charge_preserves_both_incoming_balances. Qed.

Example completed_private_child_followed_by_cancellation_returns_nothing :
  @finish_adoption nat [] [7] (Calls.Error Calls.Cancelled) = None /\
  @finish_adoption nat [] [7] (Calls.Value (K.Undetermined K.Cancelled)) = None /\
  @finish_adoption nat [] [7] (Calls.Error Calls.AllocationFailed) = None /\
  finish_adoption [] [7] (Calls.Value (K.Proven 9)) = Some 9.
Proof. repeat split; reflexivity. Qed.

Example late_payload_cut_keeps_the_already_consumed_work :
  Calls.ChargeObserved (Calls.limits 100 100 50) false (Calls.balance 17 2)
    (3, 4) (Calls.balance 17 2) (Some Calls.PayloadLimit).
Proof. split; [unfold Calls.ChargeInputsFit, Calls.StateFits; cbn; lia|constructor; cbn; lia]. Qed.

Theorem the_composed_source_returns_no_input_after_a_late_failure : forall owner,
  (exists output, FixtureAdoption owner 0 fixture_source Q.example_variable_declaration Q.example_variable_projection fixture_typed output) /\
  @finish_adoption PublishedInput [] [1] (Calls.Error Calls.Cancelled) = None /\
  @finish_adoption PublishedInput [] [1] (Calls.Error Calls.AllocationFailed) = None /\
  @finish_adoption PublishedInput [] [1] (Calls.Value (K.Undetermined K.WorkBudgetExhausted)) = None.
Proof. intros owner. split; [apply actual_source_loading_constructs_an_inhabited_typed_adoption|]. repeat split; reflexivity. Qed.

End RewriteInstalledValueAdoption.
