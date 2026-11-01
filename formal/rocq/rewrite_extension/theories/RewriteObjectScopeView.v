From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import TypedRewriteContext RewriteSourceValueView.
From RuntimeGrammar Require Import CanonicalSemanticTermImage StructuralProjectionImage.
Import ListNotations.
Module T := TypedRewriteContext.TypedRewriteContext.
Module F := TypedRewriteContext.F.
Module D := TypedRewriteContext.D.
Module C := CanonicalSemanticTermImage.CanonicalSemanticTermImage.
Module P := StructuralProjectionImage.StructuralProjectionImage.

Module RewriteObjectScopeView.

Record Frame := frame {
  frame_domain : nat;
  frame_roster : list F.Binding
}.

Definition CategorySorts := nat -> option nat.
Definition AmbientLookup := list nat -> option F.Binding.

Definition lexical_scope frames ambient :=
  ambient ++ concat (map frame_roster (rev frames)).

Inductive ReferenceView (category_sorts : CategorySorts) (sorts : D.Sorts)
    (maximum_depth : nat) (frames : list Frame) (ambient : list F.Binding)
    (ambient_lookup : AmbientLookup) : nat -> C.TermVariable -> F.Binding -> Prop :=
| reference_bound : forall category depth slot selected reference,
    depth <= maximum_depth ->
    nth_error frames depth = Some selected ->
    frame_domain selected = category ->
    nth_error (frame_roster selected) slot = Some reference ->
    category_sorts category = Some (F.binder_category reference) ->
    T.RegisteredSort sorts (F.binder_category reference) ->
    ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
      category (C.BoundVariable depth slot) reference
| reference_free : forall category identity reference,
    identity <> [] ->
    ambient_lookup identity = Some reference -> In reference ambient ->
    category_sorts category = Some (F.binder_category reference) ->
    T.RegisteredSort sorts (F.binder_category reference) ->
    ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
      category (C.FreeVariable identity) reference.

Definition EncodedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
    category bytes reference :=
  exists variable, P.decode_variable bytes = Some variable /\
    ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference.

Definition AmbientIdentityFaithful (lookup : AmbientLookup) :=
  forall left right left_reference right_reference,
    lookup left = Some left_reference -> lookup right = Some right_reference ->
    F.binder_identity left_reference = F.binder_identity right_reference -> left = right.

Definition CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
    category variable reference :=
  AmbientIdentityFaithful ambient_lookup /\
  NoDup (map F.binder_identity (lexical_scope frames ambient)) /\
  ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference.

Record ScopeSchema := scope_schema {
  scope_domain : nat;
  scope_body_category : nat;
  scope_minimum_arity : nat;
  scope_maximum_arity : option nat
}.

Record ScopeLimits := scope_limits {
  limit_scope_arity : nat;
  limit_scope_depth : nat
}.

Inductive ScopeView (category_sorts : CategorySorts) (sorts : D.Sorts) (arena : C.CoreArena)
    (schema : ScopeSchema) (limits : ScopeLimits) (frames : list Frame)
    (ambient roster : list F.Binding) : C.Field -> nat -> list Frame -> Prop :=
| scope_checked : forall domain arity body body_node domain_sort body_sort,
    domain = scope_domain schema ->
    nth_error arena body = Some body_node ->
    C.core_category (C.node_op body_node) = scope_body_category schema ->
    category_sorts domain = Some domain_sort -> T.RegisteredSort sorts domain_sort ->
    category_sorts (scope_body_category schema) = Some body_sort -> T.RegisteredSort sorts body_sort ->
    arity = length roster ->
    scope_minimum_arity schema <= arity ->
    (forall maximum, scope_maximum_arity schema = Some maximum -> arity <= maximum) ->
    arity <= limit_scope_arity limits -> S (length frames) <= limit_scope_depth limits ->
    Forall (fun binding => F.binder_category binding = domain_sort) roster ->
    NoDup (map F.binder_identity (lexical_scope frames ambient ++ roster)) ->
    ScopeView category_sorts sorts arena schema limits frames ambient roster
      (C.ScopeRef domain arity body) body (frame domain roster :: frames).

Definition ScopeSchemaLookup := C.CoreOp -> nat -> option ScopeSchema.

Definition ScopeAt category_sorts sorts arena (schemas : ScopeSchemaLookup) limits frames ambient roster
    parent field_index body extended :=
  C.well_formed_arena arena /\
  exists node schema field,
    nth_error arena parent = Some node /\
    nth_error (C.node_fields node) field_index = Some field /\
    schemas (C.node_op node) field_index = Some schema /\
    ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended.

Definition ReferenceSchemaLookup := C.CoreOp -> nat -> option nat.

Definition ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup
    (arena : C.CoreArena) (schemas : ReferenceSchemaLookup) node_index field_index reference :=
  C.well_formed_arena arena /\
  exists node category variable,
    nth_error arena node_index = Some node /\
    nth_error (C.node_fields node) field_index = Some (C.VariableField variable) /\
    schemas (C.node_op node) field_index = Some category /\
    CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference.

Theorem pushing_one_frame_extends_only_its_lexical_scope : forall frames ambient domain roster,
  lexical_scope (frame domain roster :: frames) ambient = lexical_scope frames ambient ++ roster.
Proof.
  intros. unfold lexical_scope. simpl. rewrite map_app, concat_app. simpl.
  now rewrite app_nil_r, app_assoc.
Qed.

Theorem a_selected_binding_belongs_to_its_lexical_scope : forall frames ambient depth selected slot reference,
  nth_error frames depth = Some selected ->
  nth_error (frame_roster selected) slot = Some reference ->
  In reference (lexical_scope frames ambient).
Proof.
  intros frames ambient depth selected slot reference Hframe Hslot.
  unfold lexical_scope. apply in_or_app. right. apply in_concat.
  exists (frame_roster selected). split.
  - apply in_map. rewrite <- in_rev. now apply nth_error_In in Hframe.
  - now apply nth_error_In in Hslot.
Qed.

Theorem a_checked_reference_is_determined_by_its_environment :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference other,
  ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference ->
  ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable other ->
  reference = other.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference other Hfirst Hsecond.
  inversion Hfirst; subst; inversion Hsecond; subst; congruence.
Qed.

Theorem checked_object_references_derive_registered_typing :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference contract literals,
  ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference ->
  NoDup (map F.binder_identity (lexical_scope frames ambient)) ->
  T.RegisteredTyped sorts contract literals (lexical_scope frames ambient)
    (F.Bound reference) (F.binder_category reference).
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference contract literals Hview Hunique.
  inversion Hview; subst; apply T.RegisteredBound; auto.
  - eapply a_selected_binding_belongs_to_its_lexical_scope; eauto.
  - unfold lexical_scope. apply in_or_app. now left.
Qed.

Theorem a_missing_frame_cannot_supply_an_object_reference :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference,
  nth_error frames depth = None ->
  ~ ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
      category (C.BoundVariable depth slot) reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference Hmissing Hview.
  inversion Hview; subst. congruence.
Qed.

Theorem a_missing_frame_slot_cannot_supply_an_object_reference :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot selected reference,
  nth_error frames depth = Some selected -> nth_error (frame_roster selected) slot = None ->
  ~ ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
      category (C.BoundVariable depth slot) reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot selected reference Hframe Hmissing Hview.
  inversion Hview; subst. congruence.
Qed.

Theorem a_different_frame_domain_cannot_supply_an_object_reference :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot selected reference,
  nth_error frames depth = Some selected -> frame_domain selected <> category ->
  ~ ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
      category (C.BoundVariable depth slot) reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot selected reference Hframe Hdomain Hview.
  inversion Hview; subst. congruence.
Qed.

Theorem unknown_ambient_bytes_cannot_supply_an_object_reference :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category identity reference,
  ambient_lookup identity = None ->
  ~ ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
      category (C.FreeVariable identity) reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category identity reference Hmissing Hview.
  inversion Hview; subst. congruence.
Qed.

Theorem an_empty_frame_still_increases_outer_scope_depth :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference domain,
  S depth <= maximum_depth ->
  (ReferenceView category_sorts sorts maximum_depth (frame domain [] :: frames) ambient ambient_lookup
      category (C.BoundVariable (S depth) slot) reference <->
   ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
      category (C.BoundVariable depth slot) reference).
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference domain Hdepth.
  split; intros Hview; inversion Hview; subst; eapply reference_bound; eauto; simpl in *; eauto; lia.
Qed.

Theorem an_empty_nearest_frame_has_no_slot :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category slot reference domain,
  ~ ReferenceView category_sorts sorts maximum_depth (frame domain [] :: frames) ambient ambient_lookup
      category (C.BoundVariable 0 slot) reference.
Proof.
  intros. eapply a_missing_frame_slot_cannot_supply_an_object_reference; [reflexivity|].
  destruct slot; reflexivity.
Qed.

Theorem variable_codec_retains_exact_reference_interpretation :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference,
  EncodedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
    category (P.encode_variable variable) reference <->
  ReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference.
Proof.
  intros. unfold EncodedReferenceView. rewrite P.decode_encode_variable.
  split; [intros [decoded [Hequal Hview]]; inversion Hequal; subst; assumption|intros; eauto].
Qed.

Theorem malformed_variable_bytes_have_no_reference_interpretation :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category bytes reference,
  P.decode_variable bytes = None ->
  ~ EncodedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category bytes reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category bytes reference Hmissing [variable [Hdecode Hview]].
  congruence.
Qed.

Theorem distinct_ambient_bytes_retain_distinct_lexical_identities :
  forall lookup left right left_reference right_reference,
  AmbientIdentityFaithful lookup -> left <> right ->
  lookup left = Some left_reference -> lookup right = Some right_reference ->
  F.binder_identity left_reference <> F.binder_identity right_reference.
Proof.
  intros lookup left right left_reference right_reference Hfaithful Hdifferent Hleft Hright Hequal.
  apply Hdifferent. eapply Hfaithful; eauto.
Qed.

Theorem a_checked_reference_has_its_registered_sort :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference contract literals,
  CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference ->
  T.RegisteredTyped sorts contract literals (lexical_scope frames ambient)
    (F.Bound reference) (F.binder_category reference).
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference contract literals
    [Hidentity [Hunique Hview]]. eapply checked_object_references_derive_registered_typing; eauto.
Qed.

Theorem a_scope_view_preserves_its_exact_body_and_single_frame :
  forall category_sorts sorts arena schema limits frames ambient roster domain arity body selected extended,
  ScopeView category_sorts sorts arena schema limits frames ambient roster
    (C.ScopeRef domain arity body) selected extended ->
  selected = body /\ extended = frame domain roster :: frames /\ arity = length roster.
Proof.
  intros. inversion H; subst. auto.
Qed.

Theorem a_scope_view_is_determined_by_its_field_and_allocated_roster :
  forall category_sorts sorts arena schema limits frames ambient roster field body extended other_body other_extended,
  ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended ->
  ScopeView category_sorts sorts arena schema limits frames ambient roster field other_body other_extended ->
  body = other_body /\ extended = other_extended.
Proof.
  intros. inversion H; subst. inversion H0; subst. auto.
Qed.

Theorem a_scope_body_uses_exactly_the_extended_lexical_context :
  forall category_sorts sorts arena schema limits frames ambient roster field body extended,
  ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended ->
  lexical_scope extended ambient = lexical_scope frames ambient ++ roster /\
  NoDup (map F.binder_identity (lexical_scope extended ambient)).
Proof.
  intros. inversion H; subst. rewrite pushing_one_frame_extends_only_its_lexical_scope. auto.
Qed.

Theorem scope_admission_checks_schema_and_resource_bounds :
  forall category_sorts sorts arena schema limits frames ambient roster domain arity body selected extended,
  ScopeView category_sorts sorts arena schema limits frames ambient roster
    (C.ScopeRef domain arity body) selected extended ->
  domain = scope_domain schema /\ scope_minimum_arity schema <= arity /\
  (forall maximum, scope_maximum_arity schema = Some maximum -> arity <= maximum) /\
  arity <= limit_scope_arity limits /\ S (length frames) <= limit_scope_depth limits.
Proof.
  intros. inversion H; subst. auto.
Qed.

Theorem an_empty_roster_requires_a_zero_schema_minimum :
  forall category_sorts sorts arena schema limits frames ambient domain body selected extended,
  ScopeView category_sorts sorts arena schema limits frames ambient []
    (C.ScopeRef domain 0 body) selected extended -> scope_minimum_arity schema = 0.
Proof.
  intros. inversion H; subst. lia.
Qed.

Lemma distinct_appended_identities_are_disjoint : forall (left right : list nat) identity,
  NoDup (left ++ right) -> In identity left -> ~ In identity right.
Proof.
  induction left as [|first rest IH]; intros right identity Hunique Hleft Hright; [contradiction|].
  inversion Hunique; subst. destruct Hleft as [Hequal|Hleft].
  - subst first. match goal with H : ~ In identity (rest ++ right) |- _ =>
      apply H; apply in_or_app; now right end.
  - eapply IH; eauto.
Qed.

Theorem a_scope_cannot_reuse_an_active_lexical_identity :
  forall category_sorts sorts arena schema limits frames ambient roster field body extended reference,
  ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended ->
  In reference roster ->
  ~ In (F.binder_identity reference) (map F.binder_identity (lexical_scope frames ambient)).
Proof.
  intros category_sorts sorts arena schema limits frames ambient roster field body extended reference Hview Hmember.
  inversion Hview; subst.
  match goal with H : NoDup (map F.binder_identity (_ ++ _)) |- _ => rewrite map_app in H end.
  intros Hactive. eapply distinct_appended_identities_are_disjoint; [eassumption|exact Hactive|].
  now apply in_map.
Qed.

Lemma a_field_reference_in_a_checked_arena_precedes_its_owner :
  forall (arena : C.CoreArena) parent node field_index field reference,
  C.well_formed_arena arena -> nth_error arena parent = Some node ->
  nth_error (C.node_fields node) field_index = Some field ->
  In reference (C.field_refs field) -> reference < parent.
Proof.
  intros arena parent node field_index field reference Hshape Hnode Hfield Hreference.
  unfold C.well_formed_arena, C.well_formed_shape in Hshape.
  assert (Hfields : nth_error (C.arena_shape arena) parent = Some (C.node_fields node)).
  { unfold C.arena_shape. rewrite nth_error_map, Hnode. reflexivity. }
  specialize (Hshape parent (C.node_fields node) Hfields).
  apply (proj1 (Forall_forall _ _) Hshape reference). unfold C.fields_refs.
  apply in_concat. exists (C.field_refs field). split; [apply in_map; now apply nth_error_In in Hfield|exact Hreference].
Qed.

Theorem a_scope_at_an_admitted_field_uses_a_backward_body_reference :
  forall category_sorts sorts arena schemas limits frames ambient roster parent field_index body extended,
  ScopeAt category_sorts sorts arena schemas limits frames ambient roster parent field_index body extended ->
  body < parent.
Proof.
  intros category_sorts sorts arena schemas limits frames ambient roster parent field_index body extended
    [Hshape [node [schema [field [Hnode [Hfield [Hschema Hview]]]]]]].
  inversion Hview; subst. eapply a_field_reference_in_a_checked_arena_precedes_its_owner; eauto.
  simpl. now left.
Qed.

Theorem scope_at_preserves_the_exact_declared_schema_association :
  forall category_sorts sorts arena schemas limits frames ambient roster parent field_index body extended,
  ScopeAt category_sorts sorts arena schemas limits frames ambient roster parent field_index body extended ->
  exists node schema field,
    nth_error arena parent = Some node /\
    nth_error (C.node_fields node) field_index = Some field /\
    schemas (C.node_op node) field_index = Some schema /\
    ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended.
Proof. intros. exact (proj2 H). Qed.

Theorem distinct_active_identities_give_distinct_frame_rosters : forall frames ambient,
  NoDup (map F.binder_identity (lexical_scope frames ambient)) ->
  Forall (fun roster => NoDup (map F.binder_identity roster)) (map frame_roster frames).
Proof.
  induction frames as [|[domain roster] rest IH]; intros ambient Hunique; [constructor|].
  rewrite pushing_one_frame_extends_only_its_lexical_scope, map_app in Hunique.
  constructor.
  - now apply NoDup_app_remove_l in Hunique.
  - apply (IH ambient). now apply NoDup_app_remove_r in Hunique.
Qed.

Theorem selected_frame_positions_match_existing_frame_occurrences :
  forall frames ambient depth selected slot reference,
  NoDup (map F.binder_identity (lexical_scope frames ambient)) ->
  nth_error frames depth = Some selected ->
  nth_error (frame_roster selected) slot = Some reference ->
  T.FrameOccurrence (F.binder_identity reference) (map frame_roster frames) depth slot.
Proof.
  induction frames as [|[domain roster] rest IH]; intros ambient depth selected slot reference Hunique Hframe Hslot;
    destruct depth; simpl in Hframe; try discriminate.
  - inversion Hframe; subst selected. constructor. simpl in Hslot. simpl.
    rewrite nth_error_map, Hslot. reflexivity.
  - rewrite pushing_one_frame_extends_only_its_lexical_scope, map_app in Hunique.
    constructor.
    + eapply distinct_appended_identities_are_disjoint; [exact Hunique|].
      apply in_map. eapply a_selected_binding_belongs_to_its_lexical_scope; eauto.
    + eapply (IH ambient); [now apply NoDup_app_remove_r in Hunique|exact Hframe|exact Hslot].
Qed.

Theorem canonical_bound_references_match_existing_nearest_frame_lookup :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference,
  CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
    category (C.BoundVariable depth slot) reference ->
  T.locate_reference (F.binder_identity reference) (map frame_roster frames) = Some (depth, slot).
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference
    [Hidentity [Hunique Hview]].
  apply T.frame_lookup_has_exact_scope_and_index.
  - now apply distinct_active_identities_give_distinct_frame_rosters with (ambient := ambient).
  - inversion Hview; subst. eapply selected_frame_positions_match_existing_frame_occurrences; eauto.
Qed.

Theorem canonical_bound_references_reuse_existing_close_and_open :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference maximum_index,
  CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup
    category (C.BoundVariable depth slot) reference ->
  slot <= maximum_index ->
  exists selected, nth_error frames depth = Some selected /\
    TypedRewriteContext.K.checked_close maximum_index depth (T.moniker_roster (frame_roster selected))
      (TypedRewriteContext.K.Free (T.moniker_name reference)) =
      Some (TypedRewriteContext.K.Bound depth slot None) /\
    TypedRewriteContext.K.reference_open depth (T.moniker_roster (frame_roster selected))
      (TypedRewriteContext.K.Bound depth slot None) =
      Some (TypedRewriteContext.K.Free (T.moniker_name reference)).
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup category depth slot reference maximum_index
    [Hidentity [Hunique Hview]] Hmaximum.
  inversion Hview; subst. exists selected. split; [assumption|].
  assert (Hroster : NoDup (map F.binder_identity (frame_roster selected))).
  { pose proof (distinct_active_identities_give_distinct_frame_rosters frames ambient Hunique) as Hall.
    apply (proj1 (Forall_forall _ _) Hall). apply in_map.
    match goal with H : nth_error frames depth = Some selected |- _ => now apply nth_error_In in H end. }
  split.
  - eapply T.closing_a_declared_binder_uses_its_checked_position; eauto.
  - eapply T.opening_a_declared_binder_returns_its_selected_identity; eauto.
Qed.

Definition example_sorts : D.Sorts := [(0, D.Syntax); (1, D.Syntax)].
Definition example_category_sorts : CategorySorts := fun category => Some category.
Definition example_scope_arena arity : C.CoreArena :=
  [C.node (C.core_op 1 0 0 None) [];
   C.node (C.core_op 1 1 1 None) [C.ScopeRef 0 arity 0]].
Definition example_scope_schemas schema : ScopeSchemaLookup := fun operator position =>
  if Nat.eqb (C.core_constructor operator) 1 && Nat.eqb position 0 then Some schema else None.

Lemma example_scope_arena_has_backward_references : forall arity,
  C.well_formed_arena (example_scope_arena arity).
Proof.
  intros arity index fields Hfields.
  destruct index as [|[|index]]; simpl in Hfields.
  - inversion Hfields; subst. constructor.
  - inversion Hfields; subst. simpl. constructor; [lia|constructor].
  - destruct index; discriminate.
Qed.

Lemma example_domain_and_body_sorts_are_registered :
  T.RegisteredSort example_sorts 0 /\ T.RegisteredSort example_sorts 1.
Proof. split; exists D.Syntax; reflexivity. Qed.

Theorem an_empty_multibinder_scope_is_constructively_admitted :
  ScopeAt example_category_sorts example_sorts (example_scope_arena 0)
    (example_scope_schemas (scope_schema 0 1 0 None)) (scope_limits 8 8)
    [] [] [] 1 0 0 [frame 0 []].
Proof.
  split; [apply example_scope_arena_has_backward_references|].
  eexists _, _, _. repeat split; try reflexivity.
  eapply scope_checked with (domain_sort := 0) (body_sort := 1);
    simpl; try reflexivity; try lia; try discriminate; try constructor.
  - exact (proj1 example_domain_and_body_sorts_are_registered).
  - exact (proj2 example_domain_and_body_sorts_are_registered).
Qed.

Theorem a_unary_scope_is_constructively_admitted :
  ScopeAt example_category_sorts example_sorts (example_scope_arena 1)
    (example_scope_schemas (scope_schema 0 1 1 (Some 1))) (scope_limits 8 8)
    [] [] [F.binding 10 0] 1 0 0 [frame 0 [F.binding 10 0]].
Proof.
  split; [apply example_scope_arena_has_backward_references|].
  eexists _, _, _. repeat split; try reflexivity.
  eapply scope_checked with (domain_sort := 0) (body_sort := 1);
    simpl; try reflexivity; try lia; try discriminate; try constructor; simpl; auto.
  - exact (proj1 example_domain_and_body_sorts_are_registered).
  - exact (proj2 example_domain_and_body_sorts_are_registered).
  - intros maximum Hequal. inversion Hequal; subst. lia.
  - constructor.
Qed.

Theorem a_multiple_binder_scope_is_constructively_admitted :
  ScopeAt example_category_sorts example_sorts (example_scope_arena 2)
    (example_scope_schemas (scope_schema 0 1 0 None)) (scope_limits 8 8)
    [] [] [F.binding 10 0; F.binding 11 0] 1 0 0 [frame 0 [F.binding 10 0; F.binding 11 0]].
Proof.
  split; [apply example_scope_arena_has_backward_references|].
  eexists _, _, _. repeat split; try reflexivity.
  eapply scope_checked with (domain_sort := 0) (body_sort := 1).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (proj1 example_domain_and_body_sorts_are_registered).
  - reflexivity.
  - exact (proj2 example_domain_and_body_sorts_are_registered).
  - reflexivity.
  - simpl. lia.
  - intros maximum Hequal. discriminate.
  - simpl. lia.
  - simpl. lia.
  - constructor; [reflexivity|constructor; [reflexivity|constructor]].
  - constructor; [simpl; intuition congruence|constructor; [simpl; tauto|constructor]].
Qed.

Theorem an_object_reference_at_its_declared_field_has_registered_typing :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas node_index field_index reference contract literals,
  ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas node_index field_index reference ->
  T.RegisteredTyped sorts contract literals (lexical_scope frames ambient)
    (F.Bound reference) (F.binder_category reference).
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas node_index field_index reference contract literals
    [Hshape [node [category [variable [Hnode [Hfield [Hschema Hview]]]]]]].
  eapply a_checked_reference_has_its_registered_sort; eauto.
Qed.

Definition example_reference_arena : C.CoreArena :=
  [C.node (C.core_op 0 0 0 None) [C.VariableField (C.BoundVariable 0 1)];
   C.node (C.core_op 1 1 1 None) [C.ScopeRef 0 2 0]].

Definition example_reference_schemas : ReferenceSchemaLookup := fun operator position =>
  if Nat.eqb (C.core_constructor operator) 0 && Nat.eqb position 0 then Some 0 else None.

Definition example_two_binder_frame := frame 0 [F.binding 10 0; F.binding 11 0].

Lemma example_reference_arena_has_backward_references : C.well_formed_arena example_reference_arena.
Proof.
  intros index fields Hfields. destruct index as [|[|index]]; simpl in Hfields.
  - inversion Hfields; subst. constructor.
  - inversion Hfields; subst. simpl. constructor; [lia|constructor].
  - destruct index; discriminate.
Qed.

Lemma the_two_binder_scope_preserves_its_reference_body :
  ScopeAt example_category_sorts example_sorts example_reference_arena
    (example_scope_schemas (scope_schema 0 0 0 None)) (scope_limits 8 8)
    [] [] [F.binding 10 0; F.binding 11 0] 1 0 0 [example_two_binder_frame].
Proof.
  split; [apply example_reference_arena_has_backward_references|].
  eexists _, _, _. repeat split; try reflexivity.
  eapply scope_checked with (domain_sort := 0) (body_sort := 0).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (proj1 example_domain_and_body_sorts_are_registered).
  - reflexivity.
  - exact (proj1 example_domain_and_body_sorts_are_registered).
  - reflexivity.
  - simpl. lia.
  - intros maximum Hequal. discriminate.
  - simpl. lia.
  - simpl. lia.
  - constructor; [reflexivity|constructor; [reflexivity|constructor]].
  - constructor; [simpl; intuition congruence|constructor; [simpl; tauto|constructor]].
Qed.

Lemma the_two_binder_reference_body_selects_its_second_binding :
  ReferenceAt example_category_sorts example_sorts 8 [example_two_binder_frame] [] (fun _ => None)
    example_reference_arena example_reference_schemas 0 0 (F.binding 11 0).
Proof.
  split; [apply example_reference_arena_has_backward_references|].
  eexists _, _, _. repeat split; try reflexivity.
  - unfold AmbientIdentityFaithful. intros. discriminate.
  - constructor; [simpl; intuition congruence|constructor; [simpl; tauto|constructor]].
  - eapply reference_bound with (selected := example_two_binder_frame).
    + lia.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact (proj1 example_domain_and_body_sorts_are_registered).
Qed.

Theorem a_two_binder_scope_and_its_reference_body_compose :
  ScopeAt example_category_sorts example_sorts example_reference_arena
    (example_scope_schemas (scope_schema 0 0 0 None)) (scope_limits 8 8)
    [] [] [F.binding 10 0; F.binding 11 0] 1 0 0 [example_two_binder_frame] /\
  ReferenceAt example_category_sorts example_sorts 8 [example_two_binder_frame] [] (fun _ => None)
    example_reference_arena example_reference_schemas 0 0 (F.binding 11 0) /\
  T.RegisteredTyped example_sorts (fun _ _ _ => False) (fun _ => None)
    (lexical_scope [example_two_binder_frame] []) (F.Bound (F.binding 11 0)) 0.
Proof.
  split; [exact the_two_binder_scope_preserves_its_reference_body|].
  split; [exact the_two_binder_reference_body_selects_its_second_binding|].
  eapply an_object_reference_at_its_declared_field_has_registered_typing.
  exact the_two_binder_reference_body_selects_its_second_binding.
Qed.

Theorem the_same_body_node_is_refused_under_a_frame_without_its_second_slot : forall reference,
  ~ ReferenceAt example_category_sorts example_sorts 8 [frame 0 [F.binding 10 0]] [] (fun _ => None)
    example_reference_arena example_reference_schemas 0 0 reference.
Proof.
  intros reference [Hshape [node [category [variable [Hnode [Hfield [Hschema Hchecked]]]]]]].
  cbn [example_reference_arena] in Hnode. inversion Hnode; subst node.
  cbn in Hfield. inversion Hfield; subst variable.
  destruct Hchecked as [Hidentity [Hunique Hview]].
  eapply a_missing_frame_slot_cannot_supply_an_object_reference; [| |exact Hview]; reflexivity.
Qed.

End RewriteObjectScopeView.
