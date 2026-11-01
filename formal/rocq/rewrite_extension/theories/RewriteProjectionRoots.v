From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteStructuralScopeReadback.
From RuntimeGrammar Require Import SemanticTransitionKernel.
Import ListNotations.
Module R := RewriteStructuralScopeReadback.RewriteStructuralScopeReadback.
Module O := RewriteStructuralScopeReadback.O.
Module T := RewriteStructuralScopeReadback.T.
Module F := RewriteStructuralScopeReadback.F.
Module C := RewriteStructuralScopeReadback.C.
Module P := RewriteStructuralScopeReadback.P.
Module K := SemanticTransitionKernel.SemanticTransitionKernel.

Module RewriteProjectionRoots.

Definition ReferenceMap := nat -> option nat.
Definition SourceRoots (roots : list nat) : ReferenceMap := nth_error roots.
Definition ReferenceMapInjective (resolve : ReferenceMap) :=
  forall left right target, resolve left = Some target -> resolve right = Some target -> left = right.

Inductive CollectionEntryMapped (resolve : ReferenceMap) : C.CollectionEntry -> C.CollectionEntry -> Prop :=
| mapped_collection_value : forall source target,
    resolve source = Some target -> CollectionEntryMapped resolve (C.CollectionValue source) (C.CollectionValue target)
| mapped_collection_pair : forall source_key source_value target_key target_value,
    resolve source_key = Some target_key -> resolve source_value = Some target_value ->
    CollectionEntryMapped resolve (C.CollectionKeyValue source_key source_value) (C.CollectionKeyValue target_key target_value).

Inductive PathMapEntryMapped (resolve : ReferenceMap) : C.PathMapEntry -> C.PathMapEntry -> Prop :=
| mapped_pathmap_key : forall source target,
    resolve source = Some target -> PathMapEntryMapped resolve (C.PathMapKey source) (C.PathMapKey target)
| mapped_pathmap_pair : forall source_key source_value target_key target_value,
    resolve source_key = Some target_key -> resolve source_value = Some target_value ->
    PathMapEntryMapped resolve (C.PathMapKeyValue source_key source_value) (C.PathMapKeyValue target_key target_value).

Inductive FieldReferencesMapped (resolve : ReferenceMap) : C.Field -> C.Field -> Prop :=
| mapped_child : forall source target,
    resolve source = Some target -> FieldReferencesMapped resolve (C.ChildRef source) (C.ChildRef target)
| mapped_sequence : forall sources targets,
    K.ChildrenRemapped resolve sources targets -> FieldReferencesMapped resolve (C.SequenceRefs sources) (C.SequenceRefs targets)
| mapped_collection : forall kind sources targets,
    Forall2 (CollectionEntryMapped resolve) sources targets ->
    FieldReferencesMapped resolve (C.CollectionRefs kind sources) (C.CollectionRefs kind targets)
| mapped_pathmap : forall mode sources targets,
    Forall2 (PathMapEntryMapped resolve) sources targets ->
    FieldReferencesMapped resolve (C.PathMapRefs mode sources) (C.PathMapRefs mode targets)
| mapped_optional_none : FieldReferencesMapped resolve (C.OptionalRef None) (C.OptionalRef None)
| mapped_optional_some : forall source target,
    resolve source = Some target -> FieldReferencesMapped resolve (C.OptionalRef (Some source)) (C.OptionalRef (Some target))
| mapped_optional_sequence_none : FieldReferencesMapped resolve (C.OptionalSequenceRefs None) (C.OptionalSequenceRefs None)
| mapped_optional_sequence_some : forall sources targets,
    K.ChildrenRemapped resolve sources targets ->
    FieldReferencesMapped resolve (C.OptionalSequenceRefs (Some sources)) (C.OptionalSequenceRefs (Some targets))
| mapped_optional_token : forall value, FieldReferencesMapped resolve (C.OptionalTokenText value) (C.OptionalTokenText value)
| mapped_scope : forall domain arity source target,
    resolve source = Some target -> FieldReferencesMapped resolve (C.ScopeRef domain arity source) (C.ScopeRef domain arity target)
| mapped_variable : forall variable, FieldReferencesMapped resolve (C.VariableField variable) (C.VariableField variable)
| mapped_scalar : forall scalar, FieldReferencesMapped resolve (C.ScalarField scalar) (C.ScalarField scalar)
| mapped_token : forall bytes, FieldReferencesMapped resolve (C.TokenText bytes) (C.TokenText bytes)
| mapped_bytes : forall bytes, FieldReferencesMapped resolve (C.ByteString bytes) (C.ByteString bytes)
| mapped_opaque : forall schema bytes, FieldReferencesMapped resolve (C.OpaqueField schema bytes) (C.OpaqueField schema bytes)
| mapped_unit : FieldReferencesMapped resolve C.UnitField C.UnitField.

Lemma remapped_children_are_exact_ordered_pairs : forall resolve sources targets,
  K.ChildrenRemapped resolve sources targets <-> Forall2 (fun source target => resolve source = Some target) sources targets.
Proof.
  split; intros H; induction H; constructor; assumption.
Qed.

Lemma ordered_relation_is_functional : forall (A B : Type) (relation : A -> B -> Prop),
  (forall source left right, relation source left -> relation source right -> left = right) ->
  forall sources left right, Forall2 relation sources left -> Forall2 relation sources right -> left = right.
Proof.
  intros A B relation Hfunctional sources left right Hleft. revert right.
  induction Hleft; intros right Hright; inversion Hright; subst; [reflexivity|].
  f_equal; eauto.
Qed.

Lemma ordered_relation_is_injective : forall (A B : Type) (relation : A -> B -> Prop),
  (forall left right target, relation left target -> relation right target -> left = right) ->
  forall left right targets, Forall2 relation left targets -> Forall2 relation right targets -> left = right.
Proof.
  intros A B relation Hinjective left right targets Hleft. revert right.
  induction Hleft; intros right Hright; inversion Hright; subst; [reflexivity|].
  f_equal; eauto.
Qed.

Lemma remapped_children_are_determined : forall resolve sources left right,
  K.ChildrenRemapped resolve sources left -> K.ChildrenRemapped resolve sources right -> left = right.
Proof.
  intros resolve sources left right Hleft Hright.
  apply remapped_children_are_exact_ordered_pairs in Hleft, Hright.
  eapply ordered_relation_is_functional; [|exact Hleft|exact Hright]. intros; congruence.
Qed.

Lemma remapped_children_retain_source_identity : forall resolve,
  ReferenceMapInjective resolve -> forall left right targets,
  K.ChildrenRemapped resolve left targets -> K.ChildrenRemapped resolve right targets -> left = right.
Proof.
  intros resolve Hinjective left right targets Hleft Hright.
  apply remapped_children_are_exact_ordered_pairs in Hleft, Hright.
  eapply ordered_relation_is_injective; [exact Hinjective|exact Hleft|exact Hright].
Qed.

Lemma collection_mapping_is_functional : forall resolve source left right,
  CollectionEntryMapped resolve source left -> CollectionEntryMapped resolve source right -> left = right.
Proof. intros resolve source left right Hleft Hright. inversion Hleft; subst; inversion Hright; subst; congruence. Qed.

Lemma pathmap_mapping_is_functional : forall resolve source left right,
  PathMapEntryMapped resolve source left -> PathMapEntryMapped resolve source right -> left = right.
Proof. intros resolve source left right Hleft Hright. inversion Hleft; subst; inversion Hright; subst; congruence. Qed.

Lemma collection_mapping_is_injective : forall resolve,
  ReferenceMapInjective resolve -> forall left right target,
  CollectionEntryMapped resolve left target -> CollectionEntryMapped resolve right target -> left = right.
Proof.
  intros resolve Hinjective left right target Hleft Hright. unfold ReferenceMapInjective in Hinjective. inversion Hleft; subst; inversion Hright; subst; f_equal; eauto.
Qed.

Lemma pathmap_mapping_is_injective : forall resolve,
  ReferenceMapInjective resolve -> forall left right target,
  PathMapEntryMapped resolve left target -> PathMapEntryMapped resolve right target -> left = right.
Proof.
  intros resolve Hinjective left right target Hleft Hright. unfold ReferenceMapInjective in Hinjective. inversion Hleft; subst; inversion Hright; subst; f_equal; eauto.
Qed.

Theorem field_reference_transport_is_determined : forall resolve source left right,
  FieldReferencesMapped resolve source left -> FieldReferencesMapped resolve source right -> left = right.
Proof.
  intros resolve source left right Hleft Hright. inversion Hleft; subst; inversion Hright; subst; try congruence;
    f_equal; eauto using remapped_children_are_determined.
  - eapply ordered_relation_is_functional; eauto using collection_mapping_is_functional.
  - eapply ordered_relation_is_functional; eauto using pathmap_mapping_is_functional.
  - f_equal. eauto using remapped_children_are_determined.
Qed.

Theorem injective_reference_transport_retains_the_entire_source_field : forall resolve,
  ReferenceMapInjective resolve -> forall left right target,
  FieldReferencesMapped resolve left target -> FieldReferencesMapped resolve right target -> left = right.
Proof.
  intros resolve Hinjective left right target Hleft Hright. unfold ReferenceMapInjective in Hinjective. inversion Hleft; subst; inversion Hright; subst; try reflexivity;
    f_equal; eauto using remapped_children_retain_source_identity.
  - eapply ordered_relation_is_injective; eauto using collection_mapping_is_injective.
  - eapply ordered_relation_is_injective; eauto using pathmap_mapping_is_injective.
  - f_equal. eauto using remapped_children_retain_source_identity.
Qed.

Lemma remapped_children_append : forall resolve sources targets later_sources later_targets,
  K.ChildrenRemapped resolve sources targets -> K.ChildrenRemapped resolve later_sources later_targets ->
  K.ChildrenRemapped resolve (sources ++ later_sources) (targets ++ later_targets).
Proof. intros resolve sources targets later_sources later_targets H. induction H; simpl; intros; [assumption|constructor; auto]. Qed.

Lemma collection_entry_mapping_retains_references : forall resolve source target,
  CollectionEntryMapped resolve source target ->
  K.ChildrenRemapped resolve (C.collection_entry_refs source) (C.collection_entry_refs target).
Proof. intros resolve source target H. destruct H; simpl; repeat constructor; assumption. Qed.

Lemma pathmap_entry_mapping_retains_references : forall resolve source target,
  PathMapEntryMapped resolve source target ->
  K.ChildrenRemapped resolve (C.pathmap_entry_refs source) (C.pathmap_entry_refs target).
Proof. intros resolve source target H. destruct H; simpl; repeat constructor; assumption. Qed.

Lemma mapped_entry_lists_retain_references : forall (A : Type) (relation : A -> A -> Prop) refs resolve,
  (forall source target, relation source target -> K.ChildrenRemapped resolve (refs source) (refs target)) ->
  forall sources targets, Forall2 relation sources targets ->
  K.ChildrenRemapped resolve (concat (map refs sources)) (concat (map refs targets)).
Proof.
  intros A relation refs resolve Hrefs sources targets H. induction H; simpl; [constructor|].
  apply remapped_children_append; auto.
Qed.

Theorem field_reference_transport_retains_every_ordered_reference : forall resolve source target,
  FieldReferencesMapped resolve source target ->
  K.ChildrenRemapped resolve (C.field_refs source) (C.field_refs target).
Proof.
  intros resolve source target H. destruct H; simpl; try assumption; try (repeat constructor; assumption).
  - eapply mapped_entry_lists_retain_references; eauto using collection_entry_mapping_retains_references.
  - eapply mapped_entry_lists_retain_references; eauto using pathmap_entry_mapping_retains_references.
Qed.

Theorem field_reference_transport_retains_reference_count : forall resolve source target,
  FieldReferencesMapped resolve source target -> length (C.field_refs source) = length (C.field_refs target).
Proof.
  intros. eapply K.projected_children_preserve_order_and_arity.
  eapply field_reference_transport_retains_every_ordered_reference; eauto.
Qed.

Theorem variable_coordinates_are_never_arena_references : forall resolve variable target,
  FieldReferencesMapped resolve (C.VariableField variable) target -> target = C.VariableField variable.
Proof. intros resolve variable target H. inversion H; reflexivity. Qed.

Theorem scope_transport_changes_only_the_body_reference : forall resolve domain arity source target,
  FieldReferencesMapped resolve (C.ScopeRef domain arity source) target ->
  exists mapped, resolve source = Some mapped /\ target = C.ScopeRef domain arity mapped.
Proof. intros resolve domain arity source target H. inversion H; subst. eauto. Qed.

Definition ReferencesAvailable (resolve : ReferenceMap) references :=
  Forall (fun source => exists target, resolve source = Some target) references.

Lemma available_children_have_a_mapping : forall resolve sources,
  ReferencesAvailable resolve sources -> exists targets, K.ChildrenRemapped resolve sources targets.
Proof.
  intros resolve sources H. induction H.
  - exists []. constructor.
  - destruct H as [target Htarget]. destruct IHForall as [targets Htargets].
    exists (target :: targets). constructor; assumption.
Qed.

Lemma available_collection_entry_has_a_mapping : forall resolve source,
  ReferencesAvailable resolve (C.collection_entry_refs source) ->
  exists target, CollectionEntryMapped resolve source target.
Proof.
  intros resolve [source|key value] H; inversion H as [|first rest Hfirst Hrest]; subst.
  - destruct Hfirst as [target Htarget]. eexists. constructor. exact Htarget.
  - destruct Hfirst as [target_key Hkey]. inversion Hrest as [|second tail Hsecond Htail]; subst.
    destruct Hsecond as [target_value Hvalue]. eexists. constructor; eassumption.
Qed.

Lemma available_pathmap_entry_has_a_mapping : forall resolve source,
  ReferencesAvailable resolve (C.pathmap_entry_refs source) ->
  exists target, PathMapEntryMapped resolve source target.
Proof.
  intros resolve [source|key value] H; inversion H as [|first rest Hfirst Hrest]; subst.
  - destruct Hfirst as [target Htarget]. eexists. constructor. exact Htarget.
  - destruct Hfirst as [target_key Hkey]. inversion Hrest as [|second tail Hsecond Htail]; subst.
    destruct Hsecond as [target_value Hvalue]. eexists. constructor; eassumption.
Qed.

Lemma available_entry_lists_have_a_mapping : forall (A : Type) (relation : A -> A -> Prop) refs resolve,
  (forall source, ReferencesAvailable resolve (refs source) -> exists target, relation source target) ->
  forall sources, ReferencesAvailable resolve (concat (map refs sources)) ->
  exists targets, Forall2 relation sources targets.
Proof.
  intros A relation refs resolve Hentry sources. induction sources as [|source sources IH]; intros Havail.
  - exists []. constructor.
  - unfold ReferencesAvailable in Havail. simpl in Havail. apply Forall_app in Havail as [Hfirst Hlater].
    destruct (Hentry source Hfirst) as [target Htarget]. destruct (IH Hlater) as [targets Htargets].
    exists (target :: targets). constructor; assumption.
Qed.

Theorem every_field_with_available_references_has_a_transport : forall resolve source,
  ReferencesAvailable resolve (C.field_refs source) -> exists target, FieldReferencesMapped resolve source target.
Proof.
  intros resolve source Havail. destruct source; simpl in Havail.
  - inversion Havail as [|first rest Hfirst Hrest]; subst. destruct Hfirst as [target Htarget]. eexists. constructor. exact Htarget.
  - destruct (available_children_have_a_mapping _ _ Havail) as [targets Htargets]. eexists. constructor. exact Htargets.
  - destruct (available_entry_lists_have_a_mapping _ (CollectionEntryMapped resolve) C.collection_entry_refs resolve
      (available_collection_entry_has_a_mapping resolve) _ Havail) as [targets Htargets].
    eexists. constructor. exact Htargets.
  - destruct (available_entry_lists_have_a_mapping _ (PathMapEntryMapped resolve) C.pathmap_entry_refs resolve
      (available_pathmap_entry_has_a_mapping resolve) _ Havail) as [targets Htargets].
    eexists. constructor. exact Htargets.
  - destruct o as [source|]; [|eexists; constructor].
    inversion Havail as [|first rest Hfirst Hrest]; subst. destruct Hfirst as [target Htarget]. eexists. constructor. exact Htarget.
  - destruct o as [sources|]; [|eexists; constructor].
    destruct (available_children_have_a_mapping _ _ Havail) as [targets Htargets]. eexists. constructor. exact Htargets.
  - eexists. constructor.
  - inversion Havail as [|first rest Hfirst Hrest]; subst. destruct Hfirst as [target Htarget]. eexists. constructor. exact Htarget.
  - eexists. constructor.
  - eexists. constructor.
  - eexists. constructor.
  - eexists. constructor.
  - eexists. constructor.
  - eexists. constructor.
Qed.

Lemma remapped_children_have_available_references : forall resolve sources targets,
  K.ChildrenRemapped resolve sources targets -> ReferencesAvailable resolve sources.
Proof. intros resolve sources targets H. induction H; constructor; eauto. Qed.

Theorem field_transport_cannot_hide_an_unresolved_reference : forall resolve source target reference,
  In reference (C.field_refs source) -> resolve reference = None -> ~ FieldReferencesMapped resolve source target.
Proof.
  intros resolve source target reference Hin Hmissing Hmapped.
  apply field_reference_transport_retains_every_ordered_reference in Hmapped.
  apply remapped_children_have_available_references in Hmapped.
  apply Forall_forall with (x := reference) in Hmapped; [|exact Hin]. destruct Hmapped. congruence.
Qed.

Theorem distinct_source_roots_give_injective_reference_transport : forall roots,
  NoDup roots -> ReferenceMapInjective (SourceRoots roots).
Proof.
  intros roots Hunique left right target Hleft Hright.
  apply (proj1 (@NoDup_nth_error nat roots) Hunique left right).
  - apply nth_error_Some. unfold SourceRoots in Hleft. congruence.
  - unfold SourceRoots in *. congruence.
Qed.

Theorem backward_references_have_a_transport_at_the_matching_prefix : forall roots source,
  Forall (fun reference => reference < length roots) (C.field_refs source) ->
  exists target, FieldReferencesMapped (SourceRoots roots) source target.
Proof.
  intros roots source Hbounds. apply every_field_with_available_references_has_a_transport.
  apply Forall_forall. intros reference Hin. apply Forall_forall with (x := reference) in Hbounds; [|exact Hin].
  unfold SourceRoots. destruct (nth_error roots reference) eqn:Hlookup; [eauto|].
  apply nth_error_None in Hlookup. lia.
Qed.

Theorem successful_projection_recovers_the_transported_field : forall resolve source target base projection compiled,
  FieldReferencesMapped resolve source target -> P.projection_valid projection ->
  P.compile_field base projection target = Some compiled ->
  P.decode_field base projection compiled = Some target.
Proof. intros. eapply P.field_projection_is_lossless; eauto. Qed.

Theorem projection_readback_has_one_source_field_under_distinct_roots :
  forall roots left right mapped_left mapped_right base projection compiled,
  NoDup roots ->
  FieldReferencesMapped (SourceRoots roots) left mapped_left ->
  FieldReferencesMapped (SourceRoots roots) right mapped_right ->
  P.decode_field base projection compiled = Some mapped_left ->
  P.decode_field base projection compiled = Some mapped_right -> left = right.
Proof.
  intros roots left right mapped_left mapped_right base projection compiled Hunique Hleft Hright Hdecode_left Hdecode_right.
  assert (mapped_left = mapped_right) by congruence. subst mapped_right.
  eapply injective_reference_transport_retains_the_entire_source_field; eauto using distinct_source_roots_give_injective_reference_transport.
Qed.

Theorem compiled_node_appends_its_main_root_after_every_auxiliary :
  forall base table source suffix root,
  P.compile_node base table source = Some (suffix, root) ->
  exists auxiliaries children,
    P.compile_fields base (P.projection_fields table) (C.node_fields source) = Some (auxiliaries, children) /\
    suffix = auxiliaries ++ [P.machine_node (P.project_main_operator (P.projection_main_template table) (C.node_op source))
      children (P.projection_canonicalize table)] /\
    root = base + length auxiliaries.
Proof.
  intros base table source suffix root H. unfold P.compile_node in H.
  destruct (Nat.eqb (P.machine_discriminant (P.projection_main_template table)) (C.core_discriminant (C.node_op source)));
    [|discriminate].
  destruct (P.compile_fields base (P.projection_fields table) (C.node_fields source)) as [[auxiliaries children]|] eqn:Hfields;
    [|discriminate].
  inversion H; subst. exists auxiliaries, children. auto.
Qed.

Theorem compiled_main_root_is_new_and_in_range : forall base table source suffix root,
  P.compile_node base table source = Some (suffix, root) ->
  base <= root /\ root + 1 = base + length suffix.
Proof.
  intros base table source suffix root H.
  apply compiled_node_appends_its_main_root_after_every_auxiliary in H.
  destruct H as [auxiliaries [children [_ [Hsuffix Hroot]]]]. subst. rewrite length_app. simpl. lia.
Qed.

Inductive ProjectionPrefix : list (P.ProjectionTable * C.Node C.CoreOp) -> list P.MachineNode -> list nat -> Prop :=
| projection_prefix_empty : ProjectionPrefix [] [] []
| projection_prefix_next : forall sources emitted roots table source mapped_fields suffix root,
    ProjectionPrefix sources emitted roots ->
    Forall2 (FieldReferencesMapped (SourceRoots roots)) (C.node_fields source) mapped_fields ->
    P.compile_node (length emitted) table (C.node (C.node_op source) mapped_fields) = Some (suffix, root) ->
    ProjectionPrefix (sources ++ [(table, source)]) (emitted ++ suffix) (roots ++ [root]).

Theorem projection_prefix_has_one_root_per_source_node : forall sources emitted roots,
  ProjectionPrefix sources emitted roots -> length roots = length sources.
Proof. intros sources emitted roots H. induction H; [reflexivity|]. repeat rewrite length_app. simpl. lia. Qed.

Theorem every_source_root_precedes_the_next_emission : forall sources emitted roots,
  ProjectionPrefix sources emitted roots -> Forall (fun root => root < length emitted) roots.
Proof.
  intros sources emitted roots H. induction H; [constructor|].
  apply compiled_main_root_is_new_and_in_range in H1. destruct H1 as [Hlower Hlast].
  apply Forall_app. split.
  - eapply Forall_impl; [|exact IHProjectionPrefix]. intros entry Hentry. cbn in Hentry. rewrite length_app. lia.
  - constructor; [rewrite length_app; lia|constructor].
Qed.

Lemma appending_a_fresh_root_preserves_distinct_roots : forall (roots : list nat) root,
  NoDup roots -> ~ In root roots -> NoDup (roots ++ [root]).
Proof.
  intros roots root Hunique. induction Hunique; intros Hfresh; simpl in Hfresh |- *.
  - constructor; [simpl; tauto|constructor].
  - constructor.
    + rewrite in_app_iff. simpl. intuition congruence.
    + apply IHHunique. simpl in Hfresh. tauto.
Qed.

Theorem projection_prefix_derives_distinct_source_roots : forall sources emitted roots,
  ProjectionPrefix sources emitted roots -> NoDup roots.
Proof.
  intros sources emitted roots H. induction H; [constructor|].
  apply appending_a_fresh_root_preserves_distinct_roots; [exact IHProjectionPrefix|].
  pose proof (every_source_root_precedes_the_next_emission _ _ _ H) as Hbounds.
  apply compiled_main_root_is_new_and_in_range in H1. destruct H1 as [Hlower Hlast].
  intros Hin. apply Forall_forall with (x := root) in Hbounds; [lia|exact Hin].
Qed.

Theorem every_projection_prefix_has_an_injective_source_map : forall sources emitted roots,
  ProjectionPrefix sources emitted roots -> ReferenceMapInjective (SourceRoots roots).
Proof. intros. apply distinct_source_roots_give_injective_reference_transport. eapply projection_prefix_derives_distinct_source_roots; eauto. Qed.

Theorem extending_source_roots_preserves_prior_lookup : forall roots later source target,
  SourceRoots roots source = Some target -> SourceRoots (roots ++ later) source = Some target.
Proof.
  intros roots later source target H. unfold SourceRoots in *.
  rewrite nth_error_app1; [exact H|]. apply nth_error_Some. congruence.
Qed.

Theorem the_next_source_index_selects_the_emitted_main_root : forall sources emitted roots table source mapped_fields suffix root,
  ProjectionPrefix sources emitted roots ->
  P.compile_node (length emitted) table (C.node (C.node_op source) mapped_fields) = Some (suffix, root) ->
  SourceRoots (roots ++ [root]) (length sources) = Some root /\
  exists main, nth_error (emitted ++ suffix) root = Some main /\
    P.machine_node_op main = P.project_main_operator (P.projection_main_template table) (C.node_op source).
Proof.
  intros sources emitted roots table source mapped_fields suffix root Hprefix Hcompile.
  pose proof (projection_prefix_has_one_root_per_source_node _ _ _ Hprefix) as Hcount.
  apply compiled_node_appends_its_main_root_after_every_auxiliary in Hcompile.
  destruct Hcompile as [auxiliaries [children [_ [Hsuffix Hroot]]]]. subst suffix root. split.
  - unfold SourceRoots. rewrite <- Hcount, nth_error_app2; [|lia]. rewrite Nat.sub_diag. reflexivity.
  - exists (P.machine_node (P.project_main_operator (P.projection_main_template table) (C.node_op source))
      children (P.projection_canonicalize table)).
    split; [|reflexivity]. rewrite nth_error_app2; [|lia].
    replace (length emitted + length auxiliaries - length emitted) with (length auxiliaries) by lia.
    rewrite nth_error_app2; [|lia]. rewrite Nat.sub_diag. reflexivity.
Qed.

Theorem root_resolution_preserves_requested_order_and_duplicates : forall roots requested resolved,
  K.ChildrenRemapped (SourceRoots roots) requested resolved ->
  length requested = length resolved /\
  forall position source, nth_error requested position = Some source ->
    exists target, nth_error resolved position = Some target /\ SourceRoots roots source = Some target.
Proof.
  intros roots requested resolved H. split; [eapply K.projected_children_preserve_order_and_arity; eauto|].
  induction H; intros position reference Hposition; destruct position; simpl in Hposition; try discriminate.
  - inversion Hposition; subst. eexists. split; [reflexivity|eassumption].
  - eapply IHChildrenRemapped; eauto.
Qed.

Theorem compiled_fields_retain_each_exact_auxiliary_block :
  forall position base projections fields nodes children projection field,
  P.compile_fields base projections fields = Some (nodes, children) ->
  nth_error projections position = Some projection -> nth_error fields position = Some field ->
  exists before_nodes after_nodes before_children after_children compiled,
    P.compile_fields base (firstn position projections) (firstn position fields) = Some (before_nodes, before_children) /\
    P.compile_field (base + length before_nodes) projection field = Some compiled /\
    nodes = before_nodes ++ P.compiled_field_nodes compiled ++ after_nodes /\
    children = before_children ++ P.compiled_parent_children compiled ++ after_children.
Proof.
  induction position as [|position IH]; intros base projections fields nodes children projection field Hcompile Hprojection Hfield;
    destruct projections as [|first_projection projections]; destruct fields as [|first_field fields];
    try discriminate; cbn [P.compile_fields] in Hcompile;
    destruct (P.compile_field base first_projection first_field) as [first|] eqn:Hfirst; try discriminate;
    destruct (P.compile_fields (base + length (P.compiled_field_nodes first)) projections fields)
      as [[later_nodes later_children]|] eqn:Hlater; try discriminate;
    inversion Hcompile; subst nodes children.
  - simpl in Hprojection, Hfield. inversion Hprojection; inversion Hfield; subst first_projection first_field.
    exists [], later_nodes, [], later_children, first. cbn. split; [reflexivity|].
    rewrite Nat.add_0_r. auto.
  - simpl in Hprojection, Hfield.
    destruct (IH _ _ _ _ _ _ _ Hlater Hprojection Hfield)
      as [before_nodes [after_nodes [before_children [after_children [compiled [Hbefore [Hselected [Hnodes Hchildren]]]]]]]].
    exists (P.compiled_field_nodes first ++ before_nodes), after_nodes,
      (P.compiled_parent_children first ++ before_children), after_children, compiled.
    split.
    + cbn [firstn P.compile_fields]. rewrite Hfirst, Hbefore. reflexivity.
    + split.
      * rewrite length_app. replace (base + (length (P.compiled_field_nodes first) + length before_nodes))
          with (base + length (P.compiled_field_nodes first) + length before_nodes) by lia. exact Hselected.
      * split; [rewrite Hnodes|rewrite Hchildren]; now rewrite app_assoc.
Qed.

Lemma field_transport_retains_every_source_position : forall resolve sources targets,
  Forall2 (FieldReferencesMapped resolve) sources targets ->
  forall position source, nth_error sources position = Some source ->
  exists target, nth_error targets position = Some target /\ FieldReferencesMapped resolve source target.
Proof.
  intros resolve sources targets H. induction H; intros position source Hsource; destruct position; simpl in Hsource; try discriminate.
  - inversion Hsource; subst. eexists. split; [reflexivity|eassumption].
  - eapply IHForall2; eauto.
Qed.

Theorem source_field_provenance_composes_with_existing_decoder :
  forall roots source_fields mapped_fields base projections nodes children position source projection,
  Forall2 (FieldReferencesMapped (SourceRoots roots)) source_fields mapped_fields ->
  P.compile_fields base projections mapped_fields = Some (nodes, children) ->
  nth_error source_fields position = Some source -> nth_error projections position = Some projection ->
  P.projection_valid projection ->
  exists mapped before_nodes after_nodes before_children after_children compiled,
    FieldReferencesMapped (SourceRoots roots) source mapped /\
    nth_error mapped_fields position = Some mapped /\
    P.compile_fields base (firstn position projections) (firstn position mapped_fields) = Some (before_nodes, before_children) /\
    P.compile_field (base + length before_nodes) projection mapped = Some compiled /\
    P.decode_field (base + length before_nodes) projection compiled = Some mapped /\
    nodes = before_nodes ++ P.compiled_field_nodes compiled ++ after_nodes /\
    children = before_children ++ P.compiled_parent_children compiled ++ after_children.
Proof.
  intros roots source_fields mapped_fields base projections nodes children position source projection
    Hmapped Hcompile Hsource Hprojection Hvalid.
  destruct (field_transport_retains_every_source_position _ _ _ Hmapped _ _ Hsource) as [mapped [Hposition Hfield]].
  destruct (compiled_fields_retain_each_exact_auxiliary_block _ _ _ _ _ _ _ _ Hcompile Hprojection Hposition)
    as [before_nodes [after_nodes [before_children [after_children [compiled [Hbefore [Hselected [Hnodes Hchildren]]]]]]]].
  exists mapped, before_nodes, after_nodes, before_children, after_children, compiled.
  repeat split; try assumption. eapply P.field_projection_is_lossless; eauto.
Qed.

Theorem emitted_parent_binds_its_exact_source_field_and_machine_segment :
  forall sources emitted roots table source mapped_fields suffix root position field projection,
  ProjectionPrefix sources emitted roots ->
  Forall2 (FieldReferencesMapped (SourceRoots roots)) (C.node_fields source) mapped_fields ->
  P.compile_node (length emitted) table (C.node (C.node_op source) mapped_fields) = Some (suffix, root) ->
  nth_error (C.node_fields source) position = Some field ->
  nth_error (P.projection_fields table) position = Some projection -> P.projection_valid projection ->
  exists mapped before_nodes after_nodes before_children after_children compiled parent,
    FieldReferencesMapped (SourceRoots roots) field mapped /\
    nth_error (emitted ++ suffix) root = Some parent /\
    P.machine_node_op parent = P.project_main_operator (P.projection_main_template table) (C.node_op source) /\
    SourceRoots (roots ++ [root]) (length sources) = Some root /\
    P.compile_field (length emitted + length before_nodes) projection mapped = Some compiled /\
    P.decode_field (length emitted + length before_nodes) projection compiled = Some mapped /\
    suffix = (before_nodes ++ P.compiled_field_nodes compiled ++ after_nodes) ++ [parent] /\
    P.machine_node_children parent = before_children ++ P.compiled_parent_children compiled ++ after_children /\
    forall other, FieldReferencesMapped (SourceRoots roots) other mapped -> other = field.
Proof.
  intros sources emitted roots table source mapped_fields suffix root position field projection
    Hprefix Hmapped Hcompile Hfield Hprojection Hvalid.
  pose proof Hcompile as Hshape. apply compiled_node_appends_its_main_root_after_every_auxiliary in Hshape.
  destruct Hshape as [auxiliaries [children [Hfields [Hsuffix Hroot]]]].
  destruct (source_field_provenance_composes_with_existing_decoder roots (C.node_fields source) mapped_fields
    (length emitted) (P.projection_fields table) auxiliaries children position field projection
    Hmapped Hfields Hfield Hprojection Hvalid)
    as [mapped [before_nodes [after_nodes [before_children [after_children [compiled
      [Htransport [Hposition [Hbefore [Hselected [Hdecode [Hnodes Hchildren]]]]]]]]]]]].
  set (parent := P.machine_node (P.project_main_operator (P.projection_main_template table) (C.node_op source))
    children (P.projection_canonicalize table)).
  exists mapped, before_nodes, after_nodes, before_children, after_children, compiled, parent.
  split; [exact Htransport|]. split.
  - rewrite Hsuffix, Hroot. rewrite nth_error_app2; [|lia].
    replace (length emitted + length auxiliaries - length emitted) with (length auxiliaries) by lia.
    rewrite nth_error_app2; [|lia]. rewrite Nat.sub_diag. reflexivity.
  - split; [reflexivity|]. split.
    + exact (proj1 (the_next_source_index_selects_the_emitted_main_root _ _ _ _ _ _ _ _ Hprefix Hcompile)).
    + split; [exact Hselected|]. split; [exact Hdecode|]. split.
      * rewrite Hsuffix, Hnodes. reflexivity.
      * split; [exact Hchildren|]. intros other Hother.
        eapply injective_reference_transport_retains_the_entire_source_field;
          [eapply every_projection_prefix_has_an_injective_source_map; exact Hprefix|exact Hother|exact Htransport].
Qed.

Definition example_variable_template := P.machine_op 10 [70; 71].
Definition example_arity_template := P.machine_op 11 [80; 81].
Definition example_variable_table := P.projection_table (P.machine_op 0 [90]) [P.ProjectVariable example_variable_template] false.
Definition example_scope_table := P.projection_table (P.machine_op 1 [91]) [P.ProjectScope 0 example_arity_template] false.
Definition example_variable_source := C.node (C.core_op 0 0 0 None) [C.VariableField (C.BoundVariable 0 1)].
Definition example_scope_source := C.node (C.core_op 1 1 1 None) [C.ScopeRef 0 2 0].
Definition example_variable_machine :=
  [P.leaf (P.instantiate example_variable_template [0; 0; 1]);
   P.machine_node (P.machine_op 0 [90]) [0] false].
Definition example_scope_machine :=
  [P.leaf (P.instantiate example_arity_template [2]);
   P.machine_node (P.machine_op 1 [91]) [2; 1] false].
Definition example_sources := [(example_variable_table, example_variable_source); (example_scope_table, example_scope_source)].

Theorem the_variable_auxiliary_precedes_its_actual_main_root :
  P.compile_node 0 example_variable_table example_variable_source = Some (example_variable_machine, 1).
Proof. reflexivity. Qed.

Theorem the_scope_body_uses_the_mapped_main_root :
  FieldReferencesMapped (SourceRoots [1]) (C.ScopeRef 0 2 0) (C.ScopeRef 0 2 1) /\
  P.compile_node 2 example_scope_table (C.node (C.node_op example_scope_source) [C.ScopeRef 0 2 1]) =
    Some (example_scope_machine, 3).
Proof. split; [constructor; reflexivity|reflexivity]. Qed.

Theorem the_actual_two_node_projection_constructs_distinct_nonidentity_roots :
  ProjectionPrefix example_sources (example_variable_machine ++ example_scope_machine) [1; 3].
Proof.
  eapply projection_prefix_next with (sources := [(example_variable_table, example_variable_source)])
    (emitted := example_variable_machine) (roots := [1]) (mapped_fields := [C.ScopeRef 0 2 1]).
  - change (ProjectionPrefix ([] ++ [(example_variable_table, example_variable_source)])
      ([] ++ example_variable_machine) ([] ++ [1])).
    eapply projection_prefix_next with (mapped_fields := [C.VariableField (C.BoundVariable 0 1)]).
    + constructor.
    + repeat constructor.
    + exact the_variable_auxiliary_precedes_its_actual_main_root.
  - constructor; [exact (proj1 the_scope_body_uses_the_mapped_main_root)|constructor].
  - exact (proj2 the_scope_body_uses_the_mapped_main_root).
Qed.

Theorem reusing_the_canonical_body_index_selects_the_wrong_machine_node :
  P.compile_node 2 example_scope_table example_scope_source =
    Some ([P.leaf (P.instantiate example_arity_template [2]);
      P.machine_node (P.machine_op 1 [91]) [2; 0] false], 3) /\
  ~ FieldReferencesMapped (SourceRoots [1]) (C.ScopeRef 0 2 0) (C.ScopeRef 0 2 0).
Proof. split; [reflexivity|]. intros H. inversion H; discriminate. Qed.

Theorem the_mapped_scope_field_decodes_and_recovers_its_source_body :
  let compiled := P.compiled_field [P.leaf (P.instantiate example_arity_template [2])] [2; 1] in
  P.compile_field 2 (P.ProjectScope 0 example_arity_template) (C.ScopeRef 0 2 1) = Some compiled /\
  P.decode_field 2 (P.ProjectScope 0 example_arity_template) compiled = Some (C.ScopeRef 0 2 1) /\
  forall source, FieldReferencesMapped (SourceRoots [1]) source (C.ScopeRef 0 2 1) -> source = C.ScopeRef 0 2 0.
Proof.
  cbn zeta. split; [reflexivity|]. split; [reflexivity|]. intros source Hsource.
  eapply injective_reference_transport_retains_the_entire_source_field; [|exact Hsource|exact (proj1 the_scope_body_uses_the_mapped_main_root)].
  apply distinct_source_roots_give_injective_reference_transport. constructor; [simpl; tauto|constructor].
Qed.

Theorem repeated_forest_roots_preserve_their_positions :
  K.ChildrenRemapped (SourceRoots [1; 3]) [1; 0; 1] [3; 1; 3].
Proof. repeat constructor. Qed.

Theorem projection_and_scope_checking_use_the_same_canonical_arena :
  map snd example_sources = O.example_reference_arena /\
  O.ScopeAt O.example_category_sorts O.example_sorts (map snd example_sources)
    (O.example_scope_schemas (O.scope_schema 0 0 0 None)) (O.scope_limits 8 8)
    [] [] [F.binding 10 0; F.binding 11 0] 1 0 0 [O.example_two_binder_frame] /\
  O.ReferenceAt O.example_category_sorts O.example_sorts 8 [O.example_two_binder_frame] [] (fun _ => None)
    (map snd example_sources) O.example_reference_schemas 0 0 (F.binding 11 0) /\
  SourceRoots [1; 3] 0 = Some 1 /\
  nth_error (example_variable_machine ++ example_scope_machine) 1 =
    Some (P.machine_node (P.machine_op 0 [90]) [0] false) /\
  T.RegisteredTyped O.example_sorts (fun _ _ _ => False) (fun _ => None)
    (O.lexical_scope [O.example_two_binder_frame] []) (F.Bound (F.binding 11 0)) 0.
Proof.
  split; [reflexivity|]. split; [exact O.the_two_binder_scope_preserves_its_reference_body|].
  split; [exact O.the_two_binder_reference_body_selects_its_second_binding|].
  split; [reflexivity|]. split; [reflexivity|]. exact (proj2 (proj2 O.a_two_binder_scope_and_its_reference_body_compose)).
Qed.

Fixpoint MachineNodesBackward base (nodes : list P.MachineNode) : Prop :=
  match nodes with
  | [] => True
  | node :: rest => Forall (fun child => child < base) (P.machine_node_children node) /\ MachineNodesBackward (S base) rest
  end.

Definition CompiledFieldBackward base compiled :=
  MachineNodesBackward base (P.compiled_field_nodes compiled) /\
  Forall (fun child => child < base + length (P.compiled_field_nodes compiled)) (P.compiled_parent_children compiled).

Lemma reference_bounds_can_increase : forall references before after,
  before <= after -> Forall (fun reference => reference < before) references ->
  Forall (fun reference => reference < after) references.
Proof. intros references before after Hbound Hrefs. eapply Forall_impl; [|exact Hrefs]. intros x Hx. cbn in Hx. lia. Qed.

Lemma machine_blocks_preserve_backward_references : forall before after base,
  MachineNodesBackward base before -> MachineNodesBackward (base + length before) after ->
  MachineNodesBackward base (before ++ after).
Proof.
  induction before as [|node before IH]; intros after base Hbefore Hafter; simpl in *.
  - now rewrite Nat.add_0_r in Hafter.
  - destruct Hbefore as [Hnode Hbefore]. split; [exact Hnode|]. apply IH; [exact Hbefore|].
    replace (S base + length before) with (base + S (length before)) by lia. exact Hafter.
Qed.

Lemma value_entry_extraction_preserves_reference_bounds : forall entries references base,
  P.value_references entries = Some references ->
  Forall (fun reference => reference < base) (concat (map C.collection_entry_refs entries)) ->
  Forall (fun reference => reference < base) references.
Proof.
  induction entries as [|entry entries IH]; intros references base Hextract Hbound; simpl in Hextract.
  - inversion Hextract; constructor.
  - destruct entry as [reference|key value]; [|discriminate].
    destruct (P.value_references entries) as [later|] eqn:Hlater; [|discriminate].
    inversion Hextract; subst. inversion Hbound; subst. constructor; eauto.
Qed.

Lemma pathmap_key_extraction_preserves_reference_bounds : forall entries references base,
  P.pathmap_set_references entries = Some references ->
  Forall (fun reference => reference < base) (concat (map C.pathmap_entry_refs entries)) ->
  Forall (fun reference => reference < base) references.
Proof.
  induction entries as [|entry entries IH]; intros references base Hextract Hbound; simpl in Hextract.
  - inversion Hextract; constructor.
  - destruct entry as [reference|key value]; [|discriminate].
    destruct (P.pathmap_set_references entries) as [later|] eqn:Hlater; [|discriminate].
    inversion Hextract; subst. inversion Hbound; subst. constructor; eauto.
Qed.

Lemma compiled_collection_pairs_preserve_backward_references : forall entries base template nodes roots,
  P.compile_pair_entries base template entries = Some (nodes, roots) ->
  Forall (fun reference => reference < base) (concat (map C.collection_entry_refs entries)) ->
  MachineNodesBackward base nodes /\ Forall (fun root => root < base + length nodes) roots.
Proof.
  induction entries as [|entry entries IH]; intros base template nodes roots Hcompile Hbound; simpl in Hcompile.
  - inversion Hcompile; subst. split; constructor.
  - destruct entry as [reference|key value]; [discriminate|].
    destruct (P.compile_pair_entries (S base) template entries) as [[later_nodes later_roots]|] eqn:Hlater; [|discriminate].
    inversion Hcompile; subst. cbn in Hbound.
    inversion Hbound as [|first rest Hkey Hrest]; subst. inversion Hrest as [|second tail Hvalue Htail]; subst.
    assert (Hlater_bounds : Forall (fun reference => reference < S base) (concat (map C.collection_entry_refs entries))).
    { eapply reference_bounds_can_increase with (before := base); [lia|exact Htail]. }
    destruct (IH _ _ _ _ Hlater Hlater_bounds) as [Hnodes Hroots].
    split.
    + split; [constructor; [exact Hkey|constructor; [exact Hvalue|constructor]]|exact Hnodes].
    + cbn. constructor; [lia|]. replace (base + S (length later_nodes)) with (S base + length later_nodes) by lia. exact Hroots.
Qed.

Lemma compiled_pathmap_pairs_preserve_backward_references : forall entries base template nodes roots,
  P.compile_pathmap_pair_entries base template entries = Some (nodes, roots) ->
  Forall (fun reference => reference < base) (concat (map C.pathmap_entry_refs entries)) ->
  MachineNodesBackward base nodes /\ Forall (fun root => root < base + length nodes) roots.
Proof.
  induction entries as [|entry entries IH]; intros base template nodes roots Hcompile Hbound; simpl in Hcompile.
  - inversion Hcompile; subst. split; constructor.
  - destruct entry as [reference|key value]; [discriminate|].
    destruct (P.compile_pathmap_pair_entries (S base) template entries) as [[later_nodes later_roots]|] eqn:Hlater; [|discriminate].
    inversion Hcompile; subst. cbn in Hbound.
    inversion Hbound as [|first rest Hkey Hrest]; subst. inversion Hrest as [|second tail Hvalue Htail]; subst.
    assert (Hlater_bounds : Forall (fun reference => reference < S base) (concat (map C.pathmap_entry_refs entries))).
    { eapply reference_bounds_can_increase with (before := base); [lia|exact Htail]. }
    destruct (IH _ _ _ _ Hlater Hlater_bounds) as [Hnodes Hroots].
    split.
    + split; [constructor; [exact Hkey|constructor; [exact Hvalue|constructor]]|exact Hnodes].
    + cbn. constructor; [lia|]. replace (base + S (length later_nodes)) with (S base + length later_nodes) by lia. exact Hroots.
Qed.

Lemma a_field_without_auxiliaries_preserves_backward_references : forall base children,
  Forall (fun child => child < base) children -> CompiledFieldBackward base (P.compiled_field [] children).
Proof. intros. split; [constructor|]. simpl. now rewrite Nat.add_0_r. Qed.

Lemma a_single_auxiliary_preserves_backward_references : forall base operator children canonicalize,
  Forall (fun child => child < base) children ->
  CompiledFieldBackward base (P.compiled_field [P.machine_node operator children canonicalize] [base]).
Proof. intros. split; [split; [assumption|constructor]|]. simpl. constructor; [lia|constructor]. Qed.

Lemma a_leaf_auxiliary_preserves_parent_references : forall base operator children,
  Forall (fun child => child < base + 1) children ->
  CompiledFieldBackward base (P.compiled_field [P.leaf operator] children).
Proof. intros. split; [split; constructor|exact H]. Qed.

Lemma an_auxiliary_spine_preserves_its_earlier_pairs : forall base nodes roots operator canonicalize,
  MachineNodesBackward base nodes -> Forall (fun root => root < base + length nodes) roots ->
  CompiledFieldBackward base (P.compiled_field
    (nodes ++ [P.machine_node operator roots canonicalize]) [base + length nodes]).
Proof.
  intros base nodes roots operator canonicalize Hnodes Hroots. split.
  - apply machine_blocks_preserve_backward_references; [exact Hnodes|]. split; [exact Hroots|constructor].
  - cbn [P.compiled_field_nodes P.compiled_parent_children]. rewrite length_app. simpl. constructor; [lia|constructor].
Qed.

Theorem every_existing_field_projection_preserves_backward_references : forall base projection field compiled,
  P.compile_field base projection field = Some compiled ->
  Forall (fun reference => reference < base) (C.field_refs field) -> CompiledFieldBackward base compiled.
Proof.
  intros base projection field compiled Hcompile Hbound.
  destruct projection; destruct field; cbn [P.compile_field] in Hcompile; try discriminate; cbn [C.field_refs] in Hbound.
  - inversion Hcompile; subst. apply a_field_without_auxiliaries_preserves_backward_references. exact Hbound.
  - inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. exact Hbound.
  - destruct (Nat.eqb n n0); [|discriminate]. destruct (P.value_references l) as [references|] eqn:Hextract; [|discriminate].
    inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references.
    eapply value_entry_extraction_preserves_reference_bounds; eauto.
  - destruct (Nat.eqb n n0); [|discriminate]. destruct (P.compile_pair_entries base m0 l) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. destruct (compiled_collection_pairs_preserve_backward_references _ _ _ _ _ Hpairs Hbound) as [Hnodes Hroots].
    apply an_auxiliary_spine_preserves_its_earlier_pairs; assumption.
  - destruct (Nat.eqb n n0); [|discriminate]. destruct (P.value_references l) as [references|] eqn:Hextract; [|discriminate].
    inversion Hcompile; subst. apply a_field_without_auxiliaries_preserves_backward_references.
    eapply value_entry_extraction_preserves_reference_bounds; eauto.
  - destruct (Nat.eqb n n0); [|discriminate]. destruct (P.compile_pair_entries base m l) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. exact (compiled_collection_pairs_preserve_backward_references _ _ _ _ _ Hpairs Hbound).
  - destruct p.
    + destruct l; [|discriminate]. inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
    + destruct (P.pathmap_set_references l) as [references|] eqn:Hextract; [|discriminate].
      inversion Hcompile; subst. apply a_leaf_auxiliary_preserves_parent_references. constructor; [lia|].
      eapply reference_bounds_can_increase with (before := base); [lia|].
      eapply pathmap_key_extraction_preserves_reference_bounds; eauto.
    + destruct (P.compile_pathmap_pair_entries (S base) m2 l) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
      inversion Hcompile; subst.
      assert (Hlater : Forall (fun reference => reference < S base) (concat (map C.pathmap_entry_refs l))).
      { eapply reference_bounds_can_increase with (before := base); [lia|exact Hbound]. }
      destruct (compiled_pathmap_pairs_preserve_backward_references _ _ _ _ _ Hpairs Hlater) as [Hnodes Hroots].
      split; [split; [constructor|exact Hnodes]|]. cbn. constructor; [lia|].
      replace (base + S (length nodes)) with (S base + length nodes) by lia. exact Hroots.
  - destruct o.
    + inversion Hcompile; subst. apply a_field_without_auxiliaries_preserves_backward_references. exact Hbound.
    + inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
  - destruct o.
    + inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. exact Hbound.
    + inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
  - destruct o; inversion Hcompile; subst; apply a_single_auxiliary_preserves_backward_references; constructor.
  - destruct (Nat.eqb n n0); [|discriminate]. inversion Hcompile; subst.
    apply a_leaf_auxiliary_preserves_parent_references. constructor; [lia|].
    eapply reference_bounds_can_increase with (before := base); [lia|exact Hbound].
  - inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
  - inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
  - inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
  - destruct (Nat.eqb n n0); [|discriminate]. inversion Hcompile; subst.
    apply a_single_auxiliary_preserves_backward_references. constructor.
  - inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
  - inversion Hcompile; subst. apply a_single_auxiliary_preserves_backward_references. constructor.
Qed.

Theorem compiled_field_lists_preserve_backward_references : forall projections fields base nodes children,
  P.compile_fields base projections fields = Some (nodes, children) ->
  Forall (fun reference => reference < base) (C.fields_refs fields) ->
  MachineNodesBackward base nodes /\ Forall (fun child => child < base + length nodes) children.
Proof.
  induction projections as [|projection projections IH]; intros fields base nodes children Hcompile Hbound;
    destruct fields as [|field fields]; cbn [P.compile_fields] in Hcompile; try discriminate.
  - inversion Hcompile; subst. split; constructor.
  - destruct (P.compile_field base projection field) as [first|] eqn:Hfirst; [|discriminate].
    destruct (P.compile_fields (base + length (P.compiled_field_nodes first)) projections fields)
      as [[later_nodes later_children]|] eqn:Hlater; [|discriminate].
    inversion Hcompile; subst. change (Forall (fun reference => reference < base) (C.field_refs field ++ C.fields_refs fields)) in Hbound.
    apply Forall_app in Hbound as [Hhead Htail].
    destruct (every_existing_field_projection_preserves_backward_references _ _ _ _ Hfirst Hhead) as [Hnodes Hchildren].
    assert (Htail_bounds : Forall (fun reference => reference < base + length (P.compiled_field_nodes first)) (C.fields_refs fields)).
    { eapply reference_bounds_can_increase with (before := base); [lia|exact Htail]. }
    destruct (IH _ _ _ _ Hlater Htail_bounds) as [Hlater_nodes Hlater_children]. split.
    + apply machine_blocks_preserve_backward_references; assumption.
    + apply Forall_app. rewrite length_app. split.
      * eapply reference_bounds_can_increase; [|exact Hchildren]. lia.
      * replace (base + (length (P.compiled_field_nodes first) + length later_nodes))
          with (base + length (P.compiled_field_nodes first) + length later_nodes) by lia. exact Hlater_children.
Qed.

Theorem compiled_node_preserves_all_auxiliary_and_main_references : forall base table source suffix root,
  P.compile_node base table source = Some (suffix, root) ->
  Forall (fun reference => reference < base) (C.fields_refs (C.node_fields source)) ->
  MachineNodesBackward base suffix.
Proof.
  intros base table source suffix root Hcompile Hbound.
  apply compiled_node_appends_its_main_root_after_every_auxiliary in Hcompile.
  destruct Hcompile as [auxiliaries [children [Hfields [Hsuffix Hroot]]]]. subst suffix.
  destruct (compiled_field_lists_preserve_backward_references _ _ _ _ _ Hfields Hbound) as [Hnodes Hchildren].
  apply machine_blocks_preserve_backward_references; [exact Hnodes|]. split; [exact Hchildren|constructor].
Qed.

Lemma mapped_references_use_only_the_available_machine_roots : forall roots bound sources targets,
  Forall (fun root => root < bound) roots -> K.ChildrenRemapped (SourceRoots roots) sources targets ->
  Forall (fun target => target < bound) targets.
Proof.
  intros roots bound sources targets Hroots Hmapped. induction Hmapped; constructor; [|assumption].
  apply Forall_forall with (x := target) in Hroots; [exact Hroots|].
  eapply nth_error_In. exact H.
Qed.

Theorem transported_fields_reference_only_the_existing_machine_prefix : forall sources emitted roots source_fields mapped_fields,
  ProjectionPrefix sources emitted roots ->
  Forall2 (FieldReferencesMapped (SourceRoots roots)) source_fields mapped_fields ->
  Forall (fun reference => reference < length emitted) (C.fields_refs mapped_fields).
Proof.
  intros sources emitted roots source_fields mapped_fields Hprefix Hfields.
  eapply mapped_references_use_only_the_available_machine_roots.
  - eapply every_source_root_precedes_the_next_emission. exact Hprefix.
  - eapply mapped_entry_lists_retain_references; [|exact Hfields].
    intros. eapply field_reference_transport_retains_every_ordered_reference; eauto.
Qed.

Theorem projection_prefix_preserves_every_machine_backward_reference : forall sources emitted roots,
  ProjectionPrefix sources emitted roots -> MachineNodesBackward 0 emitted.
Proof.
  intros sources emitted roots Hprefix.
  induction Hprefix as [|sources emitted roots table source mapped_fields suffix root Hprefix IH Hfields Hcompile]; [constructor|].
  apply machine_blocks_preserve_backward_references; [exact IH|].
  eapply compiled_node_preserves_all_auxiliary_and_main_references; [exact Hcompile|].
  eapply transported_fields_reference_only_the_existing_machine_prefix; eauto.
Qed.

Lemma machine_backward_references_hold_at_each_actual_position : forall nodes base,
  MachineNodesBackward base nodes -> forall position node, nth_error nodes position = Some node ->
  Forall (fun child => child < base + position) (P.machine_node_children node).
Proof.
  induction nodes as [|first nodes IH]; intros base Hnodes position node Hnode; destruct position; simpl in Hnode; try discriminate.
  - inversion Hnode; subst. rewrite Nat.add_0_r. exact (proj1 Hnodes).
  - replace (base + S position) with (S base + position) by lia. eapply IH; [exact (proj2 Hnodes)|exact Hnode].
Qed.

Theorem every_emitted_child_precedes_its_consuming_machine_node : forall sources emitted roots position node,
  ProjectionPrefix sources emitted roots -> nth_error emitted position = Some node ->
  Forall (fun child => child < position) (P.machine_node_children node).
Proof.
  intros. change (Forall (fun child => child < 0 + position) (P.machine_node_children node)).
  eapply machine_backward_references_hold_at_each_actual_position; [|exact H0].
  eapply projection_prefix_preserves_every_machine_backward_reference; eauto.
Qed.

Theorem a_matching_canonical_prefix_has_the_expected_source_root_count :
  forall sources emitted roots arena parent canonical,
  ProjectionPrefix sources emitted roots -> map snd sources = firstn parent arena ->
  nth_error arena parent = Some canonical -> length roots = parent.
Proof.
  intros sources emitted roots arena parent canonical Hprefix Hsource Hparent.
  pose proof (projection_prefix_has_one_root_per_source_node _ _ _ Hprefix) as Hcount.
  assert (Hbound : parent < length arena) by (apply nth_error_Some; congruence).
  apply (f_equal (@length (C.Node C.CoreOp))) in Hsource.
  rewrite length_map, length_firstn, Nat.min_l in Hsource; lia.
Qed.

Theorem checked_scope_projection_recovers_its_canonical_body_before_interpretation :
  forall sources emitted roots arena parent position category_sorts sorts schemas limits frames ambient roster body extended base template,
  ProjectionPrefix sources emitted roots -> map snd sources = firstn parent arena ->
  O.ScopeAt category_sorts sorts arena schemas limits frames ambient roster parent position body extended ->
  exists domain machine_body compiled,
    SourceRoots roots body = Some machine_body /\
    P.compile_field base (P.ProjectScope domain template) (C.ScopeRef domain (length roster) machine_body) = Some compiled /\
    P.decode_field base (P.ProjectScope domain template) compiled = Some (C.ScopeRef domain (length roster) machine_body) /\
    FieldReferencesMapped (SourceRoots roots) (C.ScopeRef domain (length roster) body) (C.ScopeRef domain (length roster) machine_body) /\
    O.lexical_scope extended ambient = O.lexical_scope frames ambient ++ roster /\
    forall candidate, FieldReferencesMapped (SourceRoots roots) candidate (C.ScopeRef domain (length roster) machine_body) ->
      candidate = C.ScopeRef domain (length roster) body.
Proof.
  intros sources emitted roots arena parent position category_sorts sorts schemas limits frames ambient roster body extended base template
    Hprefix Hsource Hscope.
  pose proof (O.a_scope_at_an_admitted_field_uses_a_backward_body_reference _ _ _ _ _ _ _ _ _ _ _ _ Hscope) as Hbefore.
  destruct Hscope as [Hshape [node [schema [field [Hparent [Hfield [Hschema Hview]]]]]]].
  pose proof (a_matching_canonical_prefix_has_the_expected_source_root_count _ _ _ _ _ _ Hprefix Hsource Hparent) as Hcount.
  assert (Hmapped : exists machine_body, SourceRoots roots body = Some machine_body).
  { unfold SourceRoots. destruct (nth_error roots body) eqn:Hlookup; [eauto|]. apply nth_error_None in Hlookup. lia. }
  destruct Hmapped as [machine_body Hmapped].
  pose proof (O.a_scope_body_uses_exactly_the_extended_lexical_context _ _ _ _ _ _ _ _ _ _ _ Hview) as [Hcontext Hunique].
  inversion Hview; subst.
  set (compiled := P.compiled_field [P.leaf (P.instantiate template [length roster])] [base; machine_body]).
  assert (Hcompile : P.compile_field base (P.ProjectScope (O.scope_domain schema) template)
    (C.ScopeRef (O.scope_domain schema) (length roster) machine_body) = Some compiled).
  { cbn [P.compile_field]. rewrite Nat.eqb_refl. reflexivity. }
  assert (Htransport : FieldReferencesMapped (SourceRoots roots)
    (C.ScopeRef (O.scope_domain schema) (length roster) body) (C.ScopeRef (O.scope_domain schema) (length roster) machine_body)).
  { constructor. exact Hmapped. }
  exists (O.scope_domain schema), machine_body, compiled.
  split; [exact Hmapped|]. split; [exact Hcompile|]. split.
  - now apply P.scope_projection_is_lossless.
  - split; [exact Htransport|]. split; [exact Hcontext|]. intros candidate Hcandidate.
    eapply injective_reference_transport_retains_the_entire_source_field;
      [eapply every_projection_prefix_has_an_injective_source_map; exact Hprefix|exact Hcandidate|exact Htransport].
Qed.

End RewriteProjectionRoots.
