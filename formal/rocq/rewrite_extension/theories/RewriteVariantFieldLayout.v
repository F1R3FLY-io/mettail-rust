From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteConstructorArguments.
Import ListNotations.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module Params := RewriteConstructorArguments.Params.
Module Types := RewriteConstructorArguments.Types.

Module RewriteVariantFieldLayout.

Definition leaf_name leaf := match Params.kind leaf with
| Params.LSimple _ name _ | Params.LGuardBody _ name => name
| Params.LAbstraction _ _ body _ | Params.LMultiAbstraction _ _ body _ => body end.

Definition leaf_slot leaf := A.slot (leaf_name leaf)
  (A.ParameterSlot (Params.original_handle leaf)) (Params.is_optional leaf).

Definition has_origin original field := match A.slot_source field with
| A.ParameterSlot handle => Nat.eqb original handle | _ => false end.

Definition reached original slots := existsb (has_origin original) slots.

Definition is_selected selected leaf := match selected with
| None => false
| Some scope => Nat.eqb (Params.original_handle leaf) (Params.original_handle scope) end.

Definition missing_leaves walk selected leaves := filter
  (fun leaf => negb (is_selected selected leaf) && negb (reached (Params.original_handle leaf) walk)) leaves.

Definition complete_layout walk selected leaves :=
  walk ++ map leaf_slot (missing_leaves walk selected leaves) ++
    match selected with None => [] | Some scope => [leaf_slot scope] end.

Definition produced_layout (has_pattern : bool) walk selected leaves :=
  if has_pattern then complete_layout walk selected leaves else map leaf_slot leaves.

Definition SlotMatches leaf slot :=
  A.slot_source slot = A.ParameterSlot (Params.original_handle leaf) /\
  A.slot_optional slot = Params.is_optional leaf.

Definition ConsistentDeclarations leaves := forall first second,
  In first leaves -> In second leaves ->
  Params.original_handle first = Params.original_handle second ->
  Params.is_optional first = Params.is_optional second.

Definition WalkFromDeclarations leaves walk := forall slot original,
  In slot walk -> A.slot_source slot = A.ParameterSlot original ->
  exists leaf, In leaf leaves /\ Params.original_handle leaf = original /\
    A.slot_optional slot = Params.is_optional leaf.

Definition SelectedFromDeclarations (leaves : list Params.Leaf) selected :=
  match selected with None => True | Some scope => In scope leaves end.

Lemma leaf_slot_preserves_original_identity_and_optionality : forall leaf,
  SlotMatches leaf (leaf_slot leaf).
Proof. intros; split; reflexivity. Qed.

Lemma reached_has_an_exact_parameter_occurrence : forall original walk,
  reached original walk = true <->
  exists slot, In slot walk /\ A.slot_source slot = A.ParameterSlot original.
Proof.
  intros original walk. unfold reached. rewrite existsb_exists. split.
  - intros [slot [Hin Hmatch]]. unfold has_origin in Hmatch.
    destruct (A.slot_source slot) as [handle|kind|open close kind] eqn:Hsource; try discriminate.
    apply Nat.eqb_eq in Hmatch. subst handle. exists slot. auto.
  - intros [slot [Hin Hsource]]. exists slot. split; [exact Hin|].
    unfold has_origin. rewrite Hsource. apply Nat.eqb_refl.
Qed.

Theorem auxiliary_capture_spellings_cannot_hide_a_parameter : forall original name token open close kind optional,
  reached original [A.slot name (A.TokenTextSlot token) optional;
    A.slot name (A.GuestBodySlot open close kind) optional] = false.
Proof. reflexivity. Qed.

Theorem completion_retains_every_walk_position : forall walk selected leaves index slot,
  nth_error walk index = Some slot ->
  nth_error (complete_layout walk selected leaves) index = Some slot.
Proof.
  intros walk selected leaves index slot H. unfold complete_layout.
  rewrite nth_error_app1; [exact H|]. apply nth_error_Some. rewrite H. discriminate.
Qed.

Theorem completion_preserves_every_declared_parameter : forall leaves walk selected leaf,
  ConsistentDeclarations leaves -> WalkFromDeclarations leaves walk ->
  SelectedFromDeclarations leaves selected -> In leaf leaves ->
  exists slot, In slot (complete_layout walk selected leaves) /\ SlotMatches leaf slot.
Proof.
  intros leaves walk selected leaf Hconsistent Hwalk Hselected Hin.
  destruct (is_selected selected leaf) eqn:Hscope.
  - destruct selected as [scope|]; [|discriminate].
    unfold is_selected in Hscope. apply Nat.eqb_eq in Hscope.
    exists (leaf_slot scope). split.
    + unfold complete_layout. apply in_or_app. right. apply in_or_app. right. now left.
    + split; simpl; [now rewrite Hscope|]. symmetry. eapply Hconsistent; eauto.
  - destruct (reached (Params.original_handle leaf) walk) eqn:Hreached.
    + apply reached_has_an_exact_parameter_occurrence in Hreached.
      destruct Hreached as [slot [Hslot Horigin]].
      destruct (Hwalk slot (Params.original_handle leaf) Hslot Horigin)
        as [other [Hother [Hsame Hoptional]]].
      exists slot. split; [unfold complete_layout; apply in_or_app; auto|].
      split; [exact Horigin|]. rewrite Hoptional. eapply Hconsistent; eauto.
    + exists (leaf_slot leaf). split; [|apply leaf_slot_preserves_original_identity_and_optionality].
      unfold complete_layout. apply in_or_app. right. apply in_or_app. left.
      apply in_map. unfold missing_leaves. apply filter_In. split; [exact Hin|].
      rewrite Hscope, Hreached. reflexivity.
Qed.

Theorem completion_invents_no_parameter_origin : forall leaves walk selected slot original,
  WalkFromDeclarations leaves walk -> SelectedFromDeclarations leaves selected ->
  In slot (complete_layout walk selected leaves) ->
  A.slot_source slot = A.ParameterSlot original ->
  exists leaf, In leaf leaves /\ Params.original_handle leaf = original /\
    A.slot_optional slot = Params.is_optional leaf.
Proof.
  intros leaves walk selected slot original Hwalk Hselected Hin Horigin.
  unfold complete_layout in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - eapply Hwalk; eauto.
  - apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply in_map_iff in Hin. destruct Hin as [leaf [<- Hin]].
      apply filter_In in Hin. simpl in Horigin. injection Horigin as Horigin.
      exists leaf. repeat split; try reflexivity; tauto.
    + destruct selected as [scope|]; [|contradiction]. simpl in Hin.
      destruct Hin as [<-|Hin]; [|contradiction]. simpl in Horigin. injection Horigin as Horigin.
      exists scope. repeat split; try reflexivity; assumption.
Qed.

Theorem completed_layout_has_both_semantic_storage_associations : forall leaves walk selected,
  ConsistentDeclarations leaves -> WalkFromDeclarations leaves walk ->
  SelectedFromDeclarations leaves selected ->
  A.CompleteAssociations leaves (complete_layout walk selected leaves).
Proof.
  intros leaves walk selected Hconsistent Hwalk Hselected. split.
  - intros argument leaf Hleaf.
    destruct (completion_preserves_every_declared_parameter leaves walk selected leaf Hconsistent Hwalk Hselected
      (nth_error_In leaves argument Hleaf)) as [slot [Hin [Horigin Hoptional]]].
    apply In_nth_error in Hin. destruct Hin as [position Hslot].
    exists position, leaf, slot. repeat split; assumption.
  - intros position slot original Hslot Horigin.
    destruct (completion_invents_no_parameter_origin leaves walk selected slot original Hwalk Hselected
      (nth_error_In _ _ Hslot) Horigin) as [leaf [Hin [Hsame Hoptional]]].
    apply In_nth_error in Hin. destruct Hin as [argument Hleaf].
    exists argument, leaf, slot. repeat split; try assumption. now rewrite Hsame.
Qed.

Theorem no_pattern_preserves_the_original_declaration_roster : forall walk selected leaves,
  produced_layout false walk selected leaves = map leaf_slot leaves.
Proof. reflexivity. Qed.

Theorem selected_scope_retains_the_entire_prefix : forall walk scope leaves,
  complete_layout walk (Some scope) leaves =
    (walk ++ map leaf_slot (missing_leaves walk (Some scope) leaves)) ++ [leaf_slot scope].
Proof. intros. unfold complete_layout. apply app_assoc. Qed.

Theorem no_selected_scope_adds_no_special_trailing_field : forall walk leaves,
  complete_layout walk None leaves = walk ++ map leaf_slot (missing_leaves walk None leaves).
Proof. intros. unfold complete_layout. now rewrite app_nil_r. Qed.

Definition lookup_leaf selected name leaves := find
  (fun leaf => negb (is_selected selected leaf) && Nat.eqb name (leaf_name leaf)) leaves.

Definition is_single store original := match Params.source_param store original with
| Params.SAbstraction _ _ _ => true | _ => false end.

Definition is_multiple store original := match Params.source_param store original with
| Params.SMultiAbstraction _ _ _ => true | _ => false end.

Definition scope_leaf store original := match Params.source_param store original with
| Params.SAbstraction binder body ty => Some (Params.Build_Leaf (Params.LAbstraction original binder body ty) false)
| Params.SMultiAbstraction binder body ty => Some (Params.Build_Leaf (Params.LMultiAbstraction original binder body ty) false)
| _ => None end.

Definition select_top_scope store top :=
  match find (is_multiple store) top with
  | Some original => scope_leaf store original
  | None => match find (is_single store) top with
    | Some original => scope_leaf store original | None => None end end.

Theorem selected_scope_comes_from_the_original_top_level_roster : forall store top selected,
  select_top_scope store top = Some selected ->
  In (Params.original_handle selected) top /\ Params.is_optional selected = false.
Proof.
  intros store top selected H. unfold select_top_scope in H.
  destruct (find (is_multiple store) top) as [original|] eqn:Hmulti.
  - apply find_some in Hmulti. destruct Hmulti as [Hin Hkind].
    unfold is_multiple in Hkind. unfold scope_leaf in H.
    destruct (Params.source_param store original); try discriminate.
    injection H as <-. split; [exact Hin|reflexivity].
  - destruct (find (is_single store) top) as [original|] eqn:Hsingle; [|discriminate].
    apply find_some in Hsingle. destruct Hsingle as [Hin Hkind].
    unfold is_single in Hkind. unfold scope_leaf in H.
    destruct (Params.source_param store original); try discriminate.
    injection H as <-. split; [exact Hin|reflexivity].
Qed.

Lemma false_membership_has_no_filtered_occurrence : forall (X : Type) (predicate : X -> bool) values,
  existsb predicate values = false -> filter predicate values = [].
Proof.
  intros X predicate values. induction values as [|value rest IH]; simpl; [reflexivity|].
  destruct (predicate value); simpl; intros H; [discriminate|]. now apply IH.
Qed.

Lemma missing_completion_has_no_selected_parameter : forall walk scope leaves,
  filter (has_origin (Params.original_handle scope))
    (map leaf_slot (missing_leaves walk (Some scope) leaves)) = [].
Proof.
  intros walk scope leaves.
  assert (Forall (fun slot => has_origin (Params.original_handle scope) slot = false)
    (map leaf_slot (missing_leaves walk (Some scope) leaves))) as Hnone.
  {
    apply Forall_forall. intros slot Hin. apply in_map_iff in Hin.
    destruct Hin as [leaf [<- Hin]]. unfold missing_leaves in Hin.
    apply filter_In in Hin. destruct Hin as [_ Hkeep].
    apply andb_true_iff in Hkeep. destruct Hkeep as [Hselected _].
    apply negb_true_iff in Hselected. unfold is_selected in Hselected.
    unfold has_origin, leaf_slot. cbn.
    rewrite (Nat.eqb_sym (Params.original_handle scope) (Params.original_handle leaf)).
    exact Hselected.
  }
  induction Hnone; simpl; [reflexivity|]. rewrite H. exact IHHnone.
Qed.

Theorem selected_scope_occurs_once_after_the_complete_prefix : forall walk scope leaves,
  reached (Params.original_handle scope) walk = false ->
  filter (has_origin (Params.original_handle scope)) (complete_layout walk (Some scope) leaves) =
    [leaf_slot scope].
Proof.
  intros walk scope leaves H. unfold complete_layout. repeat rewrite filter_app.
  unfold reached in H. rewrite (false_membership_has_no_filtered_occurrence _ _ _ H).
  rewrite missing_completion_has_no_selected_parameter. simpl.
  unfold has_origin, leaf_slot. simpl. now rewrite Nat.eqb_refl.
Qed.

Theorem source_lookup_retains_original_parameter_and_declared_optionality : forall selected name leaves leaf,
  lookup_leaf selected name leaves = Some leaf ->
  In leaf leaves /\ is_selected selected leaf = false /\ leaf_name leaf = name.
Proof.
  intros selected name leaves leaf H. apply find_some in H.
  destruct H as [Hin H]. apply andb_true_iff in H. destruct H as [Hselected Hname].
  apply negb_true_iff in Hselected. apply Nat.eqb_eq in Hname. auto.
Qed.

Definition leaf_payload leaf := match Params.kind leaf with
| Params.LSimple _ name ty => Params.SSimple name ty
| Params.LGuardBody _ name => Params.SGuardBody name
| Params.LAbstraction _ binder body ty => Params.SAbstraction binder body ty
| Params.LMultiAbstraction _ binder body ty => Params.SMultiAbstraction binder body ty end.

Definition LeafFromStore store leaf :=
  Params.source_param store (Params.original_handle leaf) = leaf_payload leaf.

Lemma a_source_yield_retains_its_complete_payload : forall store work leaf rest observations,
  Params.source_step store work = Params.Yield leaf rest observations ->
  LeafFromStore store leaf.
Proof.
  intros store [|[original inherited] tail] leaf rest observations H; [discriminate|].
  unfold Params.source_step in H.
  destruct (Params.source_param store original) eqn:Hsource; try discriminate;
    inversion H; subst; unfold LeafFromStore; cbn; exact Hsource.
Qed.

Theorem actual_parameter_runs_retain_every_source_payload : forall store work leaves,
  A.ParameterRun (Params.source_step store) work leaves -> Forall (LeafFromStore store) leaves.
Proof.
  intros store work leaves Hrun. induction Hrun.
  - constructor.
  - exact IHHrun.
  - constructor; [eapply a_source_yield_retains_its_complete_payload; eauto|exact IHHrun].
Qed.

Lemma a_top_level_scope_survives_the_existing_finite_run : forall store work leaves,
  A.ParameterRun (Params.source_step store) work leaves -> forall original scope,
  In (original, false) work -> scope_leaf store original = Some scope -> In scope leaves.
Proof.
  intros store work leaves Hrun. induction Hrun; intros original scope Hin Hscope.
  - destruct work as [|[head flag] tail]; [contradiction|].
    unfold Params.source_step in H. destruct (Params.source_param store head); discriminate.
  - destruct work as [|[head flag] tail]; [discriminate|].
    unfold Params.source_step in H.
    destruct (Params.source_param store head) eqn:Hsource; try discriminate.
    injection H as <- <-. simpl in Hin. destruct Hin as [Heq|Hin].
    + injection Heq as Hhead Hflag. subst original flag.
      unfold scope_leaf in Hscope. rewrite Hsource in Hscope. discriminate.
    + eapply IHHrun; [apply in_or_app; right; exact Hin|exact Hscope].
  - destruct work as [|[head flag] tail]; [discriminate|].
    unfold Params.source_step in H.
    destruct (Params.source_param store head) eqn:Hsource; try discriminate;
      injection H as <- <- <-; simpl in Hin; destruct Hin as [Heq|Hin].
    all: try (right; eapply IHHrun; [exact Hin|exact Hscope]).
    all: injection Heq as Hhead Hflag; subst original flag;
      unfold scope_leaf in Hscope; rewrite Hsource in Hscope;
      try discriminate; injection Hscope as <-; now left.
Qed.

Lemma selected_scope_retains_its_exact_source_observation : forall store top scope,
  select_top_scope store top = Some scope ->
  scope_leaf store (Params.original_handle scope) = Some scope.
Proof.
  intros store top scope H. unfold select_top_scope in H.
  destruct (find (is_multiple store) top) as [original|] eqn:Hmulti.
  - unfold scope_leaf in H. destruct (Params.source_param store original) eqn:Hsource;
      try discriminate; injection H as <-; cbn; unfold scope_leaf; now rewrite Hsource.
  - destruct (find (is_single store) top) as [original|] eqn:Hsingle; [|discriminate].
    unfold scope_leaf in H. destruct (Params.source_param store original) eqn:Hsource;
      try discriminate; injection H as <-; cbn; unfold scope_leaf; now rewrite Hsource.
Qed.

Theorem the_selected_scope_belongs_to_the_same_source_roster : forall store root leaves,
  A.SourceParameters store root false leaves ->
  SelectedFromDeclarations leaves (select_top_scope store (Params.source_parameters store root)).
Proof.
  intros store root leaves Hrun.
  destruct (select_top_scope store (Params.source_parameters store root)) as [scope|] eqn:Hscope;
    [|exact I].
  pose proof (selected_scope_comes_from_the_original_top_level_roster _ _ _ Hscope) as [Hin _].
  unfold SelectedFromDeclarations.
  eapply a_top_level_scope_survives_the_existing_finite_run
    with (original := Params.original_handle scope); [exact Hrun| |].
  - unfold Params.source_initial, Params.tagged. apply in_map_iff.
    exists (Params.original_handle scope). split; [reflexivity|exact Hin].
  - exact (selected_scope_retains_its_exact_source_observation _ _ _ Hscope).
Qed.

Inductive WalkInsertion leaves selected : A.Slot -> Prop :=
| insert_parameter : forall name leaf,
    lookup_leaf selected name leaves = Some leaf -> WalkInsertion leaves selected (leaf_slot leaf)
| insert_token : forall name token optional,
    WalkInsertion leaves selected (A.slot name (A.TokenTextSlot token) optional)
| insert_guest : forall name open close kind optional,
    WalkInsertion leaves selected (A.slot name (A.GuestBodySlot open close kind) optional).

Definition ObservedWalk leaves selected walk := Forall (WalkInsertion leaves selected) walk.

Theorem exact_walk_insertions_derive_parameter_provenance : forall leaves selected walk,
  ObservedWalk leaves selected walk -> WalkFromDeclarations leaves walk.
Proof.
  intros leaves selected walk Hwalk slot original Hin Hsource.
  apply Forall_forall with (x := slot) in Hwalk; [|exact Hin].
  destruct Hwalk; simpl in Hsource; try discriminate.
  injection Hsource as <-.
  apply source_lookup_retains_original_parameter_and_declared_optionality in H.
  exists leaf. split; [tauto|]. split; reflexivity.
Qed.

Theorem exact_walk_insertions_exclude_the_selected_scope : forall leaves scope walk,
  ObservedWalk leaves (Some scope) walk -> reached (Params.original_handle scope) walk = false.
Proof.
  intros leaves scope walk Hwalk. induction Hwalk; [reflexivity|].
  unfold reached in *. simpl. rewrite IHHwalk. destruct H; try reflexivity.
  apply source_lookup_retains_original_parameter_and_declared_optionality in H.
  destruct H as [_ [Hselected _]]. unfold is_selected in Hselected.
  unfold has_origin, leaf_slot; cbn.
  rewrite (Nat.eqb_sym (Params.original_handle scope) (Params.original_handle leaf)), Hselected.
  reflexivity.
Qed.

Theorem source_bound_completion_derives_both_argument_associations : forall store root leaves walk,
  A.SourceParameters store root false leaves -> ConsistentDeclarations leaves ->
  ObservedWalk leaves (select_top_scope store (Params.source_parameters store root)) walk ->
  A.CompleteAssociations leaves
    (complete_layout walk (select_top_scope store (Params.source_parameters store root)) leaves).
Proof.
  intros store root leaves walk Hrun Hconsistent Hwalk.
  apply completed_layout_has_both_semantic_storage_associations; [exact Hconsistent| |].
  - eapply exact_walk_insertions_derive_parameter_provenance; exact Hwalk.
  - eapply the_selected_scope_belongs_to_the_same_source_roster; exact Hrun.
Qed.

Theorem source_bound_completion_appends_the_selected_scope_once : forall store root leaves walk scope,
  A.SourceParameters store root false leaves ->
  select_top_scope store (Params.source_parameters store root) = Some scope ->
  ObservedWalk leaves (Some scope) walk ->
  filter (has_origin (Params.original_handle scope)) (complete_layout walk (Some scope) leaves) =
    [leaf_slot scope].
Proof.
  intros. apply selected_scope_occurs_once_after_the_complete_prefix.
  eapply exact_walk_insertions_exclude_the_selected_scope; eauto.
Qed.

Inductive OpaqueKind := TokenText | GuestBody.
Record FieldInfo := field_info {
  field_category : nat;
  field_collection : bool;
  field_collection_kind : option nat;
  field_predicate : bool;
  field_optional : bool;
  field_opaque : option OpaqueKind
}.

Definition set_optional optional info := field_info (field_category info) (field_collection info)
  (field_collection_kind info) (field_predicate info) optional (field_opaque info).

Record Names := names {
  text_category : nat;
  guest_category : nat;
  guard_category : nat;
  unknown_category : nat;
  hash_map_kind : nat
}.

Definition plain_field category := field_info category false None false false None.
Definition token_field names := field_info (text_category names) false None false false (Some TokenText).
Definition guest_field names := field_info (guest_category names) false None false false (Some GuestBody).
Definition guard_field names := field_info (guard_category names) false None true false None.

Definition type_info names (is_ident : nat -> bool) extract_base (source_type : nat -> Types.SourceType) ty := match source_type ty with
| Types.Base category => if is_ident category then token_field names else plain_field category
| Types.Collection kind element => field_info (extract_base element) true (Some kind) false false None
| Types.MapType _ value => field_info (extract_base value) true (Some (hash_map_kind names)) false false None
| _ => plain_field (unknown_category names) end.

Inductive SlotInfo :=
| OrdinaryField (info : FieldInfo)
| ScopeField (multiple : bool) (type_handle : nat) (source_type : Types.SourceType) (optional : bool)
| UnflattenedOptional (children : nat) (optional : bool).

Definition slot_info names is_ident extract_base source_type store slot :=
  let optional := A.slot_optional slot in
  match A.slot_source slot with
  | A.TokenTextSlot _ => OrdinaryField (set_optional optional (token_field names))
  | A.GuestBodySlot _ _ _ => OrdinaryField (set_optional optional (guest_field names))
  | A.ParameterSlot original => match Params.source_param store original with
    | Params.SSimple _ ty => OrdinaryField (set_optional optional (type_info names is_ident extract_base source_type ty))
    | Params.SGuardBody _ => OrdinaryField (set_optional optional (guard_field names))
    | Params.SAbstraction _ _ ty => ScopeField false ty (source_type ty) optional
    | Params.SMultiAbstraction _ _ ty => ScopeField true ty (source_type ty) optional
    | Params.SOptional children => UnflattenedOptional children optional
    end
  end.

Definition project_slot names is_ident extract_base source_type store slot :=
  (slot, slot_info names is_ident extract_base source_type store slot).

Theorem complete_metadata_projection_retains_each_exact_slot :
  forall names is_ident extract_base source_type store slots index slot,
  nth_error slots index = Some slot ->
  nth_error (map (project_slot names is_ident extract_base source_type store) slots) index =
    Some (slot, slot_info names is_ident extract_base source_type store slot).
Proof. intros. now rewrite nth_error_map, H. Qed.

Theorem metadata_projection_cannot_reorder_or_deduplicate_sources :
  forall names is_ident extract_base source_type store slots,
  map fst (map (project_slot names is_ident extract_base source_type store) slots) = slots.
Proof. intros. induction slots; cbn [map project_slot fst]; congruence. Qed.

Theorem optionality_updates_preserve_all_other_field_flags : forall optional info,
  field_category (set_optional optional info) = field_category info /\
  field_collection (set_optional optional info) = field_collection info /\
  field_collection_kind (set_optional optional info) = field_collection_kind info /\
  field_predicate (set_optional optional info) = field_predicate info /\
  field_optional (set_optional optional info) = optional /\
  field_opaque (set_optional optional info) = field_opaque info.
Proof. intros; repeat split; reflexivity. Qed.

Theorem optional_scopes_retain_their_full_domain_and_body :
  forall names is_ident extract_base source_type store original binder body ty domain codomain slot_name,
  Params.source_param store original = Params.SAbstraction binder body ty ->
  source_type ty = Types.Arrow domain codomain ->
  slot_info names is_ident extract_base source_type store (A.slot slot_name (A.ParameterSlot original) true) =
    ScopeField false ty (Types.Arrow domain codomain) true.
Proof. intros. unfold slot_info; simpl. now rewrite H, H0. Qed.

Theorem optional_multiple_scopes_retain_both_flags :
  forall names is_ident extract_base source_type store original binder body ty domain codomain slot_name,
  Params.source_param store original = Params.SMultiAbstraction binder body ty ->
  source_type ty = Types.Arrow domain codomain ->
  slot_info names is_ident extract_base source_type store (A.slot slot_name (A.ParameterSlot original) true) =
    ScopeField true ty (Types.Arrow domain codomain) true.
Proof. intros. unfold slot_info; simpl. now rewrite H, H0. Qed.

Theorem scope_fields_cannot_be_represented_as_ordinary_optional_children : forall multiple ty shape optional info,
  ScopeField multiple ty shape optional <> OrdinaryField info.
Proof. intros; discriminate. Qed.

Theorem shared_projection_composes_with_existing_argument_association :
  forall names is_ident extract_base source_type store leaves slots metadata argument position,
  A.MetadataProjection (project_slot names is_ident extract_base source_type store) slots metadata ->
  A.ArgumentAssociation leaves slots argument position ->
  exists leaf slot, nth_error leaves argument = Some leaf /\
    nth_error metadata position = Some (slot, slot_info names is_ident extract_base source_type store slot) /\
    SlotMatches leaf slot.
Proof.
  intros names is_ident extract_base source_type store leaves slots metadata argument position Hmetadata
    [leaf [slot [Hleaf [Hslot [Horigin Hoptional]]]]].
  apply A.complete_metadata_projection_preserves_the_exact_projected_roster in Hmetadata.
  subst metadata. exists leaf, slot. split; [exact Hleaf|]. split.
  - apply complete_metadata_projection_retains_each_exact_slot. exact Hslot.
  - split; assumption.
Qed.

Theorem actual_leaf_metadata_cannot_retain_an_optional_group :
  forall names is_ident extract_base source_type store leaf children optional,
  LeafFromStore store leaf ->
  slot_info names is_ident extract_base source_type store (leaf_slot leaf) <>
    UnflattenedOptional children optional.
Proof.
  intros names is_ident extract_base source_type store leaf children optional Hsource.
  unfold slot_info, leaf_slot; cbn. unfold LeafFromStore in Hsource. rewrite Hsource.
  destruct leaf as [kind inherited]; destruct kind; discriminate.
Qed.

Theorem source_bound_completed_metadata_has_no_optional_groups :
  forall names is_ident extract_base source_type store root leaves walk slot children optional,
  A.SourceParameters store root false leaves ->
  ObservedWalk leaves (select_top_scope store (Params.source_parameters store root)) walk ->
  In slot (complete_layout walk (select_top_scope store (Params.source_parameters store root)) leaves) ->
  slot_info names is_ident extract_base source_type store slot <> UnflattenedOptional children optional.
Proof.
  intros names is_ident extract_base source_type store root leaves walk slot children optional Hrun Hwalk Hin.
  pose proof (actual_parameter_runs_retain_every_source_payload _ _ _ Hrun) as Hpayloads.
  destruct (A.slot_source slot) as [original|token|open close kind] eqn:Hsource.
  - destruct (completion_invents_no_parameter_origin leaves walk
      (select_top_scope store (Params.source_parameters store root)) slot original
      (exact_walk_insertions_derive_parameter_provenance _ _ _ Hwalk)
      (the_selected_scope_belongs_to_the_same_source_roster _ _ _ Hrun) Hin Hsource)
      as [leaf [Hleaf [Horiginal Hoptional]]].
    apply Forall_forall with (x := leaf) in Hpayloads; [|exact Hleaf].
    unfold slot_info. rewrite Hsource, Hoptional, <- Horiginal.
    unfold LeafFromStore in Hpayloads. rewrite Hpayloads.
    destruct leaf as [kind inherited]; destruct kind; discriminate.
  - unfold slot_info. rewrite Hsource. discriminate.
  - unfold slot_info. rewrite Hsource. discriminate.
Qed.

Theorem source_bound_completed_projection_joins_the_same_parameter_store :
  forall names is_ident extract_base source_type store root leaves walk argument position,
  A.SourceParameters store root false leaves -> ConsistentDeclarations leaves ->
  ObservedWalk leaves (select_top_scope store (Params.source_parameters store root)) walk ->
  let slots := complete_layout walk (select_top_scope store (Params.source_parameters store root)) leaves in
  A.ArgumentAssociation leaves slots argument position ->
  exists leaf slot,
    nth_error leaves argument = Some leaf /\ LeafFromStore store leaf /\
    nth_error (map (project_slot names is_ident extract_base source_type store) slots) position =
      Some (slot, slot_info names is_ident extract_base source_type store slot) /\
    SlotMatches leaf slot /\
    forall children optional, slot_info names is_ident extract_base source_type store slot <>
      UnflattenedOptional children optional.
Proof.
  intros names is_ident extract_base source_type store root leaves walk argument position
    Hrun Hconsistent Hwalk slots [leaf [slot [Hleaf [Hslot Hmatches]]]].
  exists leaf, slot. split; [exact Hleaf|]. split.
  - pose proof (actual_parameter_runs_retain_every_source_payload _ _ _ Hrun) as Hpayloads.
    apply Forall_forall with (x := leaf) in Hpayloads; [exact Hpayloads|].
    eapply nth_error_In; exact Hleaf.
  - split; [apply complete_metadata_projection_retains_each_exact_slot; exact Hslot|].
    split; [exact Hmatches|]. intros children optional.
    eapply source_bound_completed_metadata_has_no_optional_groups; [exact Hrun|exact Hwalk|].
    eapply nth_error_In; exact Hslot.
Qed.

Definition ordinary_collection info :=
  field_collection info && negb (field_optional info) && negb (field_predicate info) &&
    match field_opaque info with None => true | Some _ => false end.

Inductive VariantShape := Nullary | Regular | Collection | Binder | MultiBinder.

Definition legacy_shape fields trailing := match trailing with
| Some false => Binder | Some true => MultiBinder
| None => match fields with
  | [] => Nullary
  | [OrdinaryField info] => if ordinary_collection info then Collection else Regular
  | _ => Regular end end.

Definition LegacyPrefix fields := Forall
  (fun field => exists info, field = OrdinaryField info) fields.

Theorem a_scope_in_the_prefix_requires_the_typed_scope_carrier : forall fields multiple ty shape optional,
  In (ScopeField multiple ty shape optional) fields -> ~ LegacyPrefix fields.
Proof.
  intros fields multiple ty shape optional Hin Hlegacy.
  apply Forall_forall with (x := ScopeField multiple ty shape optional) in Hlegacy; [|exact Hin].
  destruct Hlegacy as [info H]. discriminate.
Qed.

Theorem optional_single_collections_remain_regular : forall category kind,
  legacy_shape [OrdinaryField (field_info category true (Some kind) false true None)] None = Regular.
Proof. reflexivity. Qed.

Theorem required_single_collections_keep_the_collection_shape : forall category kind,
  legacy_shape [OrdinaryField (field_info category true (Some kind) false false None)] None = Collection.
Proof. reflexivity. Qed.

Theorem captures_never_select_a_collection_shape : forall names optional,
  legacy_shape [OrdinaryField (set_optional optional (token_field names))] None = Regular /\
  legacy_shape [OrdinaryField (set_optional optional (guest_field names))] None = Regular.
Proof. intros; split; reflexivity. Qed.

Definition source_metadata names is_ident extract_base source slots :=
  map (project_slot names is_ident extract_base (Types.types source) (Types.terms source)) slots.

Corollary joined_source_projection_retains_parameter_and_type_identity :
  forall names is_ident extract_base source root leaves walk argument position,
  A.SourceParameters (Types.terms source) root false leaves -> ConsistentDeclarations leaves ->
  ObservedWalk leaves (select_top_scope (Types.terms source)
    (Params.source_parameters (Types.terms source) root)) walk ->
  let slots := complete_layout walk (select_top_scope (Types.terms source)
    (Params.source_parameters (Types.terms source) root)) leaves in
  A.ArgumentAssociation leaves slots argument position ->
  exists leaf slot,
    nth_error leaves argument = Some leaf /\ LeafFromStore (Types.terms source) leaf /\
    nth_error (source_metadata names is_ident extract_base source slots) position =
      Some (slot, slot_info names is_ident extract_base (Types.types source) (Types.terms source) slot) /\
    SlotMatches leaf slot /\
    forall children optional,
      slot_info names is_ident extract_base (Types.types source) (Types.terms source) slot <>
        UnflattenedOptional children optional.
Proof. intros. eapply source_bound_completed_projection_joins_the_same_parameter_store; eauto. Qed.

Definition FieldObservation := (A.Slot * SlotInfo)%type.

Record VariantObservation := variant_observation {
  variant_shape : VariantShape;
  variant_prefix : list FieldObservation;
  variant_trailing : option FieldObservation
}.

Definition ordinary_variant metadata :=
  variant_observation (legacy_shape (map snd metadata) None) metadata None.

Definition classify_metadata selected metadata :=
  match selected, rev metadata with
  | Some scope, ((slot, ScopeField multiple ty (Types.Arrow domain codomain) false) as field) :: rest =>
    if has_origin (Params.original_handle scope) slot
    then variant_observation (if multiple then MultiBinder else Binder) (rev rest) (Some field)
    else ordinary_variant metadata
  | _, _ => ordinary_variant metadata
  end.

Definition reconstructed_metadata observation := variant_prefix observation ++
  match variant_trailing observation with None => [] | Some field => [field] end.

Theorem classification_retains_the_complete_original_metadata : forall selected metadata,
  reconstructed_metadata (classify_metadata selected metadata) = metadata.
Proof.
  intros selected metadata. unfold classify_metadata.
  destruct selected as [scope|]; [|unfold reconstructed_metadata, ordinary_variant; cbn; apply app_nil_r].
  destruct (rev metadata) as [|[slot info] rest] eqn:Hrev;
    [unfold reconstructed_metadata, ordinary_variant; cbn; apply app_nil_r|].
  destruct info as [info|multiple ty shape optional|children optional];
    try (unfold reconstructed_metadata, ordinary_variant; cbn; apply app_nil_r).
  destruct shape; try (unfold reconstructed_metadata, ordinary_variant; cbn; apply app_nil_r).
  destruct optional; [unfold reconstructed_metadata, ordinary_variant; cbn; apply app_nil_r|].
  destruct (has_origin (Params.original_handle scope) slot);
    [|unfold reconstructed_metadata, ordinary_variant; cbn; apply app_nil_r].
  apply (f_equal (@rev FieldObservation)) in Hrev.
  rewrite rev_involutive in Hrev. symmetry. exact Hrev.
Qed.

Theorem only_the_exact_required_arrow_scope_can_supply_the_trailing_field :
  forall selected metadata field,
  variant_trailing (classify_metadata selected metadata) = Some field ->
  exists scope slot multiple ty domain codomain prefix,
    selected = Some scope /\ field = (slot, ScopeField multiple ty (Types.Arrow domain codomain) false) /\
    A.slot_source slot = A.ParameterSlot (Params.original_handle scope) /\
    metadata = prefix ++ [field] /\
    variant_shape (classify_metadata selected metadata) = (if multiple then MultiBinder else Binder).
Proof.
  intros selected metadata field H.
  unfold classify_metadata in H. destruct selected as [scope|]; [|discriminate].
  destruct (rev metadata) as [|[slot info] rest] eqn:Hrev; [discriminate|].
  destruct info as [info|multiple ty shape optional|children optional]; try discriminate.
  destruct shape; try discriminate. destruct optional; try discriminate.
  destruct (has_origin (Params.original_handle scope) slot) eqn:Horigin; [|discriminate].
  injection H as <-. exists scope, slot, multiple, ty, domain, codomain, (rev rest).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - unfold has_origin in Horigin. destruct (A.slot_source slot) as [original|token|open close kind] eqn:Hslot;
      try discriminate. apply Nat.eqb_eq in Horigin. now subst original.
  - split.
    + apply (f_equal (@rev FieldObservation)) in Hrev. now rewrite rev_involutive in Hrev.
    + unfold classify_metadata. now rewrite Hrev, Horigin.
Qed.

Theorem a_selected_trailing_arrow_scope_preserves_every_prefix_field :
  forall scope prefix slot multiple ty domain codomain,
  A.slot_source slot = A.ParameterSlot (Params.original_handle scope) ->
  classify_metadata (Some scope) (prefix ++ [(slot, ScopeField multiple ty (Types.Arrow domain codomain) false)]) =
    variant_observation (if multiple then MultiBinder else Binder) prefix
      (Some (slot, ScopeField multiple ty (Types.Arrow domain codomain) false)).
Proof.
  intros scope prefix slot multiple ty domain codomain Hsource.
  unfold classify_metadata. rewrite rev_app_distr. cbn.
  unfold has_origin. rewrite Hsource, Nat.eqb_refl, rev_involutive. reflexivity.
Qed.

Theorem no_selected_scope_retains_all_fields_in_the_ordinary_variant : forall metadata,
  classify_metadata None metadata = ordinary_variant metadata.
Proof. reflexivity. Qed.

Theorem declaration_order_remains_exact_through_classification :
  forall names is_ident extract_base source walk selected leaves,
  reconstructed_metadata (classify_metadata selected
    (source_metadata names is_ident extract_base source (produced_layout false walk selected leaves))) =
    source_metadata names is_ident extract_base source (map leaf_slot leaves).
Proof. intros. apply classification_retains_the_complete_original_metadata. Qed.

Lemma source_scope_metadata_recovers_its_original_kind_and_type :
  forall names is_ident extract_base source slot original multiple ty domain codomain,
  A.slot_source slot = A.ParameterSlot original ->
  slot_info names is_ident extract_base (Types.types source) (Types.terms source) slot =
    ScopeField multiple ty (Types.Arrow domain codomain) false ->
  exists binder body,
    Params.source_param (Types.terms source) original =
      (if multiple then Params.SMultiAbstraction binder body ty else Params.SAbstraction binder body ty) /\
    Types.types source ty = Types.Arrow domain codomain /\ A.slot_optional slot = false.
Proof.
  intros names is_ident extract_base source slot original multiple ty domain codomain Hsource Hinfo.
  unfold slot_info in Hinfo. rewrite Hsource in Hinfo.
  destruct (Params.source_param (Types.terms source) original)
    as [name paramty|name|binder body paramty|binder body paramty|children] eqn:Hparam;
    try discriminate;
    injection Hinfo as Hmultiple Hty Hshape Hoptional; subst multiple ty;
    exists binder, body; repeat split; assumption.
Qed.

Corollary classified_source_binders_use_the_same_parameter_and_arrow_observations :
  forall names is_ident extract_base source root has_pattern leaves walk field,
  let selected := select_top_scope (Types.terms source) (Params.source_parameters (Types.terms source) root) in
  let slots := produced_layout has_pattern walk selected leaves in
  let metadata := source_metadata names is_ident extract_base source slots in
  variant_trailing (classify_metadata selected metadata) = Some field ->
  exists scope slot multiple ty domain codomain binder body prefix,
    selected = Some scope /\ field = (slot, ScopeField multiple ty (Types.Arrow domain codomain) false) /\
    A.slot_source slot = A.ParameterSlot (Params.original_handle scope) /\
    Params.source_param (Types.terms source) (Params.original_handle scope) =
      (if multiple then Params.SMultiAbstraction binder body ty else Params.SAbstraction binder body ty) /\
    Types.types source ty = Types.Arrow domain codomain /\ A.slot_optional slot = false /\
    metadata = prefix ++ [field].
Proof.
  intros names is_ident extract_base source root has_pattern leaves walk field selected slots metadata H.
  destruct (only_the_exact_required_arrow_scope_can_supply_the_trailing_field _ _ _ H)
    as [scope [slot [multiple [ty [domain [codomain [prefix [Hselected [Hfield [Hslot [Hmetadata Hshape]]]]]]]]]]].
  assert (In field metadata) as Hin by (rewrite Hmetadata; apply in_or_app; right; now left).
  unfold metadata, source_metadata in Hin. apply in_map_iff in Hin.
  destruct Hin as [observed [Hobserved Hin]]. rewrite Hfield in Hobserved.
  unfold project_slot in Hobserved. injection Hobserved as Hobserved Hinfo. subst observed.
  destruct (source_scope_metadata_recovers_its_original_kind_and_type _ _ _ _ _ _ _ _ _ _ Hslot Hinfo)
    as [binder [body [Hparam [Htype Hoptional]]]].
  exists scope, slot, multiple, ty, domain, codomain, binder, body, prefix.
  repeat split; assumption.
Qed.

Theorem shared_metadata_is_compatible_with_an_already_identical_roster :
  forall names is_ident extract_base source_type store old observed,
  old = observed ->
  map (project_slot names is_ident extract_base source_type store) old =
    map (project_slot names is_ident extract_base source_type store) observed.
Proof. intros. now subst old. Qed.

Definition first_leaf := Params.Build_Leaf (Params.LSimple 10 100 20) false.
Definition second_leaf := Params.Build_Leaf (Params.LSimple 11 101 30) false.
Definition optional_scope_leaf := Params.Build_Leaf (Params.LAbstraction 12 200 201 40) true.
Definition optional_multi_leaf := Params.Build_Leaf (Params.LMultiAbstraction 13 300 301 50) true.
Definition trailing_scope_leaf := Params.Build_Leaf (Params.LAbstraction 14 400 401 40) false.

Example corrected_fallback_retains_an_omitted_optional_scope :
  complete_layout [] None [optional_scope_leaf] = [leaf_slot optional_scope_leaf].
Proof. reflexivity. Qed.

Example an_optional_multiple_scope_does_not_become_the_selected_scope :
  complete_layout [] (Some trailing_scope_leaf) [optional_multi_leaf; trailing_scope_leaf] =
    [leaf_slot optional_multi_leaf; leaf_slot trailing_scope_leaf].
Proof. reflexivity. Qed.

Example repeated_surface_occurrences_survive_without_extra_fallback_copies :
  complete_layout [leaf_slot second_leaf; leaf_slot first_leaf; leaf_slot second_leaf]
    None [first_leaf; second_leaf] =
    [leaf_slot second_leaf; leaf_slot first_leaf; leaf_slot second_leaf].
Proof. reflexivity. Qed.

Example a_capture_with_the_same_spelling_does_not_remove_a_parameter :
  complete_layout [A.slot 100 (A.TokenTextSlot 8) false] None [first_leaf] =
    [A.slot 100 (A.TokenTextSlot 8) false; leaf_slot first_leaf].
Proof. reflexivity. Qed.

Example reordered_parameters_keep_distinct_identity_even_with_equal_metadata :
  forall names is_ident extract_base source_type store,
  project_slot names is_ident extract_base source_type store (leaf_slot first_leaf) <>
    project_slot names is_ident extract_base source_type store (leaf_slot second_leaf).
Proof. intros names is_ident extract_base source_type store H. discriminate H. Qed.

Example non_selected_scope_parameters_remain_before_the_selected_scope :
  complete_layout [] (Some trailing_scope_leaf)
    [optional_scope_leaf; optional_multi_leaf; trailing_scope_leaf] =
    [leaf_slot optional_scope_leaf; leaf_slot optional_multi_leaf; leaf_slot trailing_scope_leaf].
Proof. reflexivity. Qed.

Example the_old_scope_omission_cannot_satisfy_complete_associations :
  ~ A.CompleteAssociations [optional_scope_leaf] [].
Proof.
  intros [H _]. destruct (H 0 optional_scope_leaf eq_refl) as [position [leaf [slot [Hleaf [Hslot _]]]]].
  destruct position; discriminate.
Qed.

Definition optional_scope_store : Params.SourceStore := Params.Build_SourceStore
  (fun sequence => match sequence with 0 => [10; 90; 14] | 1 => [14; 10] | 91 => [12; 13] | _ => [] end)
  (fun original => match original with
    | 10 => Params.SSimple 100 20
    | 12 => Params.SAbstraction 200 201 40
    | 13 => Params.SMultiAbstraction 300 301 50
    | 14 => Params.SAbstraction 400 401 40
    | 90 => Params.SOptional 91
    | _ => Params.SSimple 0 0 end).

Definition optional_scope_roster :=
  [first_leaf; optional_scope_leaf; optional_multi_leaf; trailing_scope_leaf].

Example the_actual_reader_yields_optional_scopes_from_the_same_source :
  A.SourceParameters optional_scope_store 0 false optional_scope_roster.
Proof.
  eapply A.parameters_yield; [reflexivity|].
  eapply A.parameters_continue; [reflexivity|].
  eapply A.parameters_yield; [reflexivity|].
  eapply A.parameters_yield; [reflexivity|].
  eapply A.parameters_yield; [reflexivity|]. constructor. reflexivity.
Qed.

Example source_selection_does_not_promote_an_optional_multiple_scope :
  select_top_scope optional_scope_store (Params.source_parameters optional_scope_store 0) =
    Some trailing_scope_leaf.
Proof. reflexivity. Qed.

Example observed_optional_scope_body_keeps_its_declared_value :
  ObservedWalk optional_scope_roster (Some trailing_scope_leaf)
    [leaf_slot optional_multi_leaf; A.slot 100 (A.TokenTextSlot 8) false].
Proof.
  constructor; [eapply insert_parameter with (name := 301); reflexivity|].
  constructor; [constructor|constructor].
Qed.

Example the_same_source_supplies_reader_completion_and_exact_scope_metadata :
  forall names is_ident extract_base source_type,
  let selected := select_top_scope optional_scope_store (Params.source_parameters optional_scope_store 0) in
  let walk := [leaf_slot optional_multi_leaf; A.slot 100 (A.TokenTextSlot 8) false] in
  let slots := complete_layout walk selected optional_scope_roster in
  A.SourceParameters optional_scope_store 0 false optional_scope_roster /\
  slots = [leaf_slot optional_multi_leaf; A.slot 100 (A.TokenTextSlot 8) false;
    leaf_slot first_leaf; leaf_slot optional_scope_leaf; leaf_slot trailing_scope_leaf] /\
  nth_error (map (project_slot names is_ident extract_base source_type optional_scope_store) slots) 0 =
    Some (leaf_slot optional_multi_leaf, ScopeField true 50 (source_type 50) true) /\
  nth_error (map (project_slot names is_ident extract_base source_type optional_scope_store) slots) 3 =
    Some (leaf_slot optional_scope_leaf, ScopeField false 40 (source_type 40) true) /\
  nth_error (map (project_slot names is_ident extract_base source_type optional_scope_store) slots) 4 =
    Some (leaf_slot trailing_scope_leaf, ScopeField false 40 (source_type 40) false).
Proof.
  intros. split; [exact the_actual_reader_yields_optional_scopes_from_the_same_source|].
  repeat split; reflexivity.
Qed.

Theorem an_abstraction_leaf_cannot_claim_a_simple_or_optional_source :
  forall store original binder body ty optional name value_type children,
  Params.source_param store original = Params.SSimple name value_type \/
    Params.source_param store original = Params.SOptional children ->
  ~ LeafFromStore store (Params.Build_Leaf (Params.LAbstraction original binder body ty) optional).
Proof.
  intros store original binder body ty optional name value_type children Hkind Hleaf.
  unfold LeafFromStore in Hleaf. cbn in Hleaf. destruct Hkind; congruence.
Qed.

Example a_nonfinal_scope_keeps_no_pattern_declaration_order :
  forall names is_ident extract_base source_type,
  let selected := select_top_scope optional_scope_store (Params.source_parameters optional_scope_store 1) in
  let slots := produced_layout false [] selected [trailing_scope_leaf; first_leaf] in
  let metadata := map (project_slot names is_ident extract_base source_type optional_scope_store) slots in
  A.SourceParameters optional_scope_store 1 false [trailing_scope_leaf; first_leaf] /\
  slots = [leaf_slot trailing_scope_leaf; leaf_slot first_leaf] /\
  classify_metadata selected metadata = variant_observation Regular metadata None.
Proof.
  intros. split.
  - eapply A.parameters_yield; [reflexivity|].
    eapply A.parameters_yield; [reflexivity|]. constructor. reflexivity.
  - split; reflexivity.
Qed.

Example a_non_arrow_scope_does_not_supply_a_legacy_binder : forall scope slot ty category,
  classify_metadata (Some scope) [(slot, ScopeField false ty (Types.Base category) false)] =
    variant_observation Regular [(slot, ScopeField false ty (Types.Base category) false)] None.
Proof. reflexivity. Qed.

End RewriteVariantFieldLayout.
