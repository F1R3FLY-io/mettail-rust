From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import RewriteVariantFieldLayout.
Import ListNotations.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module P := RewriteConstructorArguments.Params.
Module L := RewriteVariantFieldLayout.RewriteVariantFieldLayout.

Module RewriteFieldLayoutCompletion.

Definition trailing_step selected (trailing : option A.Slot) leaf :=
  if L.is_selected selected leaf then Some (L.leaf_slot leaf) else trailing.

Definition completion_step frozen selected
    (state : list A.Slot * option A.Slot) leaf :=
  if L.is_selected selected leaf then (fst state, Some (L.leaf_slot leaf))
  else if L.reached (P.original_handle leaf) frozen then state
  else (fst state ++ [L.leaf_slot leaf], snd state).

Definition publish (state : list A.Slot * option A.Slot) :=
  fst state ++ match snd state with Some slot => [slot] | None => [] end.

Definition complete frozen selected leaves :=
  publish (fold_left (completion_step frozen selected) leaves (frozen, None)).

Theorem concrete_completion_preserves_prefix_and_last_selection :
  forall leaves frozen selected slots trailing,
  fold_left (completion_step frozen selected) leaves (slots, trailing) =
  (slots ++ map L.leaf_slot (L.missing_leaves frozen selected leaves),
   fold_left (trailing_step selected) leaves trailing).
Proof.
  induction leaves as [|leaf rest IH]; intros frozen selected slots trailing.
  - cbn [fold_left L.missing_leaves filter map]. now rewrite app_nil_r.
  - change (
      fold_left (completion_step frozen selected) rest
        (if L.is_selected selected leaf then (slots, Some (L.leaf_slot leaf))
         else if L.reached (P.original_handle leaf) frozen then (slots, trailing)
         else (slots ++ [L.leaf_slot leaf], trailing)) =
      (slots ++ map L.leaf_slot
        (if negb (L.is_selected selected leaf) &&
             negb (L.reached (P.original_handle leaf) frozen)
         then leaf :: L.missing_leaves frozen selected rest
         else L.missing_leaves frozen selected rest),
       fold_left (trailing_step selected) rest
         (if L.is_selected selected leaf then Some (L.leaf_slot leaf) else trailing))).
    destruct (L.is_selected selected leaf) eqn:Hselected.
    + cbn [negb andb]. apply IH.
    + destruct (L.reached (P.original_handle leaf) frozen) eqn:Hreached.
      * cbn [negb andb]. apply IH.
      * cbn [negb andb map]. rewrite IH. now rewrite <- app_assoc.
Qed.

Lemma matching_source_slots_are_equal :
  forall store leaves scope leaf,
  Forall (L.LeafFromStore store) leaves ->
  L.ConsistentDeclarations leaves ->
  In scope leaves -> In leaf leaves ->
  L.is_selected (Some scope) leaf = true ->
  L.leaf_slot leaf = L.leaf_slot scope.
Proof.
  intros store leaves scope leaf Hsource Hconsistent Hscope Hleaf Hselected.
  unfold L.is_selected in Hselected. apply Nat.eqb_eq in Hselected.
  pose proof (Hconsistent leaf scope Hleaf Hscope Hselected) as Hoptional.
  apply Forall_forall with (x := leaf) in Hsource as Hfirst; [|exact Hleaf].
  apply Forall_forall with (x := scope) in Hsource as Hsecond; [|exact Hscope].
  unfold L.LeafFromStore in Hfirst, Hsecond.
  rewrite Hselected in Hfirst. rewrite Hsecond in Hfirst.
  unfold L.leaf_slot. rewrite Hselected, Hoptional.
  assert (Hname : L.leaf_name leaf = L.leaf_name scope).
  { destruct leaf as [lk lo], scope as [sk so].
    destruct lk; destruct sk; cbn [L.leaf_payload P.kind] in Hfirst;
      inversion Hfirst; reflexivity. }
  now rewrite Hname.
Qed.

Lemma last_selected_slot_is_stable :
  forall leaves selected expected trailing,
  (forall leaf, In leaf leaves -> L.is_selected selected leaf = true ->
    L.leaf_slot leaf = expected) ->
  (trailing = Some expected \/
    exists leaf, In leaf leaves /\ L.is_selected selected leaf = true) ->
  fold_left (trailing_step selected) leaves trailing = Some expected.
Proof.
  induction leaves as [|leaf rest IH]; intros selected expected trailing Hsame Hpresent.
  - cbn in *. destruct Hpresent as [H|[candidate [H _]]]; [exact H|contradiction].
  - cbn [fold_left]. unfold trailing_step at 2.
    destruct (L.is_selected selected leaf) eqn:Hselected.
    + rewrite (Hsame leaf (or_introl eq_refl) Hselected).
      apply IH.
      * intros candidate Hin Hmatch. apply Hsame; [now right|exact Hmatch].
      * now left.
    + apply IH.
      * intros candidate Hin Hmatch. apply Hsame; [now right|exact Hmatch].
      * destruct Hpresent as [H|[candidate [[Heq|Hin] Hmatch]]].
        -- now left.
        -- subst candidate. rewrite Hselected in Hmatch. discriminate.
        -- right. exists candidate. auto.
Qed.

Lemma absent_selection_keeps_trailing :
  forall leaves trailing, fold_left (trailing_step None) leaves trailing = trailing.
Proof.
  induction leaves; intros trailing; cbn [fold_left trailing_step L.is_selected]; auto.
Qed.

Theorem source_completion_is_existing_produced_layout :
  forall store root leaves frozen,
  A.SourceParameters store root false leaves ->
  L.ConsistentDeclarations leaves ->
  complete frozen (L.select_top_scope store (P.source_parameters store root)) leaves =
  L.produced_layout true frozen
    (L.select_top_scope store (P.source_parameters store root)) leaves.
Proof.
  intros store root leaves frozen Hrun Hconsistent.
  pose proof (L.the_selected_scope_belongs_to_the_same_source_roster
    store root leaves Hrun) as Hselected.
  pose proof (L.actual_parameter_runs_retain_every_source_payload
    store (P.source_initial store root false) leaves Hrun) as Hsource.
  unfold complete. rewrite concrete_completion_preserves_prefix_and_last_selection.
  unfold publish, L.produced_layout, L.complete_layout. cbn [fst snd].
  destruct (L.select_top_scope store (P.source_parameters store root)) as [scope|] eqn:Hscope.
  - cbn [L.SelectedFromDeclarations] in Hselected.
    rewrite (last_selected_slot_is_stable leaves (Some scope) (L.leaf_slot scope) None).
    + now rewrite app_assoc.
    + intros leaf Hin Hmatch.
      eapply matching_source_slots_are_equal; eauto.
    + right. exists scope. split; [exact Hselected|].
      unfold L.is_selected. apply Nat.eqb_refl.
  - rewrite absent_selection_keeps_trailing. repeat rewrite app_nil_r. reflexivity.
Qed.

Example inconsistent_optional_occurrences_retain_the_last_scope :
  let scope := P.Build_Leaf (P.LAbstraction 1 0 7 9) false in
  let repeated := P.Build_Leaf (P.LAbstraction 1 0 7 9) true in
  complete [] (Some scope) [scope; repeated] = [L.leaf_slot repeated] /\
  L.produced_layout true [] (Some scope) [scope; repeated] = [L.leaf_slot scope] /\
  complete [] (Some scope) [scope; repeated] <>
    L.produced_layout true [] (Some scope) [scope; repeated].
Proof. cbn. repeat split; try reflexivity; discriminate. Qed.

End RewriteFieldLayoutCompletion.
