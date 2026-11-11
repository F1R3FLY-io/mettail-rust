From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import RewriteVariantFieldLayout.
Import ListNotations.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module P := RewriteConstructorArguments.Params.

Module RewriteFieldProvenance.

Fixpoint locate (original : nat) (leaves : list P.Leaf) : option (nat * P.Leaf) :=
  match leaves with
  | [] => None
  | leaf :: rest =>
    if Nat.eqb original (P.original_handle leaf) then Some (0, leaf)
    else match locate original rest with
      | None => None | Some (index, found) => Some (S index, found) end
  end.

Theorem locate_retains_the_original_leaf : forall leaves original index leaf,
  locate original leaves = Some (index, leaf) ->
  nth_error leaves index = Some leaf /\ P.original_handle leaf = original.
Proof.
  induction leaves as [|head rest IH]; intros original index leaf H; simpl in H; try discriminate.
  destruct (Nat.eqb original (P.original_handle head)) eqn:Heq.
  - inversion H; subst. split; [reflexivity|]. symmetry. now apply Nat.eqb_eq.
  - destruct (locate original rest) as [[position found]|] eqn:Hfind; try discriminate.
    inversion H; subst. specialize (IH original position leaf Hfind). exact IH.
Qed.

Definition attach leaves slot := match A.slot_source slot with
  | A.ParameterSlot original => match locate original leaves with
    | Some (index, leaf) =>
      if Bool.eqb (A.slot_optional slot) (P.is_optional leaf)
      then Some (index, leaf) else None
    | None => None end
  | _ => None end.

Theorem attached_parameter_has_exact_identity_and_optionality :
  forall leaves slot index leaf,
  attach leaves slot = Some (index, leaf) ->
  nth_error leaves index = Some leaf /\
  A.slot_source slot = A.ParameterSlot (P.original_handle leaf) /\
  A.slot_optional slot = P.is_optional leaf.
Proof.
  intros leaves slot index leaf H. unfold attach in H.
  destruct (A.slot_source slot) as [original|token|open close kind] eqn:Hsource; try discriminate.
  destruct (locate original leaves) as [[position found]|] eqn:Hfind; try discriminate.
  destruct (Bool.eqb (A.slot_optional slot) (P.is_optional found)) eqn:Hoptional; try discriminate.
  inversion H; subst. apply locate_retains_the_original_leaf in Hfind.
  destruct Hfind as [Hnth Hhandle]. split; [exact Hnth|]. split.
  - now rewrite Hhandle.
  - now apply Bool.eqb_true_iff.
Qed.

Theorem attached_field_uses_the_existing_argument_association :
  forall leaves slots position slot argument leaf,
  nth_error slots position = Some slot -> attach leaves slot = Some (argument, leaf) ->
  A.ArgumentAssociation leaves slots argument position.
Proof.
  intros leaves slots position slot argument leaf Hslot Hattach.
  apply attached_parameter_has_exact_identity_and_optionality in Hattach.
  exists leaf, slot. tauto.
Qed.

Theorem captures_cannot_acquire_parameter_ordinals : forall leaves slot,
  (forall original, A.slot_source slot <> A.ParameterSlot original) -> attach leaves slot = None.
Proof.
  intros leaves slot H. unfold attach.
  destruct (A.slot_source slot) eqn:Hsource; try reflexivity.
  exfalso. eapply H. reflexivity.
Qed.

Section ExistingProducer.
Context {Physical : Type}.
Definition annotate leaves (field : Physical * A.Slot) :=
  (fst field, (snd field, attach leaves (snd field))).

Theorem annotations_preserve_the_actual_physical_roster : forall leaves fields,
  map fst (map (annotate leaves) fields) = map fst fields.
Proof. intros. induction fields as [|[physical slot] rest IH]; simpl; congruence. Qed.

Theorem field_selection_preserves_source_and_storage_position : forall leaves fields position physical slot,
  nth_error fields position = Some (physical, slot) ->
  nth_error (map (annotate leaves) fields) position =
    Some (physical, (slot, attach leaves slot)).
Proof. intros. now rewrite nth_error_map, H. Qed.

Definition annotate_variant leaves fields scope :=
  (map (annotate leaves) fields, option_map (annotate leaves) scope).

Theorem selected_scope_remains_separate_from_prefix_fields : forall leaves fields physical scope,
  snd (annotate_variant leaves fields (Some (physical, scope))) =
    Some (physical, (scope, attach leaves scope)) /\
  fst (annotate_variant leaves fields (Some (physical, scope))) = map (annotate leaves) fields.
Proof. intros. split; reflexivity. Qed.
End ExistingProducer.

End RewriteFieldProvenance.
