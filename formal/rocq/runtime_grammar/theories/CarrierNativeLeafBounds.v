From Stdlib Require Import Lists.List Strings.Ascii NArith Arith.PeanoNat Bool.Bool Lia.
From RuntimeGrammar Require Import KernelOperatorMaterialization.
Import ListNotations.

Module CarrierNativeLeafBounds.
Module K := KernelOperatorMaterialization.KernelOperatorMaterialization.

Fixpoint ordered_frame (bytes : list ascii) : list ascii :=
  match bytes with
  | [] => [ascii_of_nat 0]
  | byte :: rest => ascii_of_nat 1 :: byte :: ordered_frame rest
  end.

Definition leaf_key domain operator :=
  ordered_frame (K.machine_bytes domain operator) ++ repeat (ascii_of_nat 0) 8.

Definition retarget (sort : N) operator :=
  match operator with
  | K.Constructor id => K.Constructor id
  | K.Text _ bytes => K.Text sort bytes
  | K.Integer _ value => K.Integer sort value
  | K.Boolean _ value => K.Boolean sort value
  end.

Lemma ordered_frame_length : forall bytes,
  length (ordered_frame bytes) = 2 * length bytes + 1.
Proof. induction bytes; cbn; lia. Qed.

Lemma retarget_preserves_inner_size : forall sort operator,
  K.inner_size (retarget sort operator) = K.inner_size operator.
Proof. intros sort []; reflexivity. Qed.

Theorem retarget_preserves_framed_size : forall domain sort operator,
  K.framed_size domain (retarget sort operator) = K.framed_size domain operator.
Proof. intros. unfold K.framed_size. now rewrite retarget_preserves_inner_size. Qed.

Theorem leaf_key_length_matches_existing_framing : forall domain operator,
  length (leaf_key domain operator) = 2 * K.framed_size domain operator + 9.
Proof.
  intros. unfold leaf_key. rewrite length_app, ordered_frame_length, repeat_length.
  rewrite K.framed_observer_counts_the_discriminant_frame. lia.
Qed.

Theorem retarget_preserves_leaf_key_length : forall domain sort operator,
  length (leaf_key domain (retarget sort operator)) = length (leaf_key domain operator).
Proof.
  intros. rewrite !leaf_key_length_matches_existing_framing.
  now rewrite retarget_preserves_framed_size.
Qed.

Definition leaf_key_preflight term_limit output_limit source_length :=
  if Nat.leb source_length term_limit && Nat.leb source_length output_limit
  then Some source_length else None.

Theorem preflight_exact : forall term_limit output_limit source_length accepted,
  leaf_key_preflight term_limit output_limit source_length = Some accepted <->
  accepted = source_length /\ source_length <= term_limit /\ source_length <= output_limit.
Proof.
  intros. unfold leaf_key_preflight.
  destruct (Nat.leb source_length term_limit && Nat.leb source_length output_limit) eqn:Limits.
  - apply andb_true_iff in Limits as [Term Output].
    apply Nat.leb_le in Term, Output. split.
    + intros Same. injection Same as Same. subst accepted. repeat split; assumption || reflexivity.
    + intros [Same _]. now subst accepted.
  - split; [discriminate|]. intros [_ [Term Output]].
    apply Nat.leb_le in Term, Output. rewrite Term, Output in Limits. discriminate.
Qed.

Theorem successful_preflight_bounds_actual_target_key :
  forall domain sort operator term_limit output_limit accepted,
  leaf_key_preflight term_limit output_limit (length (leaf_key domain operator)) =
    Some accepted ->
  length (leaf_key domain (retarget sort operator)) = accepted /\
  length (leaf_key domain (retarget sort operator)) <= term_limit /\
  length (leaf_key domain (retarget sort operator)) <= output_limit.
Proof.
  intros domain sort operator term_limit output_limit accepted Preflight.
  apply preflight_exact in Preflight as [Equal [Term Output]].
  rewrite retarget_preserves_leaf_key_length. auto.
Qed.

Theorem admitted_leaf_frame_and_text_fit_key_bound :
  forall domain operator bound,
  length (leaf_key domain operator) <= bound ->
  K.framed_size domain operator <= bound /\
  match operator with K.Text _ bytes => length bytes <= bound | _ => True end.
Proof.
  intros domain operator bound Bound.
  rewrite leaf_key_length_matches_existing_framing in Bound.
  split; [lia|]. destruct operator; cbn; try exact I.
  unfold K.framed_size, K.inner_size in Bound. lia.
Qed.

End CarrierNativeLeafBounds.
