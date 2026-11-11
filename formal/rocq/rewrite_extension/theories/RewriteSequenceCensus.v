From Stdlib Require Import List PeanoNat.
From IntegratedRewrite Require Import RewriteProducerBinding.
Import ListNotations.
Module B := RewriteProducerBinding.RewriteProducerBinding.

Module RewriteSequenceCensus.
Definition insert category census :=
  if in_dec Nat.eq_dec category census then census else census ++ [category].
Fixpoint scan census observations := match observations with
  | [] => census | category :: rest => scan (insert category census) rest end.

Lemma insert_membership : forall category census query,
  In query (insert category census) <-> In query census \/ query = category.
Proof.
  intros. unfold insert. destruct (in_dec Nat.eq_dec category census).
  - split; [tauto|]. intros [H | Heq]; [exact H | subst query; assumption].
  - rewrite in_app_iff. simpl. intuition congruence.
Qed.

Lemma insert_prefix : forall category census,
  exists suffix, insert category census = census ++ suffix.
Proof.
  intros. unfold insert. destruct (in_dec Nat.eq_dec category census).
  - exists []. now rewrite app_nil_r.
  - exists [category]. reflexivity.
Qed.

Lemma insert_unique : forall category census,
  NoDup census -> NoDup (insert category census).
Proof.
  intros category census H. unfold insert. destruct (in_dec Nat.eq_dec category census); auto.
  induction H as [|head rest Habs Hunique IH]; simpl in *.
  - constructor; [tauto|constructor].
  - constructor.
    + rewrite in_app_iff. simpl. intuition congruence.
    + apply IH. tauto.
Qed.

Theorem scan_membership_is_exact : forall observations census query,
  In query (scan census observations) <-> In query census \/ In query observations.
Proof.
  induction observations as [|category rest IH]; intros; simpl; [tauto|].
  rewrite IH, insert_membership. intuition congruence.
Qed.

Theorem scan_preserves_uniqueness : forall observations census,
  NoDup census -> NoDup (scan census observations).
Proof.
  induction observations as [|category rest IH]; intros; simpl; auto.
  apply IH. now apply insert_unique.
Qed.

Theorem scan_preserves_existing_indices : forall observations census,
  exists suffix, scan census observations = census ++ suffix.
Proof.
  induction observations as [|category rest IH]; intros; simpl.
  - exists []. now rewrite app_nil_r.
  - destruct (IH (insert category census)) as [suffix Hsuffix].
    destruct (insert_prefix category census) as [added Hadded].
    exists (added ++ suffix). rewrite Hsuffix, Hadded, app_assoc. reflexivity.
Qed.

Section GeneratedFields.
Context {Variant Field : Type}.
Variable kind : Variant -> B.SourceKind.
Variable fields : Variant -> list Field.
Variable pair : Variant -> option (nat * nat).
Variable plain sequence : nat -> Field.
Variable sequence_category : Field -> list nat.
Definition observations roster := flat_map (fun row => flat_map sequence_category (fields row)) roster.

Theorem actual_generated_mapply_supplies_its_sequence_category :
  forall result domains hol position domain prefix census,
  B.HolBlocks kind fields pair plain sequence result domains hol ->
  nth_error domains position = Some domain ->
  sequence_category (sequence domain) = [domain] ->
  In domain (scan census (observations (prefix ++ hol))).
Proof.
  intros result domains hol position domain prefix census Hhol Hposition Hsequence.
  destruct (B.checked_hol_callback_preserves_pair_order_and_all_four_branch_positions
    kind fields pair plain sequence result domains hol Hhol position domain Hposition)
    as (lam & mlam & app & mapply & Hblock & Hlam & Hmlam & Happ & Hmapply).
  unfold B.RawHolBlock in Hblock.
  assert (Hfields : fields mapply = [plain result; sequence domain]) by tauto.
  apply scan_membership_is_exact. right. unfold observations.
  apply in_flat_map. exists mapply. split.
  - apply in_or_app. right. eapply nth_error_In. exact Hmapply.
  - rewrite Hfields. simpl. apply in_or_app. right.
    rewrite Hsequence. simpl. auto.
Qed.
End GeneratedFields.
End RewriteSequenceCensus.
