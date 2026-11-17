From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.

Module RewriteRegistrationImageFrame.

Definition compare_chunk (expected input : list nat) : option (list nat) :=
  if list_eq_dec Nat.eq_dec (firstn (length expected) input) expected
  then Some (skipn (length expected) input) else None.

Fixpoint compare_chunks (chunks : list (list nat)) (input : list nat)
    : option (list nat) :=
  match chunks with
  | [] => Some input
  | chunk :: rest =>
      match compare_chunk chunk input with
      | Some tail => compare_chunks rest tail
      | None => None
      end
  end.

Lemma comparison_preserves_the_exact_chunk_and_suffix : forall expected input tail,
  compare_chunk expected input = Some tail -> input = expected ++ tail.
Proof.
  intros expected input tail H. unfold compare_chunk in H.
  destruct (list_eq_dec Nat.eq_dec (firstn (length expected) input) expected)
    as [Heq|Hneq]; try discriminate.
  inversion H; subst. rewrite <- Heq at 1.
  symmetry. apply firstn_skipn.
Qed.

Lemma comparison_accepts_the_exact_chunk_and_suffix : forall expected tail,
  compare_chunk expected (expected ++ tail) = Some tail.
Proof.
  intros. unfold compare_chunk.
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. rewrite app_nil_r.
  destruct (list_eq_dec Nat.eq_dec expected expected); [|contradiction].
  rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem source_record_comparison_preserves_all_bytes_and_suffix : forall chunks input tail,
  compare_chunks chunks input = Some tail -> input = concat chunks ++ tail.
Proof.
  induction chunks as [|chunk chunks IH]; intros input tail H; simpl in *.
  - inversion H; reflexivity.
  - destruct (compare_chunk chunk input) as [remaining|] eqn:Hchunk; try discriminate.
    apply comparison_preserves_the_exact_chunk_and_suffix in Hchunk.
    specialize (IH _ _ H). rewrite Hchunk, IH, app_assoc. reflexivity.
Qed.

Theorem source_record_comparison_accepts_exact_encoding : forall chunks tail,
  compare_chunks chunks (concat chunks ++ tail) = Some tail.
Proof.
  induction chunks as [|chunk chunks IH]; intros tail; simpl; [reflexivity|].
  rewrite <- app_assoc, comparison_accepts_the_exact_chunk_and_suffix. apply IH.
Qed.

Section Publication.
Context {Row : Type}.
Variable encoding : Row -> list (list nat).

Definition decode_source_row (expected : Row) input :=
  match compare_chunks (encoding expected) input with
  | Some tail => Some (expected, tail)
  | None => None
  end.

Theorem successful_decode_retains_the_source_row_and_exact_tail :
  forall expected input actual tail,
  decode_source_row expected input = Some (actual, tail) ->
  actual = expected /\ input = concat (encoding expected) ++ tail.
Proof.
  intros expected input actual tail H. unfold decode_source_row in H.
  destruct (compare_chunks (encoding expected) input) as [remaining|] eqn:Hframe;
    try discriminate.
  inversion H; subst. split; [reflexivity|].
  now apply source_record_comparison_preserves_all_bytes_and_suffix in Hframe.
Qed.

Theorem failed_comparison_publishes_no_row : forall expected input,
  compare_chunks (encoding expected) input = None -> decode_source_row expected input = None.
Proof. intros expected input H. unfold decode_source_row. now rewrite H. Qed.
End Publication.

End RewriteRegistrationImageFrame.
