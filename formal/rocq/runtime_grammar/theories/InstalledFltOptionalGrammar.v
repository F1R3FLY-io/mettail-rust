From Stdlib Require Import Lists.List.
From RuntimeGrammar Require Import InstalledFltBindingEnrollment.
Import ListNotations.

Module InstalledFltOptionalGrammar.
Module Enrollment := InstalledFltBindingEnrollment.InstalledFltBindingEnrollment.
Module Head := Enrollment.Head.

Section SourceRows.
Context {Row : Type}.
Variable grammar_binding : Row -> option Head.ConstructorBinding.

Fixpoint grammar_rows (rows : list Row) : list Head.ConstructorBinding :=
  match rows with
  | [] => []
  | row :: tail =>
      match grammar_binding row with
      | None => grammar_rows tail
      | Some binding => binding :: grammar_rows tail
      end
  end.

Fixpoint assemble (rows : list Row) table
    : option (list Row * list Head.ConstructorBinding) :=
  match rows with
  | [] => Some ([], table)
  | row :: tail =>
      let next := match grammar_binding row with
                  | None => Some table
                  | Some binding => Enrollment.enroll binding table
                  end in
      match next with
      | None => None
      | Some wire =>
          match assemble tail wire with
          | None => None
          | Some (retained, complete) => Some (row :: retained, complete)
          end
      end
  end.

Theorem absent_grammar_preserves_the_wire_table : forall row rows table,
  grammar_binding row = None ->
  assemble (row :: rows) table =
    option_map (fun result => (row :: fst result, snd result)) (assemble rows table).
Proof.
  intros row rows table H. cbn. rewrite H.
  destruct (assemble rows table) as [[retained complete]|]; reflexivity.
Qed.

Theorem complete_assembly_retains_every_source_position : forall rows table retained complete,
  assemble rows table = Some (retained, complete) ->
  retained = rows /\ forall index, nth_error retained index = nth_error rows index.
Proof.
  induction rows as [|row tail IH]; intros table retained complete H; cbn in H.
  - inversion H. auto.
  - destruct (grammar_binding row) as [binding|] eqn:E.
    + destruct (Enrollment.enroll binding table) as [wire|] eqn:W; try discriminate.
      destruct (assemble tail wire) as [[suffix output]|] eqn:A; try discriminate.
      inversion H; subst. destruct (IH _ _ _ A) as [Exact _]. subst. auto.
    + destruct (assemble tail table) as [[suffix output]|] eqn:A; try discriminate.
      inversion H; subst. destruct (IH _ _ _ A) as [Exact _]. subst. auto.
Qed.

Theorem complete_wire_is_the_existing_grammar_enrollment :
  forall rows table retained complete,
  assemble rows table = Some (retained, complete) ->
  Enrollment.enroll_roster (grammar_rows rows) table = Some complete.
Proof.
  induction rows as [|row tail IH]; intros table retained complete H; cbn in H.
  - inversion H. reflexivity.
  - cbn. destruct (grammar_binding row) as [binding|] eqn:E.
    + destruct (Enrollment.enroll binding table) as [wire|] eqn:W; try discriminate.
      destruct (assemble tail wire) as [[suffix output]|] eqn:A; try discriminate.
      inversion H; subst. cbn. rewrite W. eapply IH. exact A.
    + destruct (assemble tail table) as [[suffix output]|] eqn:A; try discriminate.
      inversion H; subst. eapply IH. exact A.
Qed.

Theorem complete_assembly_preserves_the_existing_wire_contract :
  forall rows table retained complete,
  Head.check_wire_bindings table = true ->
  assemble rows table = Some (retained, complete) ->
  Head.check_wire_bindings complete = true.
Proof.
  intros rows table retained complete Checked Assembled.
  eapply Enrollment.whole_roster_establishes_head_codec_premise; [exact Checked|].
  eapply complete_wire_is_the_existing_grammar_enrollment. exact Assembled.
Qed.

Definition reflected_at rows index :=
  match nth_error rows index with
  | Some row => grammar_binding row
  | None => None
  end.

Theorem reverse_reflection_requires_the_original_grammar :
  forall rows table retained complete index row,
  assemble rows table = Some (retained, complete) ->
  nth_error rows index = Some row ->
  reflected_at retained index = grammar_binding row.
Proof.
  intros rows table retained complete index row A At.
  destruct (complete_assembly_retains_every_source_position _ _ _ _ A) as [Exact _].
  subst. unfold reflected_at. now rewrite At.
Qed.

End SourceRows.
End InstalledFltOptionalGrammar.
