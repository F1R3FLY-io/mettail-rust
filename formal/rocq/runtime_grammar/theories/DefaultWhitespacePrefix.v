From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Module DefaultWhitespacePrefix.

Inductive Kind := AsciiLayout | UnicodeLayout | Other.

Record Unit := {
  kind : Kind;
  first_byte : nat;
  remaining_bytes : list nat
}.

Definition unit_bytes (x : Unit) := first_byte x :: remaining_bytes x.
Definition source_bytes (xs : list Unit) := flat_map unit_bytes xs.

Definition ascii (x : Unit) :=
  match kind x with AsciiLayout => true | _ => false end.

Definition unicode (x : Unit) :=
  match kind x with UnicodeLayout => true | _ => false end.

Definition layout (x : Unit) :=
  match kind x with Other => false | _ => true end.

Fixpoint drop_kind (p : Unit -> bool) (xs : list Unit) : list Unit :=
  match xs with
  | [] => []
  | x :: rest => if p x then drop_kind p rest else xs
  end.

Fixpoint take_layout (xs : list Unit) : list Unit :=
  match xs with
  | [] => []
  | x :: rest => if layout x then x :: take_layout rest else []
  end.

Definition complete_suffix := drop_kind layout.
Definition original_pass (xs : list Unit) := drop_kind unicode (drop_kind ascii xs).

Fixpoint repeat_passes (fuel : nat) (xs : list Unit) : list Unit :=
  match fuel with
  | 0 => xs
  | S rest =>
      match xs with
      | [] => []
      | x :: _ => if layout x then repeat_passes rest (original_pass xs) else xs
      end
  end.

Lemma drop_kind_length : forall p xs,
  length (drop_kind p xs) <= length xs.
Proof.
  intros p xs. induction xs as [|x xs IH]; simpl; [lia |].
  destruct (p x); simpl; lia.
Qed.

Lemma complete_after_kind : forall p,
  (forall x, p x = true -> layout x = true) ->
  forall xs, complete_suffix (drop_kind p xs) = complete_suffix xs.
Proof.
  intros p H xs. induction xs as [|x xs IH]; simpl; [reflexivity |].
  destruct (p x) eqn:E; [|reflexivity].
  unfold complete_suffix in *. simpl. rewrite (H x E). exact IH.
Qed.

Lemma complete_after_pass : forall xs,
  complete_suffix (original_pass xs) = complete_suffix xs.
Proof.
  assert (A : forall x, ascii x = true -> layout x = true).
  { intros x H. unfold ascii, layout in *. destruct (kind x); congruence. }
  assert (U : forall x, unicode x = true -> layout x = true).
  { intros x H. unfold unicode, layout in *. destruct (kind x); congruence. }
  intro xs. unfold original_pass.
  rewrite (complete_after_kind unicode U). apply (complete_after_kind ascii A).
Qed.

Lemma pass_progress : forall x xs, layout x = true ->
  length (original_pass (x :: xs)) < length (x :: xs).
Proof.
  intros [k b bs] xs H. destruct k; try discriminate; unfold original_pass; simpl.
  - pose proof (drop_kind_length ascii xs).
    pose proof (drop_kind_length unicode (drop_kind ascii xs)). lia.
  - pose proof (drop_kind_length unicode xs). lia.
Qed.

Theorem repeated_original_passes_complete : forall fuel xs,
  length xs <= fuel -> repeat_passes fuel xs = complete_suffix xs.
Proof.
  induction fuel as [|fuel IH]; intros xs H.
  - destruct xs; [reflexivity | simpl in H; lia].
  - destruct xs as [|x xs]; [reflexivity |]. simpl.
    destruct (layout x) eqn:E.
    + rewrite IH.
      * apply complete_after_pass.
      * change (length (original_pass (x :: xs)) <= fuel).
        pose proof (pass_progress x xs E). simpl in H. simpl in H0. lia.
    + unfold complete_suffix. simpl. rewrite E. reflexivity.
Qed.

Lemma split_complete : forall xs,
  xs = take_layout xs ++ complete_suffix xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity |].
  unfold complete_suffix in *. simpl.
  destruct (layout x); simpl; [f_equal; exact IH | reflexivity].
Qed.

Lemma taken_layout : forall xs,
  Forall (fun x => layout x = true) (take_layout xs).
Proof.
  induction xs as [|x xs IH]; simpl; [constructor |].
  destruct (layout x) eqn:E; [constructor; assumption | constructor].
Qed.

Lemma suffix_boundary : forall xs,
  match complete_suffix xs with [] => True | x :: _ => layout x = false end.
Proof.
  induction xs as [|x xs IH]; [exact I |].
  unfold complete_suffix in *. simpl. destruct (layout x) eqn:E; assumption.
Qed.

Theorem complete_prefix_preserves_bytes_and_boundary : forall xs,
  source_bytes xs = source_bytes (take_layout xs) ++ source_bytes (complete_suffix xs) /\
  Forall (fun x => layout x = true) (take_layout xs) /\
  match complete_suffix xs with [] => True | x :: _ => layout x = false end.
Proof.
  intro xs. split.
  - unfold source_bytes. rewrite <- flat_map_app. f_equal. apply split_complete.
  - split; [apply taken_layout | apply suffix_boundary].
Qed.

Theorem original_pass_stops_exactly_at_boundary : forall xs,
  original_pass xs = xs <->
  match xs with [] => True | x :: _ => layout x = false end.
Proof.
  intros [|x xs]; [simpl; tauto |]. split.
  - intro E. destruct (layout x) eqn:H; [|reflexivity].
    pose proof (pass_progress x xs H). rewrite E in H0. lia.
  - intro H. destruct x as [k b bs]. destruct k; try discriminate. reflexivity.
Qed.

Definition prefix_allowed (raw at_hole : bool) := negb (raw || at_hole).

Definition guarded_suffix (raw at_hole : bool) (xs : list Unit) :=
  if prefix_allowed raw at_hole then repeat_passes (length xs) xs else xs.

Theorem raw_mode_or_hole_preserves_source : forall raw at_hole xs,
  raw = true \/ at_hole = true -> guarded_suffix raw at_hole xs = xs.
Proof.
  intros raw at_hole xs H. unfold guarded_suffix, prefix_allowed.
  destruct H as [H|H]; subst; [reflexivity | destruct raw; reflexivity].
Qed.

Section Accounted.
Context {Budget : Type}.
Variable debit_unit : Budget -> Unit -> option Budget.
Variable debit_edge : Budget -> option Budget.

Fixpoint paid_scan (budget : Budget) (xs : list Unit) : option (Budget * list Unit) :=
  match xs with
  | [] => Some (budget, [])
  | x :: rest =>
      if layout x then
        match debit_unit budget x with
        | None => None
        | Some next => paid_scan next rest
        end
      else Some (budget, xs)
  end.

Theorem successful_paid_scan_has_complete_suffix : forall xs before after tail,
  paid_scan before xs = Some (after, tail) -> tail = complete_suffix xs.
Proof.
  induction xs as [|x xs IH]; intros before after tail H; simpl in H.
  - inversion H. reflexivity.
  - unfold complete_suffix. simpl. destruct (layout x) eqn:E.
    + destruct (debit_unit before x) eqn:D; [eapply IH; exact H | discriminate].
    + inversion H. reflexivity.
Qed.

Record Position := { byte_offset : nat; mode_context : nat }.

Definition connected_prefix (raw at_hole : bool) (position : Position)
    (budget : Budget) (xs : list Unit) : option (Budget * Position * list Unit) :=
  if prefix_allowed raw at_hole then
    match paid_scan budget xs with
    | None => None
    | Some (after, tail) =>
        match take_layout xs with
        | [] => Some (after, position, tail)
        | _ :: _ =>
            match debit_edge after with
            | None => None
            | Some done => Some (done,
                {| byte_offset := byte_offset position + length (source_bytes (take_layout xs));
                   mode_context := mode_context position |}, tail)
            end
        end
    end
  else Some (budget, position, xs).

Theorem paid_jump_preserves_context_and_exact_offset : forall position budget xs done target tail,
  connected_prefix false false position budget xs = Some (done, target, tail) ->
  mode_context target = mode_context position /\
  byte_offset target = byte_offset position + length (source_bytes (take_layout xs)) /\
  tail = complete_suffix xs.
Proof.
  intros position budget xs done target tail H. unfold connected_prefix in H. simpl in H.
  destruct (paid_scan budget xs) as [[after rest]|] eqn:S; [|discriminate].
  pose proof (successful_paid_scan_has_complete_suffix xs budget after rest S) as T.
  destruct (take_layout xs) as [|x taken] eqn:P.
  - inversion H; subst. simpl. repeat split; auto; lia.
  - destruct (debit_edge after); [|discriminate]. inversion H; subst. repeat split; auto.
Qed.

Theorem failed_scan_or_edge_never_publishes : forall position budget xs,
  paid_scan budget xs = None \/
  (exists after tail, paid_scan budget xs = Some (after, tail) /\
    take_layout xs <> [] /\ debit_edge after = None) ->
  connected_prefix false false position budget xs = None.
Proof.
  intros position budget xs [S|[after [tail [S [P E]]]]];
    unfold connected_prefix; simpl; rewrite S; [reflexivity |].
  destruct (take_layout xs); [contradiction | rewrite E; reflexivity].
Qed.

Theorem guarded_connection_does_not_debit_or_move : forall raw at_hole position budget xs,
  raw = true \/ at_hole = true ->
  connected_prefix raw at_hole position budget xs = Some (budget, position, xs).
Proof.
  intros raw at_hole position budget xs H. unfold connected_prefix, prefix_allowed.
  destruct H as [H|H]; subst; [reflexivity | destruct raw; reflexivity].
Qed.

End Accounted.
End DefaultWhitespacePrefix.
