From Stdlib Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.

Module InstalledSourcePublication.
Section LocalPublication.
Context {Row Field Head Value : Type}.
Variable row_fields : Row -> list Field.
Variable row_head : Row -> Head.
Variable check_row : Row -> bool.
Variable check_field : Field -> Value -> bool.
Variable FieldAt : Field -> Value -> Prop.
Variable assemble : Row -> list Value -> option Value.
Variable observe : Value -> option (Head * list Value).
Hypothesis field_check_sound : forall field value,
  check_field field value = true -> FieldAt field value.
Hypothesis assembly_observation : forall row children value,
  assemble row children = Some value ->
  observe value = Some (row_head row, children).

Fixpoint check_fields fields children :=
  match fields, children with
  | [], [] => true
  | field :: rest, value :: tail =>
      check_field field value && check_fields rest tail
  | _, _ => false
  end.

Lemma checked_fields_are_complete : forall fields children,
  check_fields fields children = true -> Forall2 FieldAt fields children.
Proof.
  induction fields as [|field rest IH]; intros [|value tail] H; cbn in H;
    try discriminate; constructor.
  - apply andb_true_iff in H as [Hfield Htail]. now apply field_check_sound.
  - apply andb_true_iff in H as [Hfield Htail]. now apply IH.
Qed.

Inductive Built : Value -> Prop :=
| BuiltNode row children value :
    check_row row = true ->
    Forall Built children ->
    Forall2 FieldAt (row_fields row) children ->
    observe value = Some (row_head row, children) -> Built value.

Record Frame := frame { selected_row : Row; saved_base : nat }.
Record State := state { pending : list Frame; values : list Value }.
Inductive Event := Begin (row : Row) | End | Refused.

Definition close current input :=
  let base := saved_base current in
  let row := selected_row current in
  if Nat.eqb (length input) (base + length (row_fields row)) then
    let children := skipn base input in
    if check_fields (row_fields row) children then
      match assemble row children with
      | Some value => Some (firstn base input ++ [value])
      | None => None
      end
    else None
  else None.

Definition step event before :=
  match event with
  | Begin row =>
      if check_row row then
        Some (state (frame row (length (values before)) :: pending before) (values before))
      else None
  | End =>
      match pending before with
      | [] => None
      | current :: rest =>
          match close current (values before) with
          | Some output => Some (state rest output)
          | None => None
          end
      end
  | Refused => None
  end.

Fixpoint run events before :=
  match events with
  | [] => Some before
  | event :: rest =>
      match step event before with
      | Some next => run rest next
      | None => None
      end
  end.

Definition finish final :=
  match pending final, values final with
  | [], [root] => Some root
  | _, _ => None
  end.

Definition publish events :=
  match run events (state [] []) with
  | Some final => finish final
  | None => None
  end.

Theorem closing_keeps_the_exact_prefix_and_fields : forall current input output,
  close current input = Some output ->
  exists children value,
    input = firstn (saved_base current) input ++ children /\
    children = skipn (saved_base current) input /\
    length children = length (row_fields (selected_row current)) /\
    output = firstn (saved_base current) input ++ [value] /\
    Forall2 FieldAt (row_fields (selected_row current)) children /\
    observe value = Some (row_head (selected_row current), children).
Proof.
  intros [row base] input output H. unfold close in H; cbn in H.
  destruct (Nat.eqb (length input) (base + length (row_fields row))) eqn:Hwidth;
    try discriminate.
  destruct (check_fields (row_fields row) (skipn base input)) eqn:Hfields;
    try discriminate.
  destruct (assemble row (skipn base input)) as [value|] eqn:Hassemble;
    try discriminate.
  inversion H; subst output. exists (skipn base input), value. cbn.
  repeat split.
  - symmetry. apply firstn_skipn.
  - rewrite skipn_length. apply Nat.eqb_eq in Hwidth. lia.
  - now apply checked_fields_are_complete.
  - now apply assembly_observation.
Qed.

Definition invariant current :=
  Forall (fun saved => check_row (selected_row saved) = true) (pending current) /\
  Forall Built (values current).

Lemma prefix_is_built : forall count input,
  Forall Built input -> Forall Built (firstn count input).
Proof.
  induction count as [|count IH]; intros [|value rest] H; cbn; constructor.
  - inversion H; assumption.
  - inversion H; subst. now apply IH.
Qed.

Lemma suffix_is_built : forall count input,
  Forall Built input -> Forall Built (skipn count input).
Proof.
  induction count as [|count IH]; intros [|value rest] H; cbn; auto.
  inversion H; subst. now apply IH.
Qed.

Lemma step_preserves_completed_children : forall event before after,
  invariant before -> step event before = Some after -> invariant after.
Proof.
  intros event [frames input] after [Hframes Hvalues] Hstep.
  destruct event as [row| |]; cbn in Hstep; try discriminate.
  - destruct (check_row row) eqn:Hrow; try discriminate.
    inversion Hstep; subst after. split; cbn.
    + constructor; assumption.
    + exact Hvalues.
  - destruct frames as [|current rest]; try discriminate.
    destruct (close current input) as [output|] eqn:Hclose; try discriminate.
    inversion Hstep; subst after. inversion Hframes as [|saved tail Hrow Hrest]; subst.
    apply closing_keeps_the_exact_prefix_and_fields in Hclose.
    destruct Hclose as [children [value [Hinput [Hchildren [Hwidth [Houtput [Hfields Hobserve]]]]]]].
    split; cbn; [exact Hrest|]. rewrite Houtput. apply Forall_app. split.
    + now apply prefix_is_built.
    + constructor; [|constructor].
      eapply BuiltNode with (row := selected_row current) (children := children) (value := value).
      * exact Hrow.
      * rewrite Hchildren. now apply suffix_is_built.
      * exact Hfields.
      * exact Hobserve.
Qed.

Lemma run_preserves_completed_children : forall events before after,
  invariant before -> run events before = Some after -> invariant after.
Proof.
  induction events as [|event rest IH]; intros before after Hinv Hrun; cbn in Hrun.
  - now inversion Hrun; subst.
  - destruct (step event before) as [next|] eqn:Hstep; try discriminate.
    eapply IH; [eapply step_preserves_completed_children; eauto|exact Hrun].
Qed.

Theorem publication_has_one_complete_original_root : forall events root,
  publish events = Some root ->
  exists row children,
    check_row row = true /\
    Forall Built children /\
    Forall2 FieldAt (row_fields row) children /\
    observe root = Some (row_head row, children).
Proof.
  intros events root H. unfold publish in H.
  destruct (run events (state [] [])) as [[frames output]|] eqn:Hrun; try discriminate.
  assert (Hinv : invariant (state frames output)).
  { eapply run_preserves_completed_children with
      (events := events) (before := state [] []) (after := state frames output).
    - split; constructor.
    - exact Hrun. }
  unfold finish in H; cbn in H.
  destruct frames as [|current rest]; try discriminate.
  destruct output as [|value [|extra rest]]; try discriminate.
  inversion H; subst value. destruct Hinv as [_ Hvalues].
  inversion Hvalues as [|value rest Hbuilt Hrest]; subst.
  inversion Hbuilt; subst. eauto 8.
Qed.

Lemma run_append : forall prefix suffix before,
  run (prefix ++ suffix) before =
  match run prefix before with Some next => run suffix next | None => None end.
Proof.
  induction prefix as [|event rest IH]; intros suffix before; cbn; auto.
  destruct (step event before); cbn; auto.
Qed.

Theorem first_failed_step_prevents_publication : forall prefix event suffix before,
  run prefix (state [] []) = Some before ->
  step event before = None ->
  publish (prefix ++ event :: suffix) = None.
Proof.
  intros prefix event suffix before Hprefix Hfail.
  unfold publish. rewrite run_append, Hprefix. cbn. now rewrite Hfail.
Qed.

End LocalPublication.
End InstalledSourcePublication.
