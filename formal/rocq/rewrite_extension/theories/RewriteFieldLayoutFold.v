From Stdlib Require Import List.
From PrattailWpdaRuntime Require Import TermParamReaderProjection.
Module P := TermParamReaderProjection.TermParamReaderProjection.

Module RewriteFieldLayoutFold.

Inductive Flow (A : Type) := More (value : A) | Stop (value : A).
Arguments More {A}.
Arguments Stop {A}.

Section OwningFold.
Context {A C : Type}.
Variable store : P.SourceStore.
Variable next_fuel : nat.
Variable visit_plain : A -> P.Leaf -> Flow A.
Variable next : C -> P.Work -> option (P.NextResult * C).
Variable visit : C -> A -> P.Leaf -> option (Flow A * C).
Variable initial : C -> option (P.Work * C).
Variable root : nat.
Variable optional : bool.

Definition source_next := P.next_with_fuel (P.source_step store) next_fuel.

Fixpoint plain fuel work accumulator : option A :=
  match fuel with
  | 0 => None
  | S fuel =>
      match source_next work with
      | P.NextDone _ => Some accumulator
      | P.NextYield leaf rest _ =>
          match visit_plain accumulator leaf with
          | More accumulator' => plain fuel rest accumulator'
          | Stop accumulator' => Some accumulator'
          end
      | _ => None
      end
  end.

Fixpoint admitted fuel context work accumulator : option (A * C) :=
  match fuel with
  | 0 => None
  | S fuel =>
      match next context work with
      | None => None
      | Some (P.NextDone _, context') => Some (accumulator, context')
      | Some (P.NextYield leaf rest _, context') =>
          match visit context' accumulator leaf with
          | None => None
          | Some (More accumulator', context'') =>
              admitted fuel context'' rest accumulator'
          | Some (Stop accumulator', context'') =>
              Some (accumulator', context'')
          end
      | _ => None
      end
  end.

Definition own fuel context accumulator : option A :=
  match initial context with
  | None => None
  | Some (work, context') =>
      option_map fst (admitted fuel context' work accumulator)
  end.

Hypothesis next_exact : forall context work observed context',
  next context work = Some (observed, context') ->
  observed = source_next work.
Hypothesis visit_exact : forall context accumulator leaf flow context',
  visit context accumulator leaf = Some (flow, context') ->
  flow = visit_plain accumulator leaf.
Hypothesis initial_exact : forall context work context',
  initial context = Some (work, context') ->
  work = P.source_initial store root optional.

Theorem admitted_success_preserves_original_fold :
  forall fuel context work accumulator result context',
  admitted fuel context work accumulator = Some (result, context') ->
  plain fuel work accumulator = Some result.
Proof.
  induction fuel as [|fuel IH]; intros context work accumulator result context' H;
    cbn [admitted] in H; [discriminate|].
  destruct (next context work) as [[observed after_next]|] eqn:Hnext;
    [|discriminate].
  pose proof (next_exact _ _ _ _ Hnext) as Hsource.
  cbn [plain]. rewrite <- Hsource.
  destruct observed as [trace|leaf rest trace|rest trace|rest trace];
    try discriminate.
  - inversion H. reflexivity.
  - destruct (visit after_next accumulator leaf) as [[flow after_visit]|] eqn:Hvisit;
      [|discriminate].
    pose proof (visit_exact _ _ _ _ _ Hvisit) as Hflow.
    rewrite <- Hflow. destruct flow as [value|value].
    + eapply IH. exact H.
    + inversion H. reflexivity.
Qed.

Theorem owning_success_preserves_original_source_fold :
  forall fuel context accumulator result,
  own fuel context accumulator = Some result ->
  plain fuel (P.source_initial store root optional) accumulator = Some result.
Proof.
  intros fuel context accumulator result H.
  unfold own in H.
  destruct (initial context) as [[work after_initial]|] eqn:Hinitial;
    [|discriminate].
  destruct (admitted fuel after_initial work accumulator)
    as [[value after_fold]|] eqn:Hfold; [|discriminate].
  cbn in H. inversion H; subst value.
  pose proof (initial_exact _ _ _ Hinitial) as Hwork.
  rewrite <- Hwork. eapply admitted_success_preserves_original_fold. exact Hfold.
Qed.

Theorem initial_failure_returns_no_accumulator : forall fuel context accumulator,
  initial context = None -> own fuel context accumulator = None.
Proof. intros. unfold own. now rewrite H. Qed.

Theorem next_failure_stops_before_visit : forall fuel context work accumulator,
  next context work = None ->
  admitted (S fuel) context work accumulator = None.
Proof. intros. cbn [admitted]. now rewrite H. Qed.

Theorem visit_failure_stops_before_suffix :
  forall fuel context work accumulator leaf rest trace after_next,
  next context work = Some (P.NextYield leaf rest trace, after_next) ->
  visit after_next accumulator leaf = None ->
  admitted (S fuel) context work accumulator = None.
Proof. intros. cbn [admitted]. now rewrite H, H0. Qed.

Theorem first_stop_returns_without_suffix :
  forall fuel context work accumulator leaf rest trace after_next value after_visit,
  next context work = Some (P.NextYield leaf rest trace, after_next) ->
  visit after_next accumulator leaf = Some (Stop value, after_visit) ->
  admitted (S fuel) context work accumulator = Some (value, after_visit).
Proof. intros. cbn [admitted]. now rewrite H, H0. Qed.

End OwningFold.
End RewriteFieldLayoutFold.
