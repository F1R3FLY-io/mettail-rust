From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import InstalledStoredFieldTransport.
Import ListNotations.
Module S := InstalledStoredFieldTransport.InstalledStoredFieldTransport.

Module StoredFieldValidationWorklist.

Record Obligation := obligation {
  class : nat;
  expected : nat;
  current : option nat
}.

Definition obligation_eq_dec (left right : Obligation) : {left = right} + {left <> right}.
Proof.
  destruct left as [lc ls lf], right as [rc rs rf].
  destruct (Nat.eq_dec lc rc); [subst rc|right; congruence].
  destruct (Nat.eq_dec ls rs); [subst rs|right; congruence].
  destruct lf as [lf|], rf as [rf|]; try (right; congruence).
  - destruct (Nat.eq_dec lf rf); [subst rf; left; reflexivity|right; congruence].
  - left. reflexivity.
Defined.

Inductive ObservedHead :=
| Ordinary (children : list (nat * nat))
| Scope (encoded : nat) (multiple : bool) (width body : nat)
| Bound (encoded depth slot : nat).

Definition inherited q child := obligation (fst child) (snd child) (current q).

Definition expand sorts frames q head : option (list S.RuntimeFrame * list Obligation) :=
  match head with
  | Ordinary children => Some (frames, map (inherited q) children)
  | Scope encoded multiple width body =>
      match S.check_scope_head sorts (expected q) encoded multiple width (current q) with
      | Some (frame, codomain) =>
          Some (frames ++ [frame], [obligation body codomain (Some (length frames))])
      | None => None
      end
  | Bound encoded depth slot =>
      if S.check_bound frames (current q) (expected q) encoded depth slot
      then Some (frames, []) else None
  end.

Record Work := work {
  frames : list S.RuntimeFrame;
  pending : list Obligation;
  visited : list Obligation
}.

Record Advance := advance {
  after : Work;
  introduced : list Obligation;
  checked : list Obligation
}.

Definition step sorts (observe : Obligation -> option ObservedHead) state :=
  match pending state with
  | [] => None
  | q :: tail =>
      if in_dec obligation_eq_dec q (visited state) then
        Some (advance (work (frames state) tail (visited state)) [] [])
      else match observe q with
      | None => None
      | Some head => match expand sorts (frames state) q head with
        | None => None
        | Some (next_frames, children) =>
            Some (advance (work next_frames (children ++ tail) (q :: visited state))
              children [q])
        end
      end
  end.

Theorem ordinary_children_keep_frame_order_and_multiplicity : forall sorts frames q children,
  expand sorts frames q (Ordinary children) =
    Some (frames, map (fun child => obligation (fst child) (snd child) (current q)) children).
Proof. reflexivity. Qed.

Theorem scope_body_uses_one_new_frame_and_keeps_siblings :
  forall sorts observe frames q tail seen encoded multiple width body frame codomain,
  ~ In q seen -> observe q = Some (Scope encoded multiple width body) ->
  S.check_scope_head sorts (expected q) encoded multiple width (current q) = Some (frame, codomain) ->
  step sorts observe (work frames (q :: tail) seen) =
    Some (advance
      (work (frames ++ [frame]) (obligation body codomain (Some (length frames)) :: tail) (q :: seen))
      [obligation body codomain (Some (length frames))] [q]).
Proof.
  intros sorts observe frames q tail seen encoded multiple width body frame codomain Hfresh Hobs Hcheck.
  unfold step. cbn [pending visited].
  destruct (in_dec obligation_eq_dec q seen); [contradiction|].
  rewrite Hobs. cbn [expand]. now rewrite Hcheck.
Qed.

Theorem skipped_visit_requires_the_complete_context : forall sorts observe state result q tail,
  pending state = q :: tail -> step sorts observe state = Some result -> checked result = [] ->
  In q (visited state) /\ introduced result = [] /\
  pending (after result) = tail /\ frames (after result) = frames state.
Proof.
  intros sorts observe state result q tail Hp Hstep Hchecked.
  unfold step in Hstep. rewrite Hp in Hstep.
  destruct (in_dec obligation_eq_dec q (visited state)) as [Hin|Hnot].
  - inversion Hstep; subst. cbn. auto.
  - destruct (observe q) as [head|]; try discriminate.
    destruct (expand sorts (frames state) q head) as [[next children]|]; try discriminate.
    inversion Hstep; subst. discriminate.
Qed.

Theorem refused_new_observation_has_no_successor :
  forall sorts observe frames q tail seen head,
  ~ In q seen -> observe q = Some head -> expand sorts frames q head = None ->
  step sorts observe (work frames (q :: tail) seen) = None.
Proof.
  intros sorts observe frames q tail seen head Hfresh Hobs Hexpand.
  unfold step. cbn [pending visited].
  destruct (in_dec obligation_eq_dec q seen); [contradiction|].
  rewrite Hobs. cbn -[expand]. now rewrite Hexpand.
Qed.

Lemma step_coverage : forall sorts observe state result q,
  step sorts observe state = Some result ->
  In q (pending state ++ introduced result) ->
  In q (pending (after result)) \/ In q (visited state) \/ In q (checked result).
Proof.
  intros sorts observe [fs todo seen] result q Hstep Hin.
  unfold step in Hstep. cbn -[expand in_dec] in Hstep. destruct todo as [|first tail]; [discriminate|].
  destruct (in_dec obligation_eq_dec first seen) as [Hseen|Hfresh].
  - injection Hstep as Hresult. subst result.
    change (In q ((first :: tail) ++ [])) in Hin.
    rewrite app_nil_r in Hin. cbn in Hin.
    change (In q tail \/ In q seen \/ In q []).
    destruct Hin as [Heq|Hin].
    + subst q. right. left. exact Hseen.
    + left. exact Hin.
  - destruct (observe first) as [head|]; try discriminate.
    destruct (expand sorts fs first head) as [[next children]|]; try discriminate.
    injection Hstep as Hresult. subst result.
    change (In q ((first :: tail) ++ children)) in Hin.
    change (In q (children ++ tail) \/ In q seen \/ In q [first]).
    cbn in Hin. destruct Hin as [Heq|Hin].
    + subst q. right. right. left. reflexivity.
    + left. apply in_app_iff in Hin. apply in_app_iff. tauto.
Qed.

Lemma step_visited : forall sorts observe state result q,
  step sorts observe state = Some result -> In q (visited (after result)) ->
  In q (visited state) \/ In q (checked result).
Proof.
  intros sorts observe [fs todo seen] result q Hstep Hin.
  unfold step in Hstep. cbn -[expand in_dec] in Hstep. destruct todo as [|first tail]; [discriminate|].
  destruct (in_dec obligation_eq_dec first seen).
  - injection Hstep as Hresult. subst result.
    change (In q seen) in Hin. left. exact Hin.
  - destruct (observe first) as [head|]; try discriminate.
    destruct (expand sorts fs first head) as [[next children]|]; try discriminate.
    injection Hstep as Hresult. subst result.
    change (In q (first :: seen)) in Hin.
    change (In q seen \/ In q [first]).
    cbn in *. tauto.
Qed.

Inductive Complete sorts observe : Work -> list Obligation -> list Obligation -> Prop :=
| complete_empty : forall state, pending state = [] -> Complete sorts observe state [] []
| complete_step : forall state result scheduled checks,
    step sorts observe state = Some result ->
    Complete sorts observe (after result) scheduled checks ->
    Complete sorts observe state (introduced result ++ scheduled) (checked result ++ checks).

Theorem completion_checks_every_scheduled_context : forall sorts observe state scheduled checks,
  Complete sorts observe state scheduled checks -> forall q,
  In q (pending state ++ scheduled) -> In q (visited state) \/ In q checks.
Proof.
  intros sorts observe state scheduled checks Hcomplete.
  induction Hcomplete as [state Hempty|state result scheduled checks Hstep Htail IH].
  - intros q Hin. rewrite Hempty in Hin. contradiction.
  - intros q Hin. rewrite in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + assert (Hfirst : In q (pending state ++ introduced result)) by (apply in_or_app; auto).
      destruct (step_coverage _ _ _ _ _ Hstep Hfirst) as [Hnext|[Hseen|Hcheck]].
      * destruct (IH q (in_or_app _ _ _ (or_introl Hnext))) as [Hseen|Hcheck].
        -- destruct (step_visited _ _ _ _ _ Hstep Hseen); [auto|right; apply in_or_app; auto].
        -- right. apply in_or_app. auto.
      * auto.
      * right. apply in_or_app. auto.
    + apply in_app_iff in Hin. destruct Hin as [Hintroduced|Hscheduled].
      * assert (Hfirst : In q (pending state ++ introduced result)) by (apply in_or_app; auto).
        destruct (step_coverage _ _ _ _ _ Hstep Hfirst) as [Hnext|[Hseen|Hcheck]].
        -- destruct (IH q (in_or_app _ _ _ (or_introl Hnext))) as [Hseen|Hcheck].
           ++ destruct (step_visited _ _ _ _ _ Hstep Hseen); [auto|right; apply in_or_app; auto].
           ++ right. apply in_or_app. auto.
        -- auto.
        -- right. apply in_or_app. auto.
      * destruct (IH q (in_or_app _ _ _ (or_intror Hscheduled))) as [Hseen|Hcheck].
        -- destruct (step_visited _ _ _ _ _ Hstep Hseen); [auto|right; apply in_or_app; auto].
        -- right. apply in_or_app. auto.
Qed.

Theorem empty_initial_cache_requires_actual_context_checks : forall sorts observe state scheduled checks,
  visited state = [] -> Complete sorts observe state scheduled checks -> forall q,
  In q (pending state ++ scheduled) -> In q checks.
Proof.
  intros sorts observe state scheduled checks Hempty Hcomplete q Hin.
  destruct (completion_checks_every_scheduled_context _ _ _ _ _ Hcomplete q Hin) as [Hseen|Hcheck].
  - rewrite Hempty in Hseen. contradiction.
  - exact Hcheck.
Qed.

End StoredFieldValidationWorklist.
