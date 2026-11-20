From Stdlib Require Import List Bool PeanoNat.
From PrattailWpdaRuntime Require Import TermParamReaderProjection BinderPresenceProjection.
From IntegratedRewrite Require Import RewriteVariantFieldLayout RewriteFieldLayoutFold.
Import ListNotations.
Module P := TermParamReaderProjection.TermParamReaderProjection.
Module BP := BinderPresenceProjection.BinderPresenceProjection.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module L := RewriteVariantFieldLayout.RewriteVariantFieldLayout.
Module F := RewriteFieldLayoutFold.RewriteFieldLayoutFold.

Module RewriteFieldLayoutCallbacks.

Inductive Site :=
| ParameterSite (event : BP.Event)
| ReadTopLength (root : nat)
| ReadTopIndex (root index : nat)
| ObserveTopParameter (handle : nat)
| ReadSpelling (name : nat)
| ReserveText (bytes : nat)
| CopyText (bytes : nat)
| ReserveSlots (count : nat)
| PushSlot
| ReadIdentity (handle : nat)
| CompareIdentity
| CompareSpelling (candidate query : nat)
| CompareOptional (left right : bool)
| AdvanceOrdinal
| ReadSyntaxLength (sequence : nat)
| ReadSyntaxIndex (sequence index : nat)
| ReadOperation (handle : nat)
| ReadMapZip (handle : nat)
| ReserveWork (count : nat)
| PushWork (sequence index : nat) (optional : bool)
| PopWork
| ReadSlot
| ReserveReached (count : nat)
| InsertReached
| ContainsReached
| SetTrailing
| CheckTextSize (prefix bytes : nat)
| PublishLayout.

Section Admission.
Context {C : Type}.
Variable admit : Site -> C -> option C.
Variable borrowed : nat -> bool.
Variable spelling_bytes : nat -> nat.

Fixpoint check_sites sites context :=
  match sites with
  | [] => Some context
  | site :: rest =>
      match admit site context with
      | None => None
      | Some next => check_sites rest next
      end
  end.

Definition guarded {X : Type} sites (value : X) context :=
  option_map (fun next => (value, next)) (check_sites sites context).

Lemma successful_guard_preserves_value : forall X sites (value observed : X) context next,
  guarded sites value context = Some (observed, next) -> observed = value.
Proof.
  intros. unfold guarded in H.
  destruct (check_sites sites context); inversion H; reflexivity.
Qed.

Theorem first_refusal_stops_before_suffix : forall site rest context,
  admit site context = None -> check_sites (site :: rest) context = None.
Proof. intros. cbn. now rewrite H. Qed.

Definition checked_initial store root optional context :=
  match check_sites (map ParameterSite (BP.push_events store root optional)) context with
  | None => None
  | Some next =>
      option_map (fun work => (work, next))
        (P.reader_initial (P.view_reader (P.project_store store)) root optional)
  end.

Lemma checked_initial_is_original : forall store root optional context work next,
  checked_initial store root optional context = Some (work, next) ->
  work = P.source_initial store root optional.
Proof.
  intros. unfold checked_initial in H.
  destruct (check_sites _ context); [|discriminate].
  rewrite P.initial_worklist_correspondence in H. inversion H. reflexivity.
Qed.

Fixpoint checked_next store fuel context work :=
  match fuel with
  | 0 => Some (P.NextExhausted work [], context)
  | S remaining =>
      match check_sites (map ParameterSite (BP.step_events store work)) context with
      | None => None
      | Some next =>
          match P.reader_step (P.view_reader (P.project_store store)) work with
          | P.Done => Some (P.NextDone [], next)
          | P.InvalidReader => Some (P.NextInvalid work [], next)
          | P.Yield leaf rest trace => Some (P.NextYield leaf rest trace, next)
          | P.Continue rest trace =>
              option_map (fun result => (P.prepend_trace trace (fst result), snd result))
                (checked_next store remaining next rest)
          end
      end
  end.

Lemma checked_next_is_original : forall fuel store context work result next,
  checked_next store fuel context work = Some (result, next) ->
  result = P.next_with_fuel (P.source_step store) fuel work.
Proof.
  induction fuel as [|fuel IH]; intros store context work result next H.
  - cbn in H. inversion H. reflexivity.
  - cbn [checked_next] in H.
    destruct (check_sites _ context) as [after_sites|]; [|discriminate].
    rewrite P.original_step_correspondence in H.
    cbn [P.next_with_fuel].
    destruct (P.source_step store work); try (inversion H; reflexivity).
    destruct (checked_next store fuel after_sites remaining) as [[observed after_next]|]
      eqn:Hnext; [|discriminate].
    cbn in H. inversion H; subst.
    now rewrite (IH _ _ _ _ _ Hnext).
Qed.

Definition copy_sites name :=
  ReadSpelling name ::
    if borrowed name then [ReserveText (spelling_bytes name); CopyText (spelling_bytes name)]
    else [].

Definition declaration_plain (slots : list A.Slot) leaf :=
  F.More (slots ++ [L.leaf_slot leaf]).

Definition declaration_visit context slots leaf :=
  guarded (copy_sites (L.leaf_name leaf) ++ [ReserveSlots 1; PushSlot])
    (declaration_plain slots leaf) context.

Definition lookup_plain_using (matches : nat -> bool) (_ : option P.Leaf) leaf :=
  if matches (L.leaf_name leaf) then F.Stop (Some leaf) else F.More None.

Definition lookup_plain query := lookup_plain_using (Nat.eqb query).

Definition lookup_visit_using matches query_bytes context accumulator leaf :=
  guarded [CompareSpelling (L.leaf_name leaf) query_bytes]
    (lookup_plain_using matches accumulator leaf) context.

Definition lookup_visit query := lookup_visit_using (Nat.eqb query) query.

Definition ordinal_plain target optional (accumulator : nat * option nat) leaf :=
  if Nat.eqb (P.original_handle leaf) target then
    F.Stop (fst accumulator,
      if Bool.eqb (P.is_optional leaf) optional then Some (fst accumulator) else None)
  else F.More (S (fst accumulator), None).

Definition ordinal_visit target optional context accumulator leaf :=
  guarded ([ReadIdentity (P.original_handle leaf); ReadIdentity target; CompareIdentity] ++
    if Nat.eqb (P.original_handle leaf) target
    then [CompareOptional (P.is_optional leaf) optional]
    else [AdvanceOrdinal])
    (ordinal_plain target optional accumulator leaf) context.

Theorem concrete_callbacks_erase_successful_admission :
  (forall context slots leaf flow next,
    declaration_visit context slots leaf = Some (flow, next) ->
    flow = declaration_plain slots leaf) /\
  (forall query context accumulator leaf flow next,
    lookup_visit query context accumulator leaf = Some (flow, next) ->
    flow = lookup_plain query accumulator leaf) /\
  (forall target optional context accumulator leaf flow next,
    ordinal_visit target optional context accumulator leaf = Some (flow, next) ->
    flow = ordinal_plain target optional accumulator leaf).
Proof.
  repeat split; intros; eapply successful_guard_preserves_value; eassumption.
Qed.

Theorem declaration_fold_preserves_source : forall store next_fuel root optional fuel context slots result,
  F.own (checked_next store next_fuel) declaration_visit
    (checked_initial store root optional) fuel context slots = Some result ->
  F.plain store next_fuel declaration_plain fuel
    (P.source_initial store root optional) slots = Some result.
Proof.
  intros. eapply F.owning_success_preserves_original_source_fold; try exact H.
  - intros. eapply checked_next_is_original; eassumption.
  - intros. eapply successful_guard_preserves_value; eassumption.
  - intros. eapply checked_initial_is_original; eassumption.
Qed.

Theorem lookup_fold_preserves_source : forall store next_fuel root optional query fuel context accumulator result,
  F.own (checked_next store next_fuel) (lookup_visit query)
    (checked_initial store root optional) fuel context accumulator = Some result ->
  F.plain store next_fuel (lookup_plain query) fuel
    (P.source_initial store root optional) accumulator = Some result.
Proof.
  intros. eapply F.owning_success_preserves_original_source_fold; try exact H.
  - intros. eapply checked_next_is_original; eassumption.
  - intros. eapply successful_guard_preserves_value; eassumption.
  - intros. eapply checked_initial_is_original; eassumption.
Qed.

Theorem ordinal_fold_preserves_source : forall store next_fuel root inherited target optional fuel context accumulator result,
  F.own (checked_next store next_fuel) (ordinal_visit target optional)
    (checked_initial store root inherited) fuel context accumulator = Some result ->
  F.plain store next_fuel (ordinal_plain target optional) fuel
    (P.source_initial store root inherited) accumulator = Some result.
Proof.
  intros. eapply F.owning_success_preserves_original_source_fold; try exact H.
  - intros. eapply checked_next_is_original; eassumption.
  - intros. eapply successful_guard_preserves_value; eassumption.
  - intros. eapply checked_initial_is_original; eassumption.
Qed.

Fixpoint checked_find_top store root (multiple : bool) index handles context :=
  match handles with
  | [] => Some (None, context)
  | handle :: rest =>
      match check_sites [ReadTopIndex root index; ObserveTopParameter handle] context with
      | None => None
      | Some next =>
          if (if multiple then L.is_multiple store handle else L.is_single store handle)
          then Some (Some handle, next)
          else checked_find_top store root multiple (S index) rest next
      end
  end.

Lemma checked_find_top_is_original : forall handles store root multiple index context answer next,
  checked_find_top store root multiple index handles context = Some (answer, next) ->
  answer = find (if multiple then L.is_multiple store else L.is_single store) handles.
Proof.
  induction handles as [|handle rest IH]; intros; cbn [checked_find_top] in H; [inversion H; reflexivity|].
  destruct (check_sites _ context) as [after_sites|]; [|discriminate].
  destruct multiple; cbn [find] in *.
  - destruct (L.is_multiple store handle); [inversion H; reflexivity|].
    exact (IH store root true (S index) after_sites answer next H).
  - destruct (L.is_single store handle); [inversion H; reflexivity|].
    exact (IH store root false (S index) after_sites answer next H).
Qed.

Definition checked_scope_scan store root multiple context :=
  match admit (ReadTopLength root) context with
  | None => None
  | Some next => checked_find_top store root multiple 0 (P.source_parameters store root) next
  end.

Definition checked_selected store root context :=
  match checked_scope_scan store root true context with
  | None => None
  | Some (Some handle, next) => Some (L.scope_leaf store handle, next)
  | Some (None, next) =>
      match checked_scope_scan store root false next with
      | None => None
      | Some (handle, last) =>
          Some (match handle with None => None | Some handle => L.scope_leaf store handle end, last)
      end
  end.

Theorem checked_top_scope_is_original : forall store root context selected next,
  checked_selected store root context = Some (selected, next) ->
  selected = L.select_top_scope store (P.source_parameters store root).
Proof.
  intros store root context selected next H.
  unfold checked_selected, checked_scope_scan in H.
  destruct (admit (ReadTopLength root) context) as [after_length|]; [|discriminate].
  destruct (checked_find_top store root true 0 (P.source_parameters store root) after_length)
    as [[[handle|] after_multi]|] eqn:Hmulti; [| |discriminate].
  - pose proof (checked_find_top_is_original _ _ _ _ _ _ _ _ Hmulti) as Heq.
    unfold L.select_top_scope. cbn in Heq. rewrite <- Heq. inversion H. reflexivity.
  - pose proof (checked_find_top_is_original _ _ _ _ _ _ _ _ Hmulti) as Heq.
    unfold L.select_top_scope. cbn in Heq. rewrite <- Heq.
    destruct (admit (ReadTopLength root) after_multi) as [after_length'|]; [|discriminate].
    destruct (checked_find_top store root false 0 (P.source_parameters store root) after_length')
      as [[answer last]|] eqn:Hsingle; [|discriminate].
    pose proof (checked_find_top_is_original _ _ _ _ _ _ _ _ Hsingle) as Heq'.
    cbn in Heq'. rewrite <- Heq'. inversion H. reflexivity.
Qed.

End Admission.

Lemma source_next_done_has_no_leaves : forall fuel step work trace,
  P.next_with_fuel step fuel work = P.NextDone trace ->
  A.ParameterRun step work [].
Proof.
  induction fuel as [|fuel IH]; intros step work trace H; cbn [P.next_with_fuel] in H;
    [discriminate|].
  destruct (step work) eqn:Hstep.
  - constructor. exact Hstep.
  - destruct (P.next_with_fuel step fuel remaining) eqn:Hnext; try discriminate.
    eapply A.parameters_continue; [exact Hstep|]. eapply IH; exact Hnext.
  - discriminate.
  - discriminate.
Qed.

Lemma source_next_yield_lifts_parameter_run : forall fuel step work leaf rest trace leaves,
  P.next_with_fuel step fuel work = P.NextYield leaf rest trace ->
  A.ParameterRun step rest leaves ->
  A.ParameterRun step work (leaf :: leaves).
Proof.
  induction fuel as [|fuel IH]; intros step work leaf rest trace leaves Hnext Hrun;
    cbn [P.next_with_fuel] in Hnext; [discriminate|].
  destruct (step work) eqn:Hstep; try discriminate.
  - destruct (P.next_with_fuel step fuel remaining) eqn:Htail; try discriminate.
    inversion Hnext; subst.
    eapply A.parameters_continue; [exact Hstep|].
    eapply IH; [exact Htail|exact Hrun].
  - inversion Hnext; subst. eapply A.parameters_yield; eassumption.
Qed.

Theorem successful_declaration_fold_yields_source_roster :
  forall fuel store next_fuel work prefix result,
  F.plain store next_fuel declaration_plain fuel work prefix = Some result ->
  exists leaves, A.ParameterRun (P.source_step store) work leaves /\
    result = prefix ++ map L.leaf_slot leaves.
Proof.
  induction fuel as [|fuel IH]; intros store next_fuel work prefix result H;
    cbn [F.plain] in H; [discriminate|].
  unfold F.source_next in H.
  destruct (P.next_with_fuel (P.source_step store) next_fuel work) eqn:Hnext;
    try discriminate.
  - inversion H; subst. exists []. split.
    + eapply source_next_done_has_no_leaves. exact Hnext.
    + now rewrite app_nil_r.
  - cbn [declaration_plain] in H.
    destruct (IH _ _ _ _ _ H) as [leaves [Hrun Hresult]].
    exists (leaf :: leaves). split.
    + eapply source_next_yield_lifts_parameter_run; eassumption.
    + rewrite Hresult. cbn [map]. now rewrite <- app_assoc.
Qed.


Lemma source_run_splits_at_next_result : forall fuel step work leaves,
  A.ParameterRun step work leaves ->
  match P.next_with_fuel step fuel work with
  | P.NextDone _ => leaves = []
  | P.NextYield leaf rest _ =>
      exists suffix, leaves = leaf :: suffix /\ A.ParameterRun step rest suffix
  | _ => True
  end.
Proof.
  induction fuel as [|fuel IH]; intros step work leaves Hrun;
    cbn [P.next_with_fuel]; [exact I|].
  inversion Hrun as [w Hdone|w rest trace tail Hcontinue Htail|
    w leaf rest trace tail Hyield Htail]; subst.
  - rewrite Hdone. reflexivity.
  - rewrite Hcontinue. specialize (IH step rest leaves Htail).
    destruct (P.next_with_fuel step fuel rest); exact IH.
  - rewrite Hyield. exists tail. auto.
Qed.

Theorem successful_predicate_lookup_uses_the_same_source_roster :
  forall fuel store next_fuel work leaves matches found,
  A.ParameterRun (P.source_step store) work leaves ->
  F.plain store next_fuel (lookup_plain_using matches) fuel work None = Some found ->
  found = find (fun leaf => matches (L.leaf_name leaf)) leaves.
Proof.
  induction fuel as [|fuel IH]; intros store next_fuel work leaves matches found Hrun H;
    cbn [F.plain] in H; [discriminate|].
  unfold F.source_next in H.
  pose proof (source_run_splits_at_next_result next_fuel _ _ _ Hrun) as Hsplit.
  destruct (P.next_with_fuel (P.source_step store) next_fuel work) eqn:Hnext;
    try discriminate.
  - subst leaves. inversion H. reflexivity.
  - destruct Hsplit as [suffix [Hleaves Hsuffix]]. subst leaves.
    unfold lookup_plain_using in H. cbn [find].
    destruct (matches (L.leaf_name leaf)).
    + inversion H. reflexivity.
    + eapply IH; eassumption.
Qed.

Theorem successful_lookup_uses_the_same_source_roster :
  forall fuel store next_fuel work leaves query found,
  A.ParameterRun (P.source_step store) work leaves ->
  F.plain store next_fuel (lookup_plain query) fuel work None = Some found ->
  found = find (fun leaf => Nat.eqb query (L.leaf_name leaf)) leaves.
Proof.
  intros. eapply successful_predicate_lookup_uses_the_same_source_roster; eassumption.
Qed.

Fixpoint first_source_ordinal target optional index leaves :=
  match leaves with
  | [] => None
  | leaf :: rest =>
      if Nat.eqb (P.original_handle leaf) target
      then if Bool.eqb (P.is_optional leaf) optional then Some index else None
      else first_source_ordinal target optional (S index) rest
  end.

Theorem successful_ordinal_stops_at_first_identity :
  forall fuel store next_fuel work leaves target optional index result,
  A.ParameterRun (P.source_step store) work leaves ->
  F.plain store next_fuel (ordinal_plain target optional) fuel work (index, None) = Some result ->
  snd result = first_source_ordinal target optional index leaves.
Proof.
  induction fuel as [|fuel IH]; intros store next_fuel work leaves target optional index result Hrun H;
    cbn [F.plain] in H; [discriminate|].
  unfold F.source_next in H.
  pose proof (source_run_splits_at_next_result next_fuel _ _ _ Hrun) as Hsplit.
  destruct (P.next_with_fuel (P.source_step store) next_fuel work) eqn:Hnext;
    try discriminate.
  - subst leaves. inversion H. reflexivity.
  - destruct Hsplit as [suffix [Hleaves Hsuffix]]. subst leaves.
    unfold ordinal_plain in H. cbn [fst] in H. cbn [first_source_ordinal].
    destruct (Nat.eqb (P.original_handle leaf) target).
    + inversion H. reflexivity.
    + eapply IH; eassumption.
Qed.

Theorem owning_declarations_derive_source_parameters :
  forall C (admit : Site -> C -> option C) borrowed spelling_bytes store next_fuel root optional fuel context result,
  F.own (checked_next admit store next_fuel) (declaration_visit admit borrowed spelling_bytes)
    (checked_initial admit store root optional) fuel context [] = Some result ->
  exists leaves, A.SourceParameters store root optional leaves /\ result = map L.leaf_slot leaves.
Proof.
  intros. apply declaration_fold_preserves_source in H.
  apply successful_declaration_fold_yields_source_roster in H.
  destruct H as [leaves [Hrun Heq]]. exists leaves. split; assumption.
Qed.

End RewriteFieldLayoutCallbacks.
