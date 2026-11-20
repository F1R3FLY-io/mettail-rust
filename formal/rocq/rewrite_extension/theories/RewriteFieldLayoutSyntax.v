From Stdlib Require Import List Bool PeanoNat String.
From PrattailWpdaRuntime Require Import BinderRuleProjection.
From IntegratedRewrite Require Import RewriteOwnedFieldLayout RewriteFieldLayoutCompletion RewriteFieldLayoutCallbacks.
Import ListNotations.
Open Scope list_scope.
Module B := BinderRuleProjection.BinderRuleProjection.
Module P := RewriteConstructorArguments.Params.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module L := RewriteVariantFieldLayout.RewriteVariantFieldLayout.
Module O := RewriteOwnedFieldLayout.RewriteOwnedFieldLayout.
Module C := RewriteFieldLayoutCompletion.RewriteFieldLayoutCompletion.
Module K := RewriteFieldLayoutCallbacks.RewriteFieldLayoutCallbacks.
Module F := RewriteFieldLayoutFold.RewriteFieldLayoutFold.

Module RewriteFieldLayoutSyntax.

Definition Work := list (nat * nat * bool).
Definition State := (Work * list A.Slot)%type.

Definition schedule reader sequence optional : Work :=
  map (fun index => (sequence, index, optional))
    (seq 0 (B.syntax_len reader sequence)).

Definition spelling_lookup spelling selected name leaves :=
  match find (fun leaf => String.eqb (spelling name) (spelling (L.leaf_name leaf))) leaves with
  | None => None
  | Some leaf => if L.is_selected selected leaf then None else Some leaf
  end.

Definition named_slots spelling selected leaves name :=
  match spelling_lookup spelling selected name leaves with
  | Some leaf => [L.leaf_slot leaf]
  | None => []
  end.

Definition observe reader default_token selected leaves optional node (rest : Work) :=
  match node with
  | B.Literal _ => (rest, [])
  | B.Param name => (rest, named_slots (B.spelling reader) selected leaves name)
  | B.Token name bind =>
      (rest, [A.slot (match bind with Some bound => bound | None => default_token name end)
        (A.TokenTextSlot name) optional])
  | B.Guest open close bind kind =>
      (rest, [A.slot bind (A.GuestBodySlot open close kind) optional])
  | B.Op operation =>
      match B.operation_at reader operation with
      | B.Opt inner => (schedule reader inner true ++ rest, [])
      | B.Sep collection _ None => (rest, named_slots (B.spelling reader) selected leaves collection)
      | B.Sep _ _ (Some source) =>
          match B.operation_at reader source with
          | B.Map zip _ _ =>
              match B.operation_at reader zip with
              | B.Zip lhs _ => (rest, named_slots (B.spelling reader) selected leaves lhs)
              | _ => (rest, [])
              end
          | _ => (rest, [])
          end
      | _ => (rest, [])
      end
  end.

Definition syntax_step reader default_token selected leaves (state : State) : option State :=
  match fst state with
  | [] => Some state
  | (sequence, index, optional) :: rest =>
      match B.syntax_at reader sequence index with
      | None => None
      | Some node =>
          let '(work, additions) := observe reader default_token selected leaves optional node rest in
          Some (work, snd state ++ additions)
      end
  end.

Inductive SyntaxRun reader default_token selected leaves : State -> list A.Slot -> Prop :=
| syntax_done : forall slots,
    SyntaxRun reader default_token selected leaves ([], slots) slots
| syntax_more : forall work slots next result,
    work <> [] ->
    syntax_step reader default_token selected leaves (work, slots) = Some next ->
    SyntaxRun reader default_token selected leaves next result ->
    SyntaxRun reader default_token selected leaves (work, slots) result.

Lemma first_spelling_match_is_first_same_handle :
  forall leaves spelling name leaf,
  find (fun candidate => String.eqb (spelling name) (spelling (L.leaf_name candidate))) leaves = Some leaf ->
  find (fun candidate => Nat.eqb (L.leaf_name leaf) (L.leaf_name candidate)) leaves = Some leaf.
Proof.
  induction leaves as [|first rest IH]; intros spelling name leaf H; cbn in H; [discriminate|].
  destruct (String.eqb (spelling name) (spelling (L.leaf_name first))) eqn:Hfirst.
  - inversion H; subst leaf. cbn. now rewrite Nat.eqb_refl.
  - cbn. destruct (Nat.eqb (L.leaf_name leaf) (L.leaf_name first)) eqn:Hsame.
    + apply Nat.eqb_eq in Hsame.
      pose proof H as Hfound. apply find_some in Hfound. destruct Hfound as [_ Hmatch].
      rewrite Hsame, Hfirst in Hmatch. discriminate.
    + eapply IH. exact H.
Qed.

Lemma spelling_lookup_refines_existing_insertion :
  forall spelling selected leaves name leaf,
  spelling_lookup spelling selected name leaves = Some leaf ->
  L.lookup_leaf selected (L.leaf_name leaf) leaves = Some leaf.
Proof.
  intros spelling selected leaves name leaf H.
  unfold spelling_lookup in H.
  destruct (find (fun candidate => String.eqb (spelling name) (spelling (L.leaf_name candidate))) leaves)
    as [found|] eqn:Hfind; [|discriminate].
  destruct (L.is_selected selected found) eqn:Hselected; [discriminate|].
  inversion H; subst found.
  apply O.actual_lookup_refines_existing_success.
  unfold O.actual_lookup.
  rewrite (first_spelling_match_is_first_same_handle leaves spelling name leaf Hfind).
  now rewrite Hselected.
Qed.

Lemma named_slots_are_existing_insertions : forall spelling selected leaves name,
  L.ObservedWalk leaves selected (named_slots spelling selected leaves name).
Proof.
  intros. unfold named_slots.
  destruct (spelling_lookup spelling selected name leaves) as [leaf|] eqn:Hlookup.
  - constructor; [|constructor]. apply L.insert_parameter with (name := L.leaf_name leaf).
    now apply spelling_lookup_refines_existing_insertion in Hlookup.
  - constructor.
Qed.

Lemma observed_suffix_has_source_provenance :
  forall reader default_token selected leaves optional node rest,
  L.ObservedWalk leaves selected
    (snd (observe reader default_token selected leaves optional node rest)).
Proof.
  intros. destruct node; cbn [observe snd].
  - constructor.
  - apply named_slots_are_existing_insertions.
  - constructor; [apply L.insert_token|constructor].
  - constructor; [apply L.insert_guest|constructor].
  - destruct (B.operation_at reader operation) as
      [inner|collection separator source|source params body|lhs rhs|original];
      cbn [snd]; try constructor.
    destruct source as [source|]; [|apply named_slots_are_existing_insertions].
    destruct (B.operation_at reader source) as
      [inner|other_collection other_separator origin|zip params body|lhs rhs|original];
      cbn [snd]; try constructor.
    destruct (B.operation_at reader zip); cbn [snd]; try constructor.
    apply named_slots_are_existing_insertions.
Qed.

Theorem syntax_step_preserves_observed_walk :
  forall reader default_token selected leaves work slots next,
  L.ObservedWalk leaves selected slots ->
  syntax_step reader default_token selected leaves (work, slots) = Some next ->
  L.ObservedWalk leaves selected (snd next).
Proof.
  intros reader default_token selected leaves work slots next Hslots Hstep.
  destruct work as [|[[sequence index] optional] rest].
  - cbn [syntax_step fst snd] in Hstep. inversion Hstep. exact Hslots.
  - cbn [syntax_step fst snd] in Hstep.
    destruct (B.syntax_at reader sequence index) as [node|]; [|discriminate].
    destruct (observe reader default_token selected leaves optional node rest)
      as [work additions] eqn:Hobserve.
    inversion Hstep; subst. cbn [snd].
    apply Forall_app. split; [exact Hslots|].
    pose proof (observed_suffix_has_source_provenance
      reader default_token selected leaves optional node rest) as Hsuffix.
    now rewrite Hobserve in Hsuffix.
Qed.

Theorem finite_syntax_run_derives_observed_walk :
  forall reader default_token selected leaves state result,
  SyntaxRun reader default_token selected leaves state result ->
  L.ObservedWalk leaves selected (snd state) ->
  L.ObservedWalk leaves selected result.
Proof.
  intros reader default_token selected leaves state result Hrun.
  induction Hrun; intros Hslots; [exact Hslots|].
  apply IHHrun. eapply syntax_step_preserves_observed_walk; eauto.
Qed.

Lemma schedule_source_view_correspond :
  forall store sequence optional,
  schedule (B.view_reader (B.project_store store)) sequence optional =
  schedule (B.source_reader store) sequence optional.
Proof.
  intros. unfold schedule. now rewrite B.syntax_length_correspondence.
Qed.

Lemma observe_source_view_correspond :
  forall store default_token selected leaves optional node rest,
  observe (B.view_reader (B.project_store store)) default_token selected leaves optional node rest =
  observe (B.source_reader store) default_token selected leaves optional node rest.
Proof.
  intros. destruct node; cbn [observe]; try reflexivity.
  rewrite B.opaque_operations_correspond.
  change (B.operation_at (B.source_reader store) operation) with
    (B.project_operation operation (B.source_operations store operation)).
  destruct (B.source_operations store operation); cbn [B.project_operation].
  - now rewrite schedule_source_view_correspond.
  - destruct source; [|reflexivity].
    rewrite B.opaque_operations_correspond.
    change (B.operation_at (B.source_reader store) n) with
      (B.project_operation n (B.source_operations store n)).
    destruct (B.source_operations store n); cbn [B.project_operation]; try reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem syntax_step_source_view_correspond :
  forall store default_token selected leaves state,
  syntax_step (B.view_reader (B.project_store store)) default_token selected leaves state =
  syntax_step (B.source_reader store) default_token selected leaves state.
Proof.
  intros store default_token selected leaves [work slots].
  destruct work as [|[[sequence index] optional] rest]; [reflexivity|].
  cbn [syntax_step fst snd]. rewrite B.syntax_index_correspondence.
  destruct (B.syntax_at (B.source_reader store) sequence index); [|reflexivity].
  now rewrite observe_source_view_correspond.
Qed.

Theorem finite_run_source_view_correspond :
  forall store default_token selected leaves state result,
  SyntaxRun (B.view_reader (B.project_store store)) default_token selected leaves state result ->
  SyntaxRun (B.source_reader store) default_token selected leaves state result.
Proof.
  intros store default_token selected leaves state result Hrun.
  induction Hrun; [constructor|].
  econstructor; eauto. now rewrite <- syntax_step_source_view_correspond.
Qed.

Definition reached_keys slots :=
  fold_right (fun slot keys =>
    match A.slot_source slot with A.ParameterSlot handle => handle :: keys | _ => keys end)
    [] slots.

Theorem reached_keys_contain_exactly_syntax_parameters : forall slots handle,
  existsb (Nat.eqb handle) (reached_keys slots) = L.reached handle slots.
Proof.
  induction slots as [|slot rest IH]; intros handle; [reflexivity|].
  cbn [reached_keys fold_right]. unfold L.reached at 1. cbn [existsb].
  destruct (A.slot_source slot) eqn:Hsource; cbn [existsb].
  - rewrite IH. unfold L.has_origin. now rewrite Hsource.
  - rewrite IH. unfold L.has_origin. now rewrite Hsource.
  - rewrite IH. unfold L.has_origin. now rewrite Hsource.
Qed.

Theorem concrete_syntax_completion_has_existing_associations :
  forall store root leaves reader default_token sequence walk,
  A.SourceParameters store root false leaves ->
  L.ConsistentDeclarations leaves ->
  SyntaxRun reader default_token
    (L.select_top_scope store (P.source_parameters store root)) leaves
    (schedule reader sequence false, []) walk ->
  A.CompleteAssociations leaves
    (C.complete walk (L.select_top_scope store (P.source_parameters store root)) leaves).
Proof.
  intros store root leaves reader default_token sequence walk Hsource Hconsistent Hrun.
  rewrite (C.source_completion_is_existing_produced_layout _ _ _ _ Hsource Hconsistent).
  cbn [L.produced_layout].
  apply L.source_bound_completion_derives_both_argument_associations; try assumption.
  eapply finite_syntax_run_derives_observed_walk; [exact Hrun|constructor].
Qed.

Theorem concrete_syntax_completion_has_one_selected_scope :
  forall store root leaves reader default_token sequence walk scope,
  A.SourceParameters store root false leaves ->
  L.ConsistentDeclarations leaves ->
  L.select_top_scope store (P.source_parameters store root) = Some scope ->
  SyntaxRun reader default_token (Some scope) leaves
    (schedule reader sequence false, []) walk ->
  filter (L.has_origin (P.original_handle scope)) (C.complete walk (Some scope) leaves) =
    [L.leaf_slot scope].
Proof.
  intros store root leaves reader default_token sequence walk scope Hsource Hconsistent Hscope Hrun.
  rewrite <- Hscope at 1.
  rewrite (C.source_completion_is_existing_produced_layout _ _ _ _ Hsource Hconsistent).
  cbn [L.produced_layout]. rewrite Hscope.
  apply L.source_bound_completion_appends_the_selected_scope_once with (store := store) (root := root);
    try assumption.
  eapply finite_syntax_run_derives_observed_walk; [exact Hrun|constructor].
Qed.


Section CheckedSyntax.
Context {Ctx : Type}.
Variable admit : K.Site -> Ctx -> option Ctx.
Variable borrowed : nat -> bool.
Variable spelling_bytes : nat -> nat.
Variable reader : B.Reader.
Variable default_token : nat -> nat.
Variable store : P.SourceStore.
Variable root next_fuel fold_fuel : nat.
Variable leaves : list P.Leaf.
Variable selected : option P.Leaf.
Hypothesis source_roster : A.SourceParameters store root false leaves.

Definition spelling_matches query candidate :=
  String.eqb (B.spelling reader query) (B.spelling reader candidate).

Definition checked_lookup name context :=
  match K.checked_initial admit store root false context with
  | None => None
  | Some (work, after_initial) =>
      F.admitted (K.checked_next admit store next_fuel)
        (K.lookup_visit_using admit (spelling_matches name) (spelling_bytes name))
        fold_fuel after_initial work None
  end.

Lemma checked_lookup_retains_exact_source_match : forall name context found next,
  checked_lookup name context = Some (found, next) ->
  found = find (fun leaf => spelling_matches name (L.leaf_name leaf)) leaves.
Proof.
  intros name context found next H.
  unfold checked_lookup in H.
  destruct (K.checked_initial admit store root false context) as [[work initial]|] eqn:Hinitial;
    [|discriminate].
  assert (Hplain : F.plain store next_fuel (K.lookup_plain_using (spelling_matches name))
    fold_fuel work None = Some found).
  {
    eapply F.admitted_success_preserves_original_fold; try exact H.
    - intros. eapply K.checked_next_is_original; eassumption.
    - intros. eapply K.successful_guard_preserves_value; eassumption.
  }
  apply K.checked_initial_is_original in Hinitial. subst work.
  eapply K.successful_predicate_lookup_uses_the_same_source_roster; eassumption.
Qed.

Definition checked_emit (slot : A.Slot) context : option (list A.Slot * Ctx) :=
  K.guarded admit [K.ReserveSlots 1; K.PushSlot] [slot] context.

Lemma checked_emit_preserves_slot : forall slot context slots next,
  checked_emit slot context = Some (slots, next) -> slots = [slot].
Proof. intros. eapply K.successful_guard_preserves_value; exact H. Qed.

Definition selected_comparison leaf :=
  match selected with
  | None => []
  | Some scope => [K.ReadIdentity (P.original_handle scope);
      K.ReadIdentity (P.original_handle leaf); K.CompareIdentity]
  end.

Definition checked_named name context :=
  match K.check_sites admit (K.copy_sites borrowed spelling_bytes name) context with
  | None => None
  | Some after_copy =>
      match checked_lookup name after_copy with
      | None => None
      | Some (None, next) => Some ([], next)
      | Some (Some leaf, next) =>
          match K.check_sites admit (selected_comparison leaf) next with
          | None => None
          | Some after_compare =>
              if L.is_selected selected leaf then Some ([], after_compare)
              else checked_emit (L.leaf_slot leaf) after_compare
          end
      end
  end.

Lemma checked_named_is_original : forall name context slots next,
  checked_named name context = Some (slots, next) ->
  slots = named_slots (B.spelling reader) selected leaves name.
Proof.
  intros name context slots next H.
  unfold checked_named in H.
  destruct (K.check_sites admit (K.copy_sites borrowed spelling_bytes name) context) as [copied|];
    [|discriminate].
  destruct (checked_lookup name copied) as [[found after_lookup]|] eqn:Hlookup; [|discriminate].
  apply checked_lookup_retains_exact_source_match in Hlookup.
  unfold named_slots, spelling_lookup.
  change (find (fun leaf => String.eqb (B.spelling reader name)
    (B.spelling reader (L.leaf_name leaf))) leaves) with
    (find (fun leaf => spelling_matches name (L.leaf_name leaf)) leaves).
  rewrite <- Hlookup.
  destruct found as [leaf|]; [|inversion H; reflexivity].
  destruct (K.check_sites admit (selected_comparison leaf) after_lookup) as [compared|];
    [|discriminate].
  destruct (L.is_selected selected leaf); [inversion H; reflexivity|].
  now apply checked_emit_preserves_slot in H.
Qed.

Definition checked_capture name slot context :=
  match K.check_sites admit (K.copy_sites borrowed spelling_bytes name) context with
  | None => None
  | Some next => checked_emit slot next
  end.

Lemma checked_capture_preserves_slot : forall name slot context slots next,
  checked_capture name slot context = Some (slots, next) -> slots = [slot].
Proof.
  intros. unfold checked_capture in H.
  destruct (K.check_sites admit (K.copy_sites borrowed spelling_bytes name) context);
    [now apply checked_emit_preserves_slot in H|discriminate].
Qed.

Definition checked_default_token name optional context :=
  match admit (K.ReadSpelling name) context with
  | None => None
  | Some after_read =>
      match K.check_sites admit
        [K.CheckTextSize 6 (spelling_bytes name);
         K.ReserveText (6 + spelling_bytes name); K.CopyText 6; K.CopyText (spelling_bytes name)]
        after_read with
      | None => None
      | Some after_copy =>
          checked_emit (A.slot (default_token name) (A.TokenTextSlot name) optional) after_copy
      end
  end.

Lemma checked_default_token_preserves_slot : forall name optional context slots next,
  checked_default_token name optional context = Some (slots, next) ->
  slots = [A.slot (default_token name) (A.TokenTextSlot name) optional].
Proof.
  intros. unfold checked_default_token in H.
  destruct (admit (K.ReadSpelling name) context); [|discriminate].
  destruct (K.check_sites admit _ c); [now apply checked_emit_preserves_slot in H|discriminate].
Qed.

Definition checked_schedule sequence optional context :=
  match admit (K.ReadSyntaxLength sequence) context with
  | None => None
  | Some next =>
      K.guarded admit (K.ReserveWork (B.syntax_len reader sequence) ::
        map (fun index => K.PushWork sequence index optional)
          (rev (seq 0 (B.syntax_len reader sequence))))
        (schedule reader sequence optional) next
  end.

Lemma checked_schedule_preserves_order : forall sequence optional context work next,
  checked_schedule sequence optional context = Some (work, next) ->
  work = schedule reader sequence optional.
Proof.
  intros. unfold checked_schedule in H.
  destruct (admit (K.ReadSyntaxLength sequence) context); [|discriminate].
  eapply K.successful_guard_preserves_value; exact H.
Qed.

Definition with_rest (rest : Work) (result : option (list A.Slot * Ctx)) :=
  option_map (fun pair => ((rest, fst pair), snd pair)) result.

Definition checked_dispatch optional node rest context :=
  match node with
  | B.Literal _ => Some ((rest, []), context)
  | B.Param name => with_rest rest (checked_named name context)
  | B.Token name (Some bind) =>
      with_rest rest (checked_capture bind (A.slot bind (A.TokenTextSlot name) optional) context)
  | B.Token name None => with_rest rest (checked_default_token name optional context)
  | B.Guest open close bind kind =>
      with_rest rest (checked_capture bind (A.slot bind (A.GuestBodySlot open close kind) optional) context)
  | B.Op operation =>
      match admit (K.ReadOperation operation) context with
      | None => None
      | Some after_operation =>
          match B.operation_at reader operation with
          | B.Opt inner =>
              option_map (fun pair => ((fst pair ++ rest, []), snd pair))
                (checked_schedule inner true after_operation)
          | B.Sep collection _ None => with_rest rest (checked_named collection after_operation)
          | B.Sep _ _ (Some source) =>
              match admit (K.ReadMapZip source) after_operation with
              | None => None
              | Some after_map =>
                  match B.operation_at reader source with
                  | B.Map zip _ _ =>
                      match admit (K.ReadMapZip zip) after_map with
                      | None => None
                      | Some after_zip =>
                          match B.operation_at reader zip with
                          | B.Zip lhs _ => with_rest rest (checked_named lhs after_zip)
                          | _ => Some ((rest, []), after_zip)
                          end
                      end
                  | _ => Some ((rest, []), after_map)
                  end
              end
          | _ => Some ((rest, []), after_operation)
          end
      end
  end.

Ltac exact_named :=
  unfold with_rest in *;
  match goal with
  | H : context[checked_named ?name ?context] |- _ =>
      destruct (checked_named name context) as [[slots after_named]|] eqn:Hnamed;
      [|discriminate];
      apply checked_named_is_original in Hnamed;
      cbn in H; inversion H; subst; reflexivity
  end.

Ltac exact_capture :=
  unfold with_rest in *;
  match goal with
  | H : context[checked_capture ?name ?slot ?context] |- _ =>
      destruct (checked_capture name slot context) as [[slots after_capture]|] eqn:Hcapture;
      [|discriminate];
      apply checked_capture_preserves_slot in Hcapture;
      cbn in H; inversion H; subst; reflexivity
  end.

Theorem checked_dispatch_is_original : forall optional node rest context result next,
  checked_dispatch optional node rest context = Some (result, next) ->
  result = observe reader default_token selected leaves optional node rest.
Proof.
  intros optional node rest context result next H.
  destruct node; cbn [checked_dispatch observe] in H |- *.
  - inversion H. reflexivity.
  - exact_named.
  - destruct bind as [bind|].
    + exact_capture.
    + unfold with_rest in H.
      destruct (checked_default_token name optional context) as [[slots after_token]|] eqn:Htoken;
        [|discriminate].
      apply checked_default_token_preserves_slot in Htoken.
      cbn in H. inversion H; subst. reflexivity.
  - exact_capture.
  - destruct (admit (K.ReadOperation operation) context) as [after_operation|]; [|discriminate].
    destruct (B.operation_at reader operation) as
      [inner|collection separator source|map_source params body|lhs rhs|original].
    + destruct (checked_schedule inner true after_operation) as [[work after_schedule]|] eqn:Hschedule;
        [|discriminate].
      apply checked_schedule_preserves_order in Hschedule.
      cbn in H. inversion H; subst. reflexivity.
    + destruct source as [source|]; [|exact_named].
      destruct (admit (K.ReadMapZip source) after_operation) as [after_map|]; [|discriminate].
      destruct (B.operation_at reader source) as
        [inner|other_collection other_separator other_source|zip params body|lhs rhs|original];
        try (inversion H; reflexivity).
      destruct (admit (K.ReadMapZip zip) after_map) as [after_zip|]; [|discriminate].
      destruct (B.operation_at reader zip); try (inversion H; reflexivity).
      exact_named.
    + inversion H. reflexivity.
    + inversion H. reflexivity.
    + inversion H. reflexivity.
Qed.

Definition checked_syntax_step (state : State) context :=
  match fst state with
  | [] => Some (state, context)
  | (sequence, index, optional) :: rest =>
      match admit K.PopWork context with
      | None => None
      | Some after_pop =>
          match admit (K.ReadSyntaxIndex sequence index) after_pop with
          | None => None
          | Some after_read =>
              match B.syntax_at reader sequence index with
              | None => None
              | Some node =>
                  option_map (fun pair =>
                    ((fst (fst pair), snd state ++ snd (fst pair)), snd pair))
                    (checked_dispatch optional node rest after_read)
              end
          end
      end
  end.

Theorem checked_syntax_step_is_original : forall state context result next,
  checked_syntax_step state context = Some (result, next) ->
  syntax_step reader default_token selected leaves state = Some result.
Proof.
  intros [work slots] context result next H.
  destruct work as [|[[sequence index] optional] rest].
  - cbn [checked_syntax_step fst] in H. inversion H. reflexivity.
  - cbn [checked_syntax_step fst snd] in H.
    destruct (admit K.PopWork context) as [after_pop|]; [|discriminate].
    destruct (admit (K.ReadSyntaxIndex sequence index) after_pop) as [after_read|]; [|discriminate].
    cbn [syntax_step fst snd].
    destruct (B.syntax_at reader sequence index) as [node|]; [|discriminate].
    destruct (checked_dispatch optional node rest after_read)
      as [[[work additions] after_dispatch]|] eqn:Hdispatch; [|discriminate].
    apply checked_dispatch_is_original in Hdispatch.
    cbn in H. inversion H; subst result.
    rewrite <- Hdispatch. reflexivity.
Qed.

Inductive CheckedSyntaxRun : Ctx -> State -> list A.Slot -> Ctx -> Prop :=
| checked_done : forall context slots,
    CheckedSyntaxRun context ([], slots) slots context
| checked_more : forall context work slots next after_step result final_context,
    work <> [] ->
    checked_syntax_step (work, slots) context = Some (next, after_step) ->
    CheckedSyntaxRun after_step next result final_context ->
    CheckedSyntaxRun context (work, slots) result final_context.

Theorem checked_run_preserves_exact_syntax : forall context state result next,
  CheckedSyntaxRun context state result next ->
  SyntaxRun reader default_token selected leaves state result.
Proof.
  intros context state result next Hrun. induction Hrun; [constructor|].
  econstructor; eauto. eapply checked_syntax_step_is_original; eassumption.
Qed.

End CheckedSyntax.


Section CheckedCompletion.
Context {Ctx : Type}.
Variable admit : K.Site -> Ctx -> option Ctx.

Definition checked_completion_step frozen selected state leaf context :=
  match K.check_sites admit
    (match selected with
     | None => []
     | Some scope => [K.ReadIdentity (P.original_handle scope);
         K.ReadIdentity (P.original_handle leaf); K.CompareIdentity]
     end) context with
  | None => None
  | Some compared =>
      if L.is_selected selected leaf then
        K.guarded admit [K.SetTrailing] (fst state, Some (L.leaf_slot leaf)) compared
      else
        match K.check_sites admit
          [K.ReadIdentity (P.original_handle leaf); K.ContainsReached] compared with
        | None => None
        | Some checked =>
            if L.reached (P.original_handle leaf) frozen then Some (state, checked)
            else K.guarded admit [K.ReserveSlots 1; K.PushSlot]
              (fst state ++ [L.leaf_slot leaf], snd state) checked
        end
  end.

Lemma checked_completion_step_is_existing : forall frozen selected state leaf context result next,
  checked_completion_step frozen selected state leaf context = Some (result, next) ->
  result = C.completion_step frozen selected state leaf.
Proof.
  intros frozen selected [slots trailing] leaf context result next H.
  unfold checked_completion_step in H. unfold C.completion_step.
  destruct (K.check_sites admit _ context) as [compared|]; [|discriminate].
  destruct (L.is_selected selected leaf).
  - eapply K.successful_guard_preserves_value; exact H.
  - destruct (K.check_sites admit _ compared) as [checked|]; [|discriminate].
    destruct (L.reached (P.original_handle leaf) frozen).
    + inversion H. reflexivity.
    + eapply K.successful_guard_preserves_value; exact H.
Qed.

Fixpoint checked_completion_fold frozen selected leaves state context :=
  match leaves with
  | [] => Some (state, context)
  | leaf :: rest =>
      match checked_completion_step frozen selected state leaf context with
      | None => None
      | Some (result, next) => checked_completion_fold frozen selected rest result next
      end
  end.

Theorem checked_completion_fold_is_existing : forall leaves frozen selected state context result next,
  checked_completion_fold frozen selected leaves state context = Some (result, next) ->
  result = fold_left (C.completion_step frozen selected) leaves state.
Proof.
  induction leaves as [|leaf rest IH]; intros frozen selected state context result next H.
  - cbn in H. inversion H. reflexivity.
  - cbn [checked_completion_fold] in H.
    destruct (checked_completion_step frozen selected state leaf context)
      as [[step after_step]|] eqn:Hstep; [|discriminate].
    apply checked_completion_step_is_existing in Hstep.
    cbn [fold_left]. rewrite <- Hstep. eapply IH; exact H.
Qed.

Definition checked_publish state context :=
  K.guarded admit
    (match snd state with None => [] | Some _ => [K.ReserveSlots 1; K.PushSlot] end
      ++ [K.PublishLayout])
    (C.publish state) context.

Definition checked_complete frozen selected leaves context :=
  match checked_completion_fold frozen selected leaves (frozen, None) context with
  | None => None
  | Some (state, next) => checked_publish state next
  end.

Theorem checked_complete_publishes_exact_concrete_layout :
  forall frozen selected leaves context slots next,
  checked_complete frozen selected leaves context = Some (slots, next) ->
  slots = C.complete frozen selected leaves.
Proof.
  intros frozen selected leaves context slots next H.
  unfold checked_complete in H.
  destruct (checked_completion_fold frozen selected leaves (frozen, None) context)
    as [[state after_fold]|] eqn:Hfold; [|discriminate].
  apply checked_completion_fold_is_existing in Hfold.
  unfold checked_publish in H.
  apply K.successful_guard_preserves_value in H.
  unfold C.complete. now rewrite H, Hfold.
Qed.

Theorem refused_completion_publishes_no_layout :
  forall frozen selected leaves context,
  checked_completion_fold frozen selected leaves (frozen, None) context = None ->
  checked_complete frozen selected leaves context = None.
Proof. intros. unfold checked_complete. now rewrite H. Qed.

Theorem refused_publication_publishes_no_layout : forall state context,
  K.check_sites admit
    (match snd state with None => [] | Some _ => [K.ReserveSlots 1; K.PushSlot] end
      ++ [K.PublishLayout]) context = None ->
  checked_publish state context = None.
Proof. intros. unfold checked_publish, K.guarded. now rewrite H. Qed.

Theorem complete_checked_syntax_has_existing_associations :
  forall store root leaves reader default_token sequence walk context slots next,
  A.SourceParameters store root false leaves ->
  L.ConsistentDeclarations leaves ->
  SyntaxRun reader default_token
    (L.select_top_scope store (P.source_parameters store root)) leaves
    (schedule reader sequence false, []) walk ->
  checked_complete walk (L.select_top_scope store (P.source_parameters store root)) leaves context =
    Some (slots, next) ->
  slots = L.produced_layout true walk
    (L.select_top_scope store (P.source_parameters store root)) leaves /\
  A.CompleteAssociations leaves slots.
Proof.
  intros store root leaves reader default_token sequence walk context slots next
    Hsource Hconsistent Hrun Hresult.
  apply checked_complete_publishes_exact_concrete_layout in Hresult. subst slots.
  split.
  - now apply C.source_completion_is_existing_produced_layout.
  - eapply concrete_syntax_completion_has_existing_associations; eassumption.
Qed.

Definition checked_without_pattern (declarations : list A.Slot) context :=
  K.guarded admit [K.PublishLayout] declarations context.

Theorem checked_without_pattern_preserves_declarations :
  forall declarations context slots next,
  checked_without_pattern declarations context = Some (slots, next) -> slots = declarations.
Proof. intros. eapply K.successful_guard_preserves_value; exact H. Qed.

End CheckedCompletion.

End RewriteFieldLayoutSyntax.
