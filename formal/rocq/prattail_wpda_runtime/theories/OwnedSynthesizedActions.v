From Stdlib Require Import List Arith Bool Lia.
From PrattailWpdaRuntime Require Import MonikerLeafOperations.
Import ListNotations.
Set Implicit Arguments.

Module OwnedSynthesizedActions.
Module L := KnownRosterLeaves.
Definition Name := @L.FreeName nat.
Definition Leaf := @L.LeafVariable nat.
Definition Path := list nat.
Definition Frames := list (list Name).

Inductive Role := VariableRole (home : nat)
  | ApplyRole (home domain : nat) | MApplyRole (home domain : nat)
  | LamRole (home : nat).
Definition role_eq_dec : forall x y : Role, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Record Receipt := receipt {
  owner : nat; category : nat; row : nat; authored : nat; role : Role
}.
Definition receipt_eq_dec : forall x y : Receipt, {x = y} + {x <> y}.
Proof. decide equality; try apply role_eq_dec; apply Nat.eq_dec. Defined.
Definition authorize (insertions : list Receipt) index supplied :=
  match nth_error insertions index with
  | Some actual => if receipt_eq_dec supplied actual then Some actual else None
  | None => None end.

Theorem authorized_role_is_the_exact_insertion : forall insertions index supplied actual,
  authorize insertions index supplied = Some actual ->
  nth_error insertions index = Some actual /\ supplied = actual.
Proof.
  intros insertions index supplied actual H. unfold authorize in H.
  destruct (nth_error insertions index) as [found|] eqn:E; try discriminate.
  destruct (receipt_eq_dec supplied found); inversion H; subst; auto.
Qed.

Theorem changed_role_cannot_use_another_receipt : forall insertions index supplied actual,
  nth_error insertions index = Some actual -> role supplied <> role actual ->
  authorize insertions index supplied = None.
Proof.
  intros. unfold authorize. rewrite H.
  destruct (receipt_eq_dec supplied actual); subst; [contradiction|reflexivity].
Qed.

Inductive Argument := Term (category handle : nat)
  | Terms (category : nat) (handles : list nat) | Pattern (names : list Name)
  | VariableInput (name : Name).
Inductive Constructed := CVariable (home : nat) (name : Name)
  | CApply (home domain function argument : nat)
  | CMApply (home domain function : nat) (arguments : list nat)
  | CLam (home : nat) (name : Name) (body : nat).
Definition construct selected args :=
  match selected, args with
  | VariableRole home, [VariableInput name] => Some (CVariable home name)
  | ApplyRole home domain, [Term fcat f; Term xcat x] =>
      if (fcat =? home) && (xcat =? domain)
      then Some (CApply home domain f x) else None
  | MApplyRole home domain, [Term fcat f; Terms xcat xs] =>
      if (fcat =? home) && (xcat =? domain)
      then Some (CMApply home domain f xs) else None
  | LamRole home, [Pattern [name]; Term bcat body] =>
      if bcat =? home then Some (CLam home name body) else None
  | _, _ => None end.
Definition retain_construction selected args :=
  option_map (fun value => (value, @None nat)) (construct selected args).

Theorem synthetic_construction_has_no_production : forall selected args value production,
  retain_construction selected args = Some (value, production) -> production = None.
Proof.
  intros. unfold retain_construction in H. destruct (construct selected args);
    inversion H; reflexivity.
Qed.
Theorem apply_keeps_both_ordered_children : forall home domain f x,
  construct (ApplyRole home domain) [Term home f; Term domain x] =
  Some (CApply home domain f x).
Proof. intros; simpl; now repeat rewrite Nat.eqb_refl. Qed.
Theorem mapply_keeps_the_complete_ordered_roster : forall home domain f xs,
  construct (MApplyRole home domain) [Term home f; Terms domain xs] =
  Some (CMApply home domain f xs).
Proof. intros; simpl; now repeat rewrite Nat.eqb_refl. Qed.
Theorem lam_keeps_actual_pattern_and_body : forall home name body,
  construct (LamRole home) [Pattern [name]; Term home body] =
  Some (CLam home name body).
Proof. intros; simpl; now rewrite Nat.eqb_refl. Qed.

Inductive Projection := SyntaxProjection | ValueProjection.
Inductive Field := Input (index : nat) | Text (index : nat) | EmptySequence | Unit.
Inductive Output := Child (handle : nat) (projection : Projection)
  | Captured (payload : nat) | EmptyOutput | UnitOutput | NativeOutput (payload : nat).
Definition project_field projection inputs captures field :=
  match field with
  | Input index => option_map (fun child => Child child projection) (nth_error inputs index)
  | Text index => option_map Captured (nth_error captures index)
  | EmptySequence => Some EmptyOutput
  | Unit => Some UnitOutput end.
Fixpoint project_fields projection inputs captures fields :=
  match fields with
  | [] => Some []
  | field :: rest =>
      match project_field projection inputs captures field,
            project_fields projection inputs captures rest with
      | Some value, Some values => Some (value :: values)
      | _, _ => None end end.

Theorem physical_fields_keep_the_exact_plan_positions : forall p inputs captures fields outputs,
  project_fields p inputs captures fields = Some outputs ->
  Forall2 (fun field output => project_field p inputs captures field = Some output)
    fields outputs.
Proof.
  intros p inputs captures fields. induction fields as [|f fs IH]; intros outputs H; simpl in H.
  - inversion H; constructor.
  - destruct (project_field p inputs captures f) eqn:E; try discriminate.
    destruct (project_fields p inputs captures fs) eqn:R; try discriminate.
    inversion H; subst. constructor; auto.
Qed.
Theorem reorder_repeat_drop_and_constants_use_the_original_plan : forall p a b discarded text,
  project_fields p [a;b;discarded] [text]
    [Input 1;Input 0;Input 1;Text 0;EmptySequence;Unit] =
  Some [Child b p;Child a p;Child b p;Captured text;EmptyOutput;UnitOutput].
Proof. reflexivity. Qed.
Theorem missing_input_refuses_the_complete_projection : forall p inputs captures fields index,
  In (Input index) fields -> nth_error inputs index = None ->
  project_fields p inputs captures fields = None.
Proof.
  intros p inputs captures fields. induction fields as [|f fs IH]; intros index Hin E;
    [contradiction|]. simpl. destruct Hin as [Eq|Hin].
  - subst f. unfold project_field. rewrite E. reflexivity.
  - rewrite (IH index Hin E). destruct (project_field p inputs captures f); reflexivity.
Qed.
Definition projected_action projection inputs captures fields native :=
  match project_fields projection inputs captures fields with
  | None => None
  | Some output => match projection, native with
      | ValueProjection, Some value => Some [NativeOutput value]
      | _, _ => Some output end end.
Theorem native_result_does_not_replace_syntax : forall inputs captures fields native,
  projected_action SyntaxProjection inputs captures fields native =
  project_fields SyntaxProjection inputs captures fields.
Proof. intros; unfold projected_action; destruct (project_fields _ _ _ _); reflexivity. Qed.
Theorem native_value_uses_its_distinct_projection : forall inputs captures fields value output,
  project_fields ValueProjection inputs captures fields = Some output ->
  projected_action ValueProjection inputs captures fields (Some value) = Some [NativeOutput value].
Proof. intros; unfold projected_action; now rewrite H. Qed.
Definition collection_projection {V E : Type}
  (normalize : list V -> option E) (raw : list V) :=
  option_map (fun normalized => (raw, normalized)) (normalize raw).
Theorem runtime_collection_uses_the_existing_normalized_result : forall V E normalize raw result,
  @collection_projection V E normalize raw = Some result ->
  fst result = raw /\ normalize raw = Some (snd result).
Proof.
  intros. unfold collection_projection in H. destruct (normalize raw) eqn:R;
    inversion H; subst; auto.
Qed.
Theorem equal_closed_observations_keep_collection_normalization : forall V K E
  (observe : V -> K) (normalize : list K -> option E) original retained,
  map observe retained = map observe original ->
  normalize (map observe retained) = normalize (map observe original).
Proof. intros; now rewrite H. Qed.

Fixpoint close_reference frames depth variable : Leaf :=
  match frames with
  | [] => variable
  | roster :: rest => close_reference rest (S depth) (L.reference_close depth roster variable)
  end.
Fixpoint close_checked maximum frames depth variable : option Leaf :=
  match frames with
  | [] => Some variable
  | roster :: rest => match L.checked_close maximum depth roster variable with
      | None => None
      | Some next => close_checked maximum rest (S depth) next end end.
Theorem closed_view_uses_the_original_leaf_worker : forall maximum frames depth variable result,
  close_checked maximum frames depth variable = Some result ->
  result = close_reference frames depth variable.
Proof.
  intros maximum frames. induction frames as [|roster rest IH]; intros depth variable result H;
    simpl in *.
  - now inversion H.
  - destruct (L.checked_close maximum depth roster variable) eqn:E; try discriminate.
    apply L.checked_close_success_matches_reference in E. subst.
    now apply IH in H.
Qed.

Inductive Payload := SourceChild (handle : nat) | BinderRoster (names : list Name)
  | SourceText (text : nat) | SourceAbsent.
Definition path_eq_dec := list_eq_dec Nat.eq_dec.
Fixpoint lookup_exact (path : Path) (arguments : list (Path * Payload)) :=
  match arguments with
  | [] => None
  | (candidate,payload) :: rest =>
      if path_eq_dec path candidate then Some payload else lookup_exact path rest end.
Fixpoint path_prefix prefix path := match prefix, path with
  | [], _ => true
  | a :: more, b :: rest => (a =? b) && path_prefix more rest
  | _, _ => false end.
Definition absent_prefix path arguments := existsb (fun entry =>
  match snd entry with SourceAbsent => path_prefix (fst entry) path | _ => false end) arguments.
Definition lookup path arguments := match lookup_exact path arguments with
  | Some payload => Some payload
  | None => if absent_prefix path arguments then Some SourceAbsent else None end.
Theorem exact_argument_precedes_optional_prefix : forall path arguments payload,
  lookup_exact path arguments = Some payload -> lookup path arguments = Some payload.
Proof. intros; unfold lookup; now rewrite H. Qed.
Theorem absent_optional_prefix_has_no_child : forall path arguments,
  lookup_exact path arguments = None -> absent_prefix path arguments = true ->
  lookup path arguments = Some SourceAbsent.
Proof. intros; unfold lookup; now rewrite H,H0. Qed.
Inductive Selection := SelectValue (path : Path)
  | SelectScope (binder body : Path) (multiple optional : bool).
Inductive ViewTask := Visit (handle : nat) (frames : Frames)
  | ScopeShape (pattern : list Name) (multiple : bool)
  | OptionalPresence (present : bool) | TokenText (text : nat).
Definition value_task frames payload := match payload with
  | SourceChild handle => Some [Visit handle frames]
  | SourceText text => Some [TokenText text]
  | _ => None end.
Definition scope_tasks frames (multiple optional : bool) binder body :=
  match binder, body with
  | BinderRoster roster, SourceChild child =>
      if multiple || (length roster =? 1)
      then Some ((if optional then [OptionalPresence true] else []) ++
        [ScopeShape roster multiple; Visit child (roster :: frames)])
      else None
  | SourceAbsent, SourceAbsent => if optional then Some [OptionalPresence false] else None
  | _, _ => None end.
Definition source_field_tasks arguments frames selected :=
  match selected with
  | SelectValue path => match lookup path arguments with
      | Some payload => value_task frames payload | None => None end
  | SelectScope binder body multiple optional =>
      match lookup binder arguments, lookup body arguments with
      | Some pattern, Some value => scope_tasks frames multiple optional pattern value
      | _, _ => None end end.
Definition selection_paths selected := match selected with
  | SelectValue path => [path]
  | SelectScope binder body _ _ => [binder;body] end.
Fixpoint read_paths arguments paths := match paths with
  | [] => Some []
  | path :: rest => match lookup path arguments, read_paths arguments rest with
      | Some payload, Some payloads => Some (payload :: payloads) | _, _ => None end end.
Definition original_selected_tasks arguments frames selected :=
  match read_paths arguments (selection_paths selected), selected with
  | Some [payload], SelectValue _ => value_task frames payload
  | Some [pattern;body], SelectScope _ _ multiple optional =>
      scope_tasks frames multiple optional pattern body
  | _, _ => None end.
Theorem source_schedule_is_the_exact_selected_field_schedule : forall args frames selected,
  source_field_tasks args frames selected = original_selected_tasks args frames selected.
Proof.
  intros args frames [path|binder body multiple optional];
    unfold source_field_tasks, original_selected_tasks; simpl.
  - destruct (lookup path args); reflexivity.
  - destruct (lookup binder args), (lookup body args); reflexivity.
Qed.
Theorem selected_value_keeps_its_inherited_frame : forall args frames path child,
  lookup path args = Some (SourceChild child) ->
  source_field_tasks args frames (SelectValue path) = Some [Visit child frames].
Proof. intros; unfold source_field_tasks; now rewrite H. Qed.
Theorem selected_scope_uses_its_exact_roster_and_body : forall args frames binder body roster child multiple,
  lookup binder args = Some (BinderRoster roster) ->
  lookup body args = Some (SourceChild child) ->
  multiple = true \/ length roster = 1 ->
  source_field_tasks args frames (SelectScope binder body multiple false) =
  Some [ScopeShape roster multiple; Visit child (roster :: frames)].
Proof.
  intros args frames binder body roster child multiple B T M.
  unfold source_field_tasks. rewrite B,T. unfold scope_tasks.
  destruct M as [->|M]; [reflexivity|rewrite M; destruct multiple; reflexivity].
Qed.
Theorem absent_scope_has_no_body_visit : forall args frames binder body,
  lookup binder args = Some SourceAbsent -> lookup body args = Some SourceAbsent ->
  source_field_tasks args frames (SelectScope binder body true true) =
  Some [OptionalPresence false].
Proof. intros; unfold source_field_tasks; now rewrite H,H0. Qed.
Fixpoint fields_tasks (one : Selection -> option (list ViewTask)) fields := match fields with
  | [] => Some []
  | field :: rest => match one field, fields_tasks one rest with
      | Some tasks, Some later => Some (tasks ++ later) | _, _ => None end end.
Theorem complete_source_schedule_preserves_order_and_multiplicity : forall args frames fields,
  fields_tasks (source_field_tasks args frames) fields =
  fields_tasks (original_selected_tasks args frames) fields.
Proof.
  intros args frames fields. induction fields; simpl; [reflexivity|].
  now rewrite source_schedule_is_the_exact_selected_field_schedule, IHfields.
Qed.
Definition cacheable frames := match frames : Frames with [] => true | _ => false end.
Theorem framed_body_does_not_use_pointer_only_cache : forall roster frames,
  cacheable (roster :: frames) = false.
Proof. reflexivity. Qed.

Inductive Handle := DynamicHandle (id : nat) | SourceHandle (id : nat).
Definition handle_eq_dec : forall x y : Handle, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Record LocalNode := local_node { child_handles : list Handle; retained_capacity : nat }.
Definition clone_handle (graph : Handle -> option LocalNode) (handle : Handle) := (graph, handle).
Theorem source_clone_preserves_graph_and_handle : forall graph handle,
  clone_handle graph handle = (graph,handle).
Proof. reflexivity. Qed.
Fixpoint heap_scan fuel (graph : Handle -> option LocalNode) pending seen weight :=
  match pending with
  | [] => Some (weight,seen)
  | handle :: rest => match fuel with
      | 0 => None
      | S remaining =>
          if in_dec handle_eq_dec handle seen
          then heap_scan remaining graph rest seen weight
          else match graph handle with
            | None => None
            | Some node => heap_scan remaining graph (child_handles node ++ rest)
                (handle :: seen) (weight + retained_capacity node) end end end.
Theorem shared_handle_adds_no_second_heap_charge : forall fuel graph handle rest seen weight,
  In handle seen -> heap_scan (S fuel) graph (handle :: rest) seen weight =
  heap_scan fuel graph rest seen weight.
Proof. intros; simpl; destruct (in_dec handle_eq_dec handle seen); tauto. Qed.
Theorem mixed_node_charges_capacity_and_queues_all_children : forall fuel graph handle rest seen weight node,
  ~ In handle seen -> graph handle = Some node ->
  heap_scan (S fuel) graph (handle :: rest) seen weight =
  heap_scan fuel graph (child_handles node ++ rest) (handle :: seen)
    (weight + retained_capacity node).
Proof. intros; simpl; destruct (in_dec handle_eq_dec handle seen); [contradiction|now rewrite H0]. Qed.
Theorem complete_heap_scan_keeps_unique_node_ownership : forall fuel graph pending seen weight final visited,
  NoDup seen -> heap_scan fuel graph pending seen weight = Some (final,visited) -> NoDup visited.
Proof.
  induction fuel as [|fuel IH]; intros graph pending seen weight final visited N H.
  - destruct pending; simpl in H; inversion H; subst; auto.
  - destruct pending as [|handle rest]; simpl in H; [inversion H; subst; auto|].
    destruct (in_dec handle_eq_dec handle seen).
    + eapply IH; eauto.
    + destruct (graph handle); try discriminate.
      eapply IH with (seen := handle :: seen); [constructor; assumption|exact H].
Qed.
Inductive Release := SharedOwner | UniqueOwner (children : list Handle).
Definition drop_step released pending := match released with
  | SharedOwner => pending
  | UniqueOwner children => children ++ pending end.
Theorem dropping_shared_source_does_not_visit_descendants : forall pending,
  drop_step SharedOwner pending = pending.
Proof. reflexivity. Qed.
Theorem unique_mixed_drop_only_schedules_detached_children : forall children pending,
  drop_step (UniqueOwner children) pending = children ++ pending.
Proof. reflexivity. Qed.

Definition publish {T : Type} budget charge (staged : option T) :=
  if charge <=? budget then staged else None.
Theorem refused_action_has_no_source_publication : forall T budget charge,
  @publish T budget charge None = None.
Proof. intros; unfold publish; destruct (charge <=? budget); reflexivity. Qed.
Theorem insufficient_admission_has_no_source_publication : forall T budget charge (staged : option T),
  budget < charge -> publish budget charge staged = None.
Proof. intros; unfold publish; apply Nat.leb_gt in H; now rewrite H. Qed.
Theorem successful_publication_keeps_the_complete_carrier : forall T budget charge (staged : option T) value,
  publish budget charge staged = Some value -> staged = Some value /\ charge <= budget.
Proof.
  intros; unfold publish in H. destruct (charge <=? budget) eqn:E; try discriminate.
  apply Nat.leb_le in E. auto.
Qed.
End OwnedSynthesizedActions.
