From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.

Module RewriteScopeActionAssociation.
Definition Path := list nat.
Record Association := association { source_name : nat; action_path : Path }.
Definition matches name entries := filter (fun entry => Nat.eqb name (source_name entry)) entries.
Definition select name entries :=
  match matches name entries with [entry] => Some (action_path entry) | _ => None end.

Theorem a_selected_action_retains_its_exact_source_name_and_path : forall name entries path,
  select name entries = Some path ->
  exists entry, In entry entries /\ source_name entry = name /\ action_path entry = path.
Proof.
  intros name entries path H. unfold select in H.
  destruct (matches name entries) as [|entry rest] eqn:E; try discriminate.
  destruct rest; try discriminate. inversion H; subst.
  assert (Hin : In entry (matches name entries)) by (rewrite E; simpl; auto).
  unfold matches in Hin. apply filter_In in Hin. destruct Hin as [Hin Hname].
  apply Nat.eqb_eq in Hname. exists entry. repeat split; auto.
Qed.

Theorem ambiguous_source_actions_are_refused : forall name entries first second rest,
  matches name entries = first :: second :: rest -> select name entries = None.
Proof. intros. unfold select. now rewrite H. Qed.

Definition annotate {A : Type} (actions : list A) (entries : list Association) := (actions, entries).
Theorem annotations_preserve_every_existing_action_position : forall A (actions : list A) entries index,
  nth_error (fst (annotate actions entries)) index = nth_error actions index.
Proof. reflexivity. Qed.

Theorem optional_path_prefix_retains_the_original_coordinate : forall name entries prefix path,
  select name entries = Some path ->
  select name (map (fun entry => association (source_name entry) (prefix :: action_path entry)) entries) = Some (prefix :: path).
Proof.
  intros name entries prefix path H.
  assert (E : matches name (map (fun entry => association (source_name entry) (prefix :: action_path entry)) entries) =
      map (fun entry => association (source_name entry) (prefix :: action_path entry)) (matches name entries)).
  { clear H. unfold matches. induction entries as [|entry rest IH]; [reflexivity|].
    simpl. destruct (Nat.eqb name (source_name entry)); simpl; now rewrite IH. }
  unfold select in *. rewrite E.
  destruct (matches name entries) as [|entry rest]; try discriminate.
  destruct rest; try discriminate. inversion H; subst; reflexivity.
Qed.

Inductive Payload := Binder (names : list nat) | Body (category value : nat) | Other.
Record ScopeValue := scope_value { pattern : list nat; body_value : nat }.
Definition build_scope (optional multiple : bool) (category : nat) (binder body : option (option Payload)) :=
  match binder, body with
  | Some (Some (Binder names)), Some (Some (Body actual value)) =>
      if Nat.eqb actual category && (multiple || Nat.eqb (length names) 1)
      then Some (Some (scope_value names value)) else None
  | Some None, Some None => if optional then Some None else None
  | _, _ => None
  end.

Theorem absent_optional_performs_no_scope_construction : forall multiple category,
  build_scope true multiple category (Some None) (Some None) = Some None.
Proof. reflexivity. Qed.

Theorem present_scope_retains_its_own_pattern_and_body_once : forall optional multiple category names value,
  (multiple = true \/ length names = 1) ->
  build_scope optional multiple category (Some (Some (Binder names)))
    (Some (Some (Body category value))) = Some (Some (scope_value names value)).
Proof.
  intros optional multiple category names value H. unfold build_scope.
  rewrite Nat.eqb_refl. destruct H as [->|H]; simpl; [reflexivity|].
  rewrite H. destruct multiple; reflexivity.
Qed.

Theorem absent_required_and_mismatched_presence_are_refused : forall multiple category names value,
  build_scope false multiple category (Some None) (Some None) = None /\
  build_scope true multiple category (Some (Some (Binder names))) (Some None) = None /\
  build_scope true multiple category (Some None) (Some (Some (Body category value))) = None.
Proof. intros; repeat split; reflexivity. Qed.

Theorem wrong_body_category_and_single_binder_arity_are_refused : forall optional multiple category actual names value,
  actual <> category ->
  build_scope optional multiple category (Some (Some (Binder names)))
    (Some (Some (Body actual value))) = None.
Proof. intros. unfold build_scope. apply Nat.eqb_neq in H. now rewrite H. Qed.

Theorem single_binder_requires_exactly_one_name : forall optional category names value,
  length names <> 1 ->
  build_scope optional false category (Some (Some (Binder names)))
    (Some (Some (Body category value))) = None.
Proof. intros. unfold build_scope. rewrite Nat.eqb_refl. apply Nat.eqb_neq in H. now rewrite H. Qed.

Fixpoint assemble {F V : Type} (construct : F -> option V) (layout : list F) : option (list V) :=
  match layout with
  | [] => Some []
  | field :: rest => match construct field, assemble construct rest with
    | Some value, Some values => Some (value :: values)
    | _, _ => None
    end
  end.

Theorem successful_assembly_preserves_the_supplied_layout_order : forall F V construct (layout : list F) (values : list V),
  assemble construct layout = Some values ->
  Forall2 (fun field value => construct field = Some value) layout values.
Proof.
  intros F V construct layout. induction layout as [|field rest IH]; intros values H; simpl in H.
  - inversion H; constructor.
  - destruct (construct field) eqn:E, (assemble construct rest) eqn:R; try discriminate.
    inversion H; subst. constructor; auto.
Qed.

Theorem one_refused_field_prevents_publication_of_the_constructor : forall F V construct (layout : list F) field,
  In field layout -> construct field = (@None V) -> assemble construct layout = None.
Proof.
  intros F V construct layout. induction layout as [|first rest IH]; intros field Hin Hbad; [contradiction|].
  simpl. destruct Hin as [<-|Hin].
  - now rewrite Hbad.
  - rewrite (IH field Hin Hbad). destruct (construct first); reflexivity.
Qed.
End RewriteScopeActionAssociation.
