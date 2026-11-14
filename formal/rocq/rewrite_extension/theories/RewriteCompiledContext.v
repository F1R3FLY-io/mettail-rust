From Stdlib Require Import List Bool PeanoNat Lia.
Import ListNotations.

Module RewriteCompiledContext.

Inductive BindingRole := OrdinaryValue | EndpointFamily (graph : option nat).

Record Metadata := metadata {
  context_index : option nat;
  binding_role : BindingRole;
  dependency_scope : list nat;
  local_binder : bool
}.

Definition metadata_eq_dec (left right : Metadata) : {left = right} + {left <> right}.
Proof. repeat decide equality. Defined.

Definition lookup_update (lookup : nat -> option nat) name value :=
  fun query => if Nat.eqb query name then value else lookup query.

Record CompilerState := compiler_state {
  rows : list Metadata;
  lookup : nat -> option nat;
  active_scope : list nat;
  next_slot : nat
}.

Record SavedScope := saved_scope {
  saved_name : nat;
  saved_binding : option nat;
  saved_active : list nat
}.

Definition enter capacity name state :=
  if next_slot state <? capacity then
    Some (compiler_state
      (rows state ++ [metadata None OrdinaryValue (active_scope state) true])
      (lookup_update (lookup state) name (Some (next_slot state)))
      (active_scope state ++ [next_slot state]) (S (next_slot state)),
      saved_scope name (lookup state name) (active_scope state))
  else None.

Definition leave saved state :=
  compiler_state (rows state)
    (lookup_update (lookup state) (saved_name saved) (saved_binding saved))
    (saved_active saved) (next_slot state).

Definition declare position role state :=
  compiler_state
    (rows state ++ [metadata (Some position) role (active_scope state) false])
    (lookup state) (active_scope state) (S (next_slot state)).

Theorem declaration_records_the_actual_snapshot : forall position role state,
  rows (declare position role state) =
  rows state ++ [metadata (Some position) role (active_scope state) false].
Proof. reflexivity. Qed.

Theorem bounded_entry_preserves_earlier_rows : forall capacity name state inside saved,
  enter capacity name state = Some (inside, saved) ->
  rows inside = rows state ++ [metadata None OrdinaryValue (active_scope state) true] /\
  active_scope inside = active_scope state ++ [next_slot state] /\
  next_slot state < capacity /\ next_slot inside = S (next_slot state).
Proof.
  intros capacity name state inside saved H.
  unfold enter in H. destruct (next_slot state <? capacity) eqn:Hbound; try discriminate.
  inversion H; subst. simpl. apply Nat.ltb_lt in Hbound. auto.
Qed.

Theorem exhausted_entry_returns_no_state : forall capacity name state,
  capacity <= next_slot state -> enter capacity name state = None.
Proof.
  intros. unfold enter. apply Nat.ltb_ge in H. now rewrite H.
Qed.

Theorem leave_restores_the_shadowed_name : forall saved state,
  lookup (leave saved state) (saved_name saved) = saved_binding saved.
Proof. intros. unfold leave, lookup_update. simpl. now rewrite Nat.eqb_refl. Qed.

Theorem leave_preserves_other_body_bindings : forall saved state query,
  query <> saved_name saved -> lookup (leave saved state) query = lookup state query.
Proof.
  intros. unfold leave, lookup_update. simpl.
  apply Nat.eqb_neq in H. now rewrite H.
Qed.

Theorem leave_retains_body_rows_and_restores_only_the_scope : forall saved state,
  rows (leave saved state) = rows state /\
  next_slot (leave saved state) = next_slot state /\
  active_scope (leave saved state) = saved_active saved.
Proof. intros. repeat split. Qed.

Definition instantiated_allowance (ambient local : list nat) := ambient ++ local.

Theorem empty_local_snapshot_retains_ambient_dependencies : forall ambient,
  instantiated_allowance ambient [] = ambient.
Proof. intros. apply app_nil_r. Qed.

Record Frame := frame {
  frame_program : nat;
  frame_owner : nat;
  frame_slot : nat
}.

Definition same_frame program owner slot item :=
  (program =? frame_program item) && (owner =? frame_owner item) &&
  (slot =? frame_slot item).

Definition locally_bound is_local program owner slot frames :=
  is_local && existsb (same_frame program owner slot) frames.

Theorem local_occurrence_requires_its_exact_owner : forall is_local program owner slot frames,
  locally_bound is_local program owner slot frames = true <->
  is_local = true /\ exists item, In item frames /\
    frame_program item = program /\ frame_owner item = owner /\ frame_slot item = slot.
Proof.
  intros. unfold locally_bound. rewrite Bool.andb_true_iff, existsb_exists.
  split.
  - intros [Hlocal [item [Hin Hsame]]]. split; [exact Hlocal|]. exists item.
    unfold same_frame in Hsame. repeat rewrite Bool.andb_true_iff in Hsame.
    destruct Hsame as [[Hprogram Howner] Hslot].
    apply Nat.eqb_eq in Hprogram. apply Nat.eqb_eq in Howner. apply Nat.eqb_eq in Hslot.
    repeat split; auto.
  - intros [Hlocal [item [Hin [Hprogram [Howner Hslot]]]]].
    split; [exact Hlocal|]. exists item. split; [exact Hin|].
    unfold same_frame. rewrite Hprogram, Howner, Hslot, !Nat.eqb_refl. reflexivity.
Qed.

Theorem matched_binders_are_not_blanket_exempt : forall program owner slot frames,
  locally_bound false program owner slot frames = false.
Proof. reflexivity. Qed.

Theorem escaping_or_foreign_occurrence_remains_free : forall program owner slot frames,
  (forall item, In item frames ->
    frame_program item <> program \/ frame_owner item <> owner \/ frame_slot item <> slot) ->
  locally_bound true program owner slot frames = false.
Proof.
  intros program owner slot frames Houtside.
  destruct (locally_bound true program owner slot frames) eqn:Hbound; auto.
  apply local_occurrence_requires_its_exact_owner in Hbound.
  destruct Hbound as [_ [item [Hin [Hprogram [Howner Hslot]]]]].
  destruct (Houtside item Hin) as [H | [H | H]]; contradiction.
Qed.

Definition encode_option value :=
  match value with None => [0] | Some value => [1; value] end.

Definition decode_option words :=
  match words with
  | 0 :: rest => Some (None, rest)
  | 1 :: value :: rest => Some (Some value, rest)
  | _ => None
  end.

Definition encode_role role :=
  match role with OrdinaryValue => [0] | EndpointFamily graph => 1 :: encode_option graph end.

Definition decode_role words :=
  match words with
  | 0 :: rest => Some (OrdinaryValue, rest)
  | 1 :: rest =>
      match decode_option rest with
      | Some (graph, tail) => Some (EndpointFamily graph, tail)
      | None => None
      end
  | _ => None
  end.

Fixpoint read_scope slots count words :=
  match count, words with
  | 0, _ => Some ([], words)
  | S count, slot :: rest =>
      if slot <? slots then
        match read_scope slots count rest with
        | Some (scope, tail) => Some (slot :: scope, tail)
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition encode_metadata row :=
  encode_option (context_index row) ++ encode_role (binding_role row) ++
  [length (dependency_scope row)] ++ dependency_scope row ++
  [if local_binder row then 1 else 0].

Definition decode_metadata slots expected_count words :=
  match decode_option words with
  | Some (position, rest) =>
      match decode_role rest with
      | Some (role, count :: rest) =>
          if count =? expected_count then
            match read_scope slots count rest with
            | Some (scope, 0 :: tail) => Some (metadata position role scope false, tail)
            | Some (scope, 1 :: tail) => Some (metadata position role scope true, tail)
            | _ => None
            end
          else None
      | _ => None
      end
  | None => None
  end.

Lemma option_suffix_inverse : forall value tail,
  decode_option (encode_option value ++ tail) = Some (value, tail).
Proof. intros [value|] tail; reflexivity. Qed.

Lemma role_suffix_inverse : forall role tail,
  decode_role (encode_role role ++ tail) = Some (role, tail).
Proof. intros [|[graph|]] tail; reflexivity. Qed.

Lemma scope_suffix_inverse : forall slots scope tail,
  Forall (fun slot => slot < slots) scope ->
  read_scope slots (length scope) (scope ++ tail) = Some (scope, tail).
Proof.
  intros slots scope. induction scope as [|slot scope IH]; intros tail Hscope; simpl; auto.
  inversion Hscope; subst. assert (slot <? slots = true) by (apply Nat.ltb_lt; assumption).
  rewrite H, IH; auto.
Qed.

Theorem metadata_suffix_inverse : forall slots row tail,
  Forall (fun slot => slot < slots) (dependency_scope row) ->
  decode_metadata slots (length (dependency_scope row)) (encode_metadata row ++ tail) =
    Some (row, tail).
Proof.
  intros slots [position role scope is_local] tail Hscope.
  unfold encode_metadata, decode_metadata. simpl.
  repeat rewrite <- app_assoc. rewrite option_suffix_inverse, role_suffix_inverse. simpl.
  rewrite Nat.eqb_refl. repeat rewrite <- app_assoc.
  rewrite (scope_suffix_inverse slots scope ([if is_local then 1 else 0] ++ tail) Hscope).
  destruct is_local; reflexivity.
Qed.

Definition decode_checked_metadata slots expected words :=
  match decode_metadata slots (length (dependency_scope expected)) words with
  | Some (actual, tail) =>
      if metadata_eq_dec actual expected then Some (actual, tail) else None
  | None => None
  end.

Theorem checked_projection_returns_the_complete_source_row : forall slots expected words actual tail,
  decode_checked_metadata slots expected words = Some (actual, tail) -> actual = expected.
Proof.
  intros slots expected words actual tail H.
  unfold decode_checked_metadata in H.
  destruct (decode_metadata slots (length (dependency_scope expected)) words) as [[row rest]|]; try discriminate.
  destruct (metadata_eq_dec row expected); inversion H; subst; auto.
Qed.

Theorem checked_projection_accepts_the_exact_encoded_row : forall slots row tail,
  Forall (fun slot => slot < slots) (dependency_scope row) ->
  decode_checked_metadata slots row (encode_metadata row ++ tail) = Some (row, tail).
Proof.
  intros slots row tail Hscope. unfold decode_checked_metadata.
  rewrite metadata_suffix_inverse; auto.
  destruct (metadata_eq_dec row row); [reflexivity|contradiction].
Qed.

Theorem wrong_scope_count_refuses_before_reading_slots : forall slots position role count words expected_count,
  count <> expected_count ->
  decode_metadata slots expected_count
    (encode_option position ++ encode_role role ++ count :: words) = None.
Proof.
  intros. unfold decode_metadata. rewrite option_suffix_inverse, role_suffix_inverse.
  apply Nat.eqb_neq in H. now rewrite H.
Qed.

End RewriteCompiledContext.
