From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.

Module RewriteIndexedScopeSchedule.
Section Schedule.
Context {Pattern Body Operation Scope : Type}.
Variable enter_scope : Pattern -> Operation -> Operation.
Variable rebuild_scope : Pattern -> Body -> Scope.

Record Field := field {
  field_index : nat;
  body_category : nat;
  field_value : option (Pattern * Body)
}.
Record Frame := frame {
  frame_index : nat;
  frame_category : nat;
  body_slot : nat;
  saved_pattern : option Pattern
}.
Record Visit := visit {
  visit_index : nat;
  visit_category : nat;
  visit_slot : nat;
  visit_body : Body;
  visit_operation : Operation
}.

Definition prepare (parent : Operation) (next : nat) (source : Field)
    : Frame * option Visit * nat :=
  match field_value source with
  | None => (frame (field_index source) (body_category source) next None, None, next)
  | Some (pattern, body) =>
      (frame (field_index source) (body_category source) next (Some pattern),
       Some (visit (field_index source) (body_category source) next body
             (enter_scope pattern parent)), S next)
  end.

Definition assemble (saved : Frame) (read_body : nat -> option Body)
    : option (option Scope) * list nat :=
  match saved_pattern saved with
  | None => (Some None, [])
  | Some pattern =>
      (option_map (fun body => Some (rebuild_scope pattern body))
        (read_body (body_slot saved)), [body_slot saved])
  end.

Theorem absent_scope_has_no_body_work : forall parent next index category,
  prepare parent next (field index category None) =
    (frame index category next None, None, next).
Proof. reflexivity. Qed.

Theorem present_scope_retains_exact_coordinates_pattern_and_policy :
  forall parent next index category pattern body,
  prepare parent next (field index category (Some (pattern, body))) =
    (frame index category next (Some pattern),
     Some (visit index category next body (enter_scope pattern parent)), S next).
Proof. reflexivity. Qed.

Theorem absent_scope_never_reads_a_body_slot : forall index category slot read_body,
  assemble (frame index category slot None) read_body = (Some None, []).
Proof. reflexivity. Qed.

Theorem present_scope_rebuilds_the_saved_pattern_from_its_slot_once :
  forall index category slot pattern transformed read_body,
  read_body slot = Some transformed ->
  assemble (frame index category slot (Some pattern)) read_body =
    (Some (Some (rebuild_scope pattern transformed)), [slot]).
Proof. intros. unfold assemble; simpl. now rewrite H. Qed.

Theorem other_slots_cannot_change_scope_reconstruction :
  forall saved left right,
  left (body_slot saved) = right (body_slot saved) ->
  assemble saved left = assemble saved right.
Proof. intros. unfold assemble. destruct (saved_pattern saved); now rewrite ?H. Qed.

Theorem sibling_scopes_use_the_same_parent_operation :
  forall parent next left_index right_index left_category right_category
    left_pattern right_pattern left_body right_body,
  let '(_, _, after_left) := prepare parent next
    (field left_index left_category (Some (left_pattern, left_body))) in
  prepare parent after_left
    (field right_index right_category (Some (right_pattern, right_body))) =
    (frame right_index right_category (S next) (Some right_pattern),
     Some (visit right_index right_category (S next) right_body
       (enter_scope right_pattern parent)), S (S next)).
Proof. reflexivity. Qed.

Fixpoint prepare_fields (parent : Operation) (next : nat) (sources : list Field)
    : list Frame * list Visit * nat :=
  match sources with
  | [] => ([], [], next)
  | source :: rest =>
      let '(saved, body_visit, after) := prepare parent next source in
      let '(frames, visits, final) := prepare_fields parent after rest in
      (saved :: frames,
       match body_visit with None => visits | Some work => work :: visits end,
       final)
  end.

Fixpoint present_count (sources : list Field) : nat :=
  match sources with
  | [] => 0
  | source :: rest =>
      match field_value source with
      | None => present_count rest
      | Some _ => S (present_count rest)
      end
  end.

Theorem planned_body_slots_are_exact_and_consecutive :
  forall sources parent next frames visits final,
  prepare_fields parent next sources = (frames, visits, final) ->
  map visit_slot visits = seq next (present_count sources) /\
  final = next + present_count sources.
Proof.
  induction sources as [|[index category [ [pattern body] | ]] rest IH];
    intros parent next frames visits final H; cbn in H |- *.
  - inversion H; subst. split; [reflexivity|lia].
  - destruct (prepare_fields parent (S next) rest) as [[tail_frames tail_visits] tail_final] eqn:E.
    inversion H; subst. specialize (IH _ _ _ _ _ E). destruct IH as [Hslots Hend].
    simpl. split; [now rewrite Hslots|lia].
  - destruct (prepare_fields parent next rest) as [[tail_frames tail_visits] tail_final] eqn:E.
    inversion H; subst. exact (IH _ _ _ _ _ E).
Qed.

Theorem planned_body_slots_cannot_alias :
  forall sources parent next frames visits final,
  prepare_fields parent next sources = (frames, visits, final) ->
  NoDup (map visit_slot visits).
Proof.
  intros. apply planned_body_slots_are_exact_and_consecutive in H.
  destruct H as [Hslots _]. rewrite Hslots. apply seq_NoDup.
Qed.
End Schedule.
End RewriteIndexedScopeSchedule.
