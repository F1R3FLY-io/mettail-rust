From Stdlib Require Import List Bool Arith.PeanoNat Lia.
From RuntimeGrammar Require Import TaggedReconstructionMachine TaggedNormalizationMachine.
From IndexedScope Require Import RewriteOptionalScopeCodec.
Import ListNotations.

Module RewriteIndexedScopeSegments.
Module R := TaggedReconstructionMachine.TaggedReconstructionMachine.
Module N := TaggedNormalizationMachine.TaggedNormalizationMachine.
Module C := RewriteOptionalScopeCodec.RewriteOptionalScopeCodec.

Record Descriptor := descriptor {
  logical_index : nat;
  domain_category : nat;
  body_category : nat;
  declared_multiple : bool;
  optional_scope : bool
}.
Record Present := present {
  pattern_handle : nat;
  marker_reference : nat;
  binder_arity : nat;
  body_reference : nat;
  body_children : list nat
}.
Definition binder_kind d arity :=
  if declared_multiple d then R.MultiBinder arity else R.SingleBinder.
Definition marker p := R.spine_node (R.BinderArityIdentity (binder_arity p)) [].
Definition body_node d p := R.spine_node (R.CategoryIdentity (body_category d)) (body_children p).
Definition source_admitted d value := match value with
  | None => optional_scope d = true
  | Some p => R.validate_binder_marker (binder_kind d (binder_arity p)) (marker p) = true
  end.

Record Segment := segment {
  physical : list R.SpineNode;
  producers : list R.Task;
  result_inputs : list (nat * nat)
}.
Definition shared s := R.producer_trace (producers s).
Definition scope_segment d value := match value with
  | None => segment [R.spine_node (R.FieldNoneIdentity (logical_index d)) []]
      [R.Produce (R.EmitAbsent (logical_index d))] []
  | Some p => segment [marker p; body_node d p]
      [R.Produce (R.Visit (body_category d) R.Required (body_reference p));
       R.Produce (R.DecodeBinder (binder_kind d (binder_arity p)) (marker_reference p))]
      [(body_category d, body_reference p)]
  end.

Theorem required_absence_cannot_be_admitted : forall d,
  optional_scope d = false -> ~ source_admitted d None.
Proof. intros d H E. unfold source_admitted in E. congruence. Qed.

Theorem present_scope_uses_exact_source_coordinates : forall d p,
  physical (scope_segment d (Some p)) = [marker p; body_node d p] /\
  producers (scope_segment d (Some p)) =
    [R.Produce (R.Visit (body_category d) R.Required (body_reference p));
     R.Produce (R.DecodeBinder (binder_kind d (binder_arity p)) (marker_reference p))] /\
  result_inputs (scope_segment d (Some p)) = [(body_category d, body_reference p)].
Proof. intros. repeat split; reflexivity. Qed.

Definition normalization_pattern d value := option_map (fun p =>
  (binder_kind d (binder_arity p), pattern_handle p)) value.

Theorem normalization_retains_pattern_without_equating_fresh_readback_identity : forall d p,
  normalization_pattern d (Some p) = Some (binder_kind d (binder_arity p), pattern_handle p) /\
  normalization_pattern d None = None.
Proof. intros. split; reflexivity. Qed.

Theorem admitted_scope_reuses_existing_marker_and_body_checks : forall d p,
  source_admitted d (Some p) ->
  R.validate_binder_marker (binder_kind d (binder_arity p)) (marker p) = true /\
  R.validate_required_field (R.CategoryField (body_category d) R.Required) (body_node d p) = true.
Proof. intros d p H. split; [exact H|]. simpl. apply Nat.eqb_refl. Qed.

Theorem an_admitted_single_scope_has_exactly_one_binder : forall d p,
  declared_multiple d = false -> source_admitted d (Some p) -> binder_arity p = 1.
Proof.
  intros d p Hmode H. unfold source_admitted, binder_kind, marker in H.
  rewrite Hmode in H. simpl in H. apply andb_true_iff in H as [H _].
  now apply Nat.eqb_eq in H.
Qed.

Theorem existing_local_checks_refuse_malformed_scope_segments :
  R.validate_binder_marker R.SingleBinder (R.spine_node (R.BinderArityIdentity 0) []) = false /\
  R.validate_binder_marker (R.MultiBinder 2) (R.spine_node (R.BinderArityIdentity 2) [9]) = false /\
  R.validate_required_field (R.CategoryField 7 R.Required)
    (R.spine_node (R.CategoryIdentity 8) []) = false /\
  R.validate_field (R.CategoryField 7 (R.Optional 3))
    (R.spine_node (R.FieldNoneIdentity 4) []) = false /\
  R.validate_field (R.CategoryField 7 (R.Optional 3))
    (R.spine_node (R.FieldNoneIdentity 3) [9]) = false.
Proof. repeat split; reflexivity. Qed.

Theorem declared_multiple_one_remains_multiple : forall index domain category optional,
  binder_kind (descriptor index domain category true optional) 1 = R.MultiBinder 1 /\
  binder_kind (descriptor index domain category true optional) 1 <>
    binder_kind (descriptor index domain category false optional) 1.
Proof. intros. split; [reflexivity|discriminate]. Qed.

Theorem declared_mode_keeps_the_existing_scope_round_trip : forall d p,
  let field := R.CanonicalBinder (binder_kind d (binder_arity p))
    (domain_category d) (binder_arity p) (body_reference p) in
  R.spine_decode field (R.spine_encode field) = Some field.
Proof. intros. apply R.spine_decode_encode. Qed.

Theorem absent_scope_retains_original_field_index : forall d,
  physical (scope_segment d None) = [R.spine_node (R.FieldNoneIdentity (logical_index d)) []] /\
  shared (scope_segment d None) = [R.ProducedAbsent (logical_index d)] /\
  result_inputs (scope_segment d None) = [].
Proof. intros. repeat split; reflexivity. Qed.

Theorem scope_segment_counts_are_distinct : forall d value,
  (length (physical (scope_segment d value)),
   length (shared (scope_segment d value)),
   length (result_inputs (scope_segment d value))) =
  match value with None => (1, 1, 0) | Some _ => (2, 2, 1) end.
Proof. intros d [p|]; reflexivity. Qed.

Definition optional_payload d value := option_map (fun p =>
  C.payload (domain_category d) (binder_arity p) (body_reference p)) value.

Theorem optional_scope_reuses_exact_reference_and_frame : forall d p frames,
  C.references (optional_payload d None) = [] /\
  C.body_environment frames (optional_payload d None) = None /\
  C.references (optional_payload d (Some p)) = [body_reference p] /\
  C.body_environment frames (optional_payload d (Some p)) =
    Some ((domain_category d, binder_arity p) :: frames).
Proof.
  intros. destruct (C.absence_has_no_reference_or_frame frames).
  destruct (C.presence_retains_exact_payload_and_adds_one_frame frames
    (C.payload (domain_category d) (binder_arity p) (body_reference p))).
  repeat split; assumption.
Qed.

Definition groups {A : Type} (observe : Segment -> list A) sources := concat (map observe sources).
Definition offset {A : Type} (observe : Segment -> list A) base prefix := base + length (groups observe prefix).

Lemma exact_interval : forall (A : Type) (prefix selected suffix : list A),
  firstn (length selected) (skipn (length prefix) (prefix ++ selected ++ suffix)) = selected /\
  skipn (length prefix + length selected) (prefix ++ selected ++ suffix) = suffix.
Proof.
  intros A prefix selected suffix.
  assert (Hskip : skipn (length prefix) (prefix ++ selected ++ suffix) = selected ++ suffix).
  { rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split.
  - rewrite Hskip, firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r.
  - rewrite skipn_app, skipn_all2 by lia.
    replace (length prefix + length selected - length prefix) with (length selected) by lia.
    simpl. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem every_field_starts_after_the_complete_previous_segments :
  forall (A : Type) (observe : Segment -> list A) prefix selected suffix,
  firstn (length (observe selected))
    (skipn (length (groups observe prefix)) (groups observe (prefix ++ selected :: suffix))) = observe selected /\
  skipn (length (groups observe prefix) + length (observe selected))
    (groups observe (prefix ++ selected :: suffix)) = groups observe suffix.
Proof.
  intros. unfold groups. rewrite map_app, concat_app. simpl. apply exact_interval.
Qed.

Theorem cursors_advance_by_segment_width_not_logical_index :
  forall (A : Type) (observe : Segment -> list A) base prefix selected,
  offset observe base (prefix ++ [selected]) = offset observe base prefix + length (observe selected).
Proof.
  intros. unfold offset, groups. rewrite map_app, concat_app. simpl.
  rewrite app_nil_r, length_app. lia.
Qed.

Theorem full_segments_consume_exactly_their_suffix :
  forall (A : Type) (observe : Segment -> list A) prefix sources suffix,
  firstn (length (groups observe sources))
    (skipn (length prefix) (prefix ++ groups observe sources ++ suffix)) = groups observe sources /\
  skipn (length prefix + length (groups observe sources))
    (prefix ++ groups observe sources ++ suffix) = suffix.
Proof. intros. apply exact_interval. Qed.

Theorem a_complete_cursor_rejects_surplus_or_missing_children : forall sources (actual : list R.SpineNode),
  length actual <> length (groups physical sources) ->
  Nat.eqb (length actual) (length (groups physical sources)) = false.
Proof. intros. apply Nat.eqb_neq. assumption. Qed.

Theorem fused_results_use_the_existing_exact_frame_interval :
  forall source slot prefix sources suffix,
  let frame := N.frame source slot (length prefix) (length (groups result_inputs sources)) in
  N.frame_in_bounds frame (prefix ++ groups result_inputs sources ++ suffix) /\
  N.frame_values frame (prefix ++ groups result_inputs sources ++ suffix) = groups result_inputs sources /\
  prefix ++ groups result_inputs sources ++ suffix =
    N.frame_prefix frame (prefix ++ groups result_inputs sources ++ suffix) ++
    N.frame_values frame (prefix ++ groups result_inputs sources ++ suffix) ++
    N.frame_suffix frame (prefix ++ groups result_inputs sources ++ suffix).
Proof.
  intros. cbn zeta. assert (Hbounds : N.frame_in_bounds
    (N.frame source slot (length prefix) (length (groups result_inputs sources)))
    (prefix ++ groups result_inputs sources ++ suffix)).
  { unfold N.frame_in_bounds. simpl. rewrite !length_app. lia. }
  split; [exact Hbounds|]. split.
  - unfold N.frame_values. simpl. apply (proj1 (exact_interval _ _ _ _)).
  - now apply N.frame_partition_recombines.
Qed.

Theorem shared_assembly_reuses_exact_suffix_and_prefix :
  forall sources category constructor kind (prefix inputs : list nat) result,
  length inputs = length (groups shared sources) ->
  let frame := R.frame category constructor (length prefix) (length (groups shared sources)) kind in
  R.assemble_values (prefix ++ inputs) frame result = Some (prefix ++ [result]).
Proof.
  intros sources category constructor kind prefix inputs result H. cbn zeta.
  unfold R.assemble_values. simpl. rewrite length_app, H, Nat.eqb_refl.
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. now rewrite app_nil_r.
Qed.

Theorem selected_scope_keeps_body_pattern_before_prefix_values : forall d p prefix,
  R.producer_trace (producers (scope_segment d (Some p)) ++ concat (map producers prefix)) =
    [R.ProducedCategory (body_category d);
     R.ProducedBinder (binder_kind d (binder_arity p))] ++
    R.producer_trace (concat (map producers prefix)).
Proof. intros. rewrite R.producer_trace_app. reflexivity. Qed.

Theorem selected_fused_body_is_after_prefix_results : forall prefix d p,
  nth_error (groups result_inputs prefix ++ result_inputs (scope_segment d (Some p)))
    (length (groups result_inputs prefix)) = Some (body_category d, body_reference p) /\
  firstn (length (groups result_inputs prefix))
    (groups result_inputs prefix ++ result_inputs (scope_segment d (Some p))) = groups result_inputs prefix.
Proof.
  intros. simpl. split.
  - rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r.
Qed.

Theorem selected_scope_shifts_prefix_sequence_base_by_two : forall d p prefix base,
  base + length (shared (scope_segment d (Some p))) + length (groups shared prefix) =
    base + 2 + length (groups shared prefix).
Proof. reflexivity. Qed.

Theorem multi_one_and_absent_have_different_segment_counts :
  let d := descriptor 3 8 7 true true in
  let p := present 40 80 1 90 [] in
  (length (physical (scope_segment d (Some p))), length (shared (scope_segment d (Some p))),
    length (result_inputs (scope_segment d (Some p)))) = (2, 2, 1) /\
  (length (physical (scope_segment d None)), length (shared (scope_segment d None)),
    length (result_inputs (scope_segment d None))) = (1, 1, 0) /\
  offset physical 0 [scope_segment d (Some p)] = 2 /\
  offset shared 5 [scope_segment d (Some p)] = 7 /\
  offset result_inputs 5 [scope_segment d (Some p)] = 6.
Proof. repeat split; reflexivity. Qed.
End RewriteIndexedScopeSegments.
