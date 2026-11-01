From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionPublication.
Import ListNotations.
Module V := RewriteProjectionPublication.RewriteProjectionPublication.
Module U := RewriteProjectionPublication.U.
Module B := RewriteProjectionPublication.B.
Module C := RewriteProjectionPublication.C.
Module M := RewriteProjectionPublication.M.
Module P := RewriteProjectionPublication.P.
Module R := RewriteProjectionPublication.R.

Module RewriteProjectionPreparation.

Inductive PreparationSite :=
| SourceRoots
| InitialParent (source : nat)
| InlineParent (source field : nat)
| FieldChildren (source field : nat)
| PairRoots (source field : nat)
| PairChildren (source field entry : nat)
| DynamicBytes (source : nat) (field : option nat)
| DynamicSegments (source : nat) (field : option nat).

Definition PreparationAllocations := PreparationSite -> nat -> bool.
Definition PreparationCall := (PreparationSite * nat)%type.

Inductive PreparationFailure :=
| PreparationLengthOverflow
| PreparationAllocationFailure (site : PreparationSite)
| PreparationFieldIndexFailure (field : nat)
| PreparationReferenceFailure (reference : nat)
| PreparationParentFailure (error : U.ProjectionFailure).

Inductive PreparationResult (X : Type) :=
| PreparationReady (value : X)
| PreparationRefused (error : PreparationFailure).
Arguments PreparationReady {X}.
Arguments PreparationRefused {X}.

Record LocalObservation (X : Type) := local_observation {
  attempted_calls : list PreparationCall;
  preparation_result : PreparationResult X
}.
Arguments local_observation {X}.
Arguments attempted_calls {X}.
Arguments preparation_result {X}.

Definition observe_reservation {X} (allocate : PreparationAllocations) site amount (value : X) :=
  local_observation [(site, amount)]
    (if allocate site amount then PreparationReady value else PreparationRefused (PreparationAllocationFailure site)).

Definition prepare_copy_bytes allocate site (bytes : B.Bytes) :=
  observe_reservation allocate site (length bytes) bytes.

Definition prepare_scope_bytes allocate site arity :=
  observe_reservation allocate site 4 (B.scope_bytes arity).

Definition prepare_variable_bytes ceiling allocate site variable :=
  match variable with
  | C.BoundVariable depth slot => observe_reservation allocate site 9 (B.variable_bytes variable)
  | C.FreeVariable identity =>
      match U.checked_add ceiling (length identity) 1 with
      | Some capacity => observe_reservation allocate site capacity (B.variable_bytes variable)
      | None => local_observation [] (PreparationRefused PreparationLengthOverflow)
      end
  end.

Definition prepare_single_segment allocate site (before : LocalObservation B.Bytes) :=
  match preparation_result before with
  | PreparationRefused error => local_observation (attempted_calls before) (PreparationRefused error)
  | PreparationReady bytes =>
      let segment := observe_reservation allocate site 1 [bytes] in
      local_observation (attempted_calls before ++ attempted_calls segment) (preparation_result segment)
  end.

Theorem every_reservation_records_its_actual_query_even_on_refusal : forall X allocate site amount (value : X),
  attempted_calls (observe_reservation allocate site amount value) = [(site, amount)].
Proof. reflexivity. Qed.

Theorem a_successful_reservation_retains_the_exact_existing_value : forall X allocate site amount (value result : X),
  preparation_result (observe_reservation allocate site amount value) = PreparationReady result <->
    allocate site amount = true /\ result = value.
Proof.
  intros. unfold observe_reservation. cbn [preparation_result].
  destruct (allocate site amount); split; intros H; try discriminate; intuition congruence.
Qed.

Theorem a_refused_reservation_retains_the_actual_site : forall X allocate site amount (value : X),
  allocate site amount = false ->
  preparation_result (observe_reservation allocate site amount value) = PreparationRefused (PreparationAllocationFailure site).
Proof. intros. unfold observe_reservation. cbn [preparation_result]. now rewrite H. Qed.

Theorem copying_bytes_requests_their_exact_length_and_preserves_their_contents : forall allocate site bytes,
  allocate site (length bytes) = true ->
  prepare_copy_bytes allocate site bytes = local_observation [(site, length bytes)] (PreparationReady bytes).
Proof. intros. unfold prepare_copy_bytes, observe_reservation. now rewrite H. Qed.

Theorem scope_preparation_uses_the_existing_four_byte_encoding : forall allocate site arity,
  allocate site 4 = true ->
  prepare_scope_bytes allocate site arity = local_observation [(site, 4)] (PreparationReady (B.scope_bytes arity)) /\
  length (B.scope_bytes arity) = 4.
Proof.
  intros. split; [unfold prepare_scope_bytes, observe_reservation; now rewrite H|].
  apply B.scope_arity_payload_has_exactly_four_bytes.
Qed.

Theorem bound_variable_preparation_uses_the_existing_nine_byte_encoding : forall ceiling allocate site depth slot,
  allocate site 9 = true ->
  prepare_variable_bytes ceiling allocate site (C.BoundVariable depth slot) =
    local_observation [(site, 9)] (PreparationReady (B.variable_bytes (C.BoundVariable depth slot))) /\
  length (B.variable_bytes (C.BoundVariable depth slot)) = 9.
Proof.
  intros. split.
  - change (observe_reservation allocate site 9 (B.variable_bytes (C.BoundVariable depth slot)) =
      local_observation [(site, 9)] (PreparationReady (B.variable_bytes (C.BoundVariable depth slot)))).
    unfold observe_reservation. now rewrite H.
  - apply B.bound_variable_payload_has_exactly_nine_bytes.
Qed.

Theorem free_variable_preparation_checks_the_complete_tagged_length : forall ceiling allocate site identity,
  length identity + 1 <= ceiling -> allocate site (length identity + 1) = true ->
  prepare_variable_bytes ceiling allocate site (C.FreeVariable identity) =
    local_observation [(site, length identity + 1)] (PreparationReady (B.variable_bytes (C.FreeVariable identity))) /\
  length (B.variable_bytes (C.FreeVariable identity)) = length identity + 1.
Proof.
  intros ceiling allocate site identity Hbound Hallocate. split.
  - cbn [prepare_variable_bytes]. rewrite U.a_representable_sum_passes_the_existing_overflow_check by exact Hbound.
    unfold observe_reservation. now rewrite Hallocate.
  - pose proof (proj2 (B.free_variable_payload_retains_the_tag_and_complete_identity identity)). lia.
Qed.

Theorem free_variable_length_overflow_precedes_every_allocation_call : forall ceiling allocate site identity,
  ceiling < length identity + 1 ->
  prepare_variable_bytes ceiling allocate site (C.FreeVariable identity) =
    local_observation [] (PreparationRefused PreparationLengthOverflow).
Proof.
  intros. cbn [prepare_variable_bytes]. unfold U.checked_add.
  destruct (Nat.leb_spec0 (length identity + 1) ceiling); [lia|reflexivity].
Qed.

Theorem failed_byte_preparation_prevents_the_segment_slot_call : forall allocate site before error,
  preparation_result before = PreparationRefused error ->
  prepare_single_segment allocate site before = local_observation (attempted_calls before) (PreparationRefused error).
Proof. intros. unfold prepare_single_segment. now rewrite H. Qed.

Theorem successful_byte_preparation_precedes_the_one_segment_slot_call : forall allocate site before bytes,
  preparation_result before = PreparationReady bytes ->
  attempted_calls (prepare_single_segment allocate site before) = attempted_calls before ++ [(site, 1)].
Proof. intros. unfold prepare_single_segment. rewrite H. reflexivity. Qed.

Theorem successful_segment_preparation_retains_exactly_the_owned_bytes : forall allocate site before bytes,
  preparation_result before = PreparationReady bytes -> allocate site 1 = true ->
  prepare_single_segment allocate site before =
    local_observation (attempted_calls before ++ [(site, 1)]) (PreparationReady [bytes]).
Proof. intros. unfold prepare_single_segment. rewrite H. unfold observe_reservation. now rewrite H0. Qed.

Theorem failed_segment_storage_preserves_the_prior_call_roster : forall allocate site before bytes,
  preparation_result before = PreparationReady bytes -> allocate site 1 = false ->
  prepare_single_segment allocate site before =
    local_observation (attempted_calls before ++ [(site, 1)]) (PreparationRefused (PreparationAllocationFailure site)).
Proof. intros. unfold prepare_single_segment. rewrite H. unfold observe_reservation. now rewrite H0. Qed.

Theorem copied_payload_preparation_succeeds_with_its_two_actual_allocations : forall allocate source field bytes,
  allocate (DynamicBytes source field) (length bytes) = true ->
  allocate (DynamicSegments source field) 1 = true ->
  prepare_single_segment allocate (DynamicSegments source field)
    (prepare_copy_bytes allocate (DynamicBytes source field) bytes) =
  local_observation [(DynamicBytes source field, length bytes); (DynamicSegments source field, 1)]
    (PreparationReady [bytes]).
Proof.
  intros. rewrite copying_bytes_requests_their_exact_length_and_preserves_their_contents by exact H.
  apply successful_segment_preparation_retains_exactly_the_owned_bytes; [reflexivity|exact H0].
Qed.

Example present_empty_bytes_still_attempt_copy_and_segment_storage :
  prepare_single_segment (fun _ _ => true) (DynamicSegments 2 (Some 3))
    (prepare_copy_bytes (fun _ _ => true) (DynamicBytes 2 (Some 3)) []) =
  local_observation [(DynamicBytes 2 (Some 3), 0); (DynamicSegments 2 (Some 3), 1)] (PreparationReady [[]]).
Proof. reflexivity. Qed.

Example a_failed_copy_stops_before_the_segment_storage_request :
  prepare_single_segment (fun _ _ => true) (DynamicSegments 2 None)
    (prepare_copy_bytes (fun _ _ => false) (DynamicBytes 2 None) []) =
  local_observation [(DynamicBytes 2 None, 0)] (PreparationRefused (PreparationAllocationFailure (DynamicBytes 2 None))).
Proof. reflexivity. Qed.

Example free_identity_length_overflow_has_no_allocation_roster :
  prepare_variable_bytes 2 (fun _ _ => true) (DynamicBytes 0 (Some 0)) (C.FreeVariable [1;2]) =
  local_observation [] (PreparationRefused PreparationLengthOverflow).
Proof. reflexivity. Qed.

Definition prepare_source_roots allocate count := observe_reservation allocate SourceRoots count tt.

Definition prepare_initial_parent ceiling allocate source fields :=
  match U.initial_parent_capacity ceiling fields with
  | Some capacity => observe_reservation allocate (InitialParent source) capacity capacity
  | None => local_observation [] (PreparationRefused PreparationLengthOverflow)
  end.

Definition prepare_field_index ceiling field :=
  local_observation []
    (if Nat.leb field ceiling then PreparationReady field else PreparationRefused (PreparationFieldIndexFailure field)).

Theorem source_root_storage_uses_the_actual_source_count : forall allocate count,
  allocate SourceRoots count = true ->
  prepare_source_roots allocate count = local_observation [(SourceRoots, count)] (PreparationReady tt).
Proof. intros. unfold prepare_source_roots, observe_reservation. now rewrite H. Qed.

Theorem initial_parent_storage_uses_the_existing_checked_double_capacity : forall ceiling allocate source fields,
  fields * 2 <= ceiling -> allocate (InitialParent source) (fields * 2) = true ->
  prepare_initial_parent ceiling allocate source fields =
    local_observation [(InitialParent source, fields * 2)] (PreparationReady (fields * 2)).
Proof.
  intros. unfold prepare_initial_parent, U.initial_parent_capacity.
  destruct (Nat.leb_spec0 (fields * 2) ceiling); [|lia]. unfold observe_reservation. now rewrite H0.
Qed.

Theorem initial_parent_capacity_overflow_prevents_its_allocation : forall ceiling allocate source fields,
  ceiling < fields * 2 ->
  prepare_initial_parent ceiling allocate source fields = local_observation [] (PreparationRefused PreparationLengthOverflow).
Proof.
  intros. unfold prepare_initial_parent, U.initial_parent_capacity.
  destruct (Nat.leb_spec0 (fields * 2) ceiling); [lia|reflexivity].
Qed.

Theorem an_existing_field_index_is_preserved_when_representable : forall ceiling field,
  field <= ceiling -> prepare_field_index ceiling field = local_observation [] (PreparationReady field).
Proof. intros. unfold prepare_field_index. destruct (Nat.leb_spec0 field ceiling); [reflexivity|lia]. Qed.

Theorem field_index_refusal_keeps_the_actual_index_and_has_no_allocation : forall ceiling field,
  ceiling < field ->
  prepare_field_index ceiling field = local_observation [] (PreparationRefused (PreparationFieldIndexFailure field)).
Proof. intros. unfold prepare_field_index. destruct (Nat.leb_spec0 field ceiling); [lia|reflexivity]. Qed.

Inductive ReferencesPreparationObserved (allocate : PreparationAllocations) site roots requested
    : LocalObservation (list nat) -> Prop :=
| references_storage_refused :
    allocate site (length requested) = false ->
    ReferencesPreparationObserved allocate site roots requested
      (local_observation [(site, length requested)] (PreparationRefused (PreparationAllocationFailure site)))
| references_lookup_refused : forall missing,
    allocate site (length requested) = true -> V.FirstMissingRoot roots requested missing ->
    ReferencesPreparationObserved allocate site roots requested
      (local_observation [(site, length requested)] (PreparationRefused (PreparationReferenceFailure missing)))
| references_prepared : forall resolved,
    allocate site (length requested) = true ->
    RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved ->
    ReferencesPreparationObserved allocate site roots requested
      (local_observation [(site, length requested)] (PreparationReady resolved)).

Theorem reference_preparation_has_a_total_local_observation : forall allocate site roots requested,
  exists observation, ReferencesPreparationObserved allocate site roots requested observation.
Proof.
  intros. destruct (allocate site (length requested)) eqn:Hallocate.
  - destruct (V.ordered_root_resolution_is_complete_or_has_a_first_missing_reference roots requested)
      as [[resolved Hresolved]|[missing Hmissing]].
    + eexists. apply references_prepared; eauto.
    + eexists. apply references_lookup_refused; eauto.
  - eexists. apply references_storage_refused; eauto.
Qed.

Theorem reference_preparation_has_one_determined_observation : forall allocate site roots requested left right,
  ReferencesPreparationObserved allocate site roots requested left ->
  ReferencesPreparationObserved allocate site roots requested right -> left = right.
Proof.
  intros allocate site roots requested left right Hleft Hright. destruct Hleft; inversion Hright; subst; try congruence.
  - f_equal. f_equal. f_equal. eapply V.the_first_missing_root_is_determined_by_the_existing_roster; eauto.
  - exfalso. eapply V.a_first_missing_root_excludes_complete_resolution; eauto.
  - exfalso. eapply V.a_first_missing_root_excludes_complete_resolution; eauto.
  - f_equal. f_equal. eapply R.remapped_children_are_determined; eauto.
Qed.

Theorem reference_storage_failure_precedes_the_first_lookup : forall allocate site roots requested observation,
  allocate site (length requested) = false ->
  ReferencesPreparationObserved allocate site roots requested observation ->
  observation = local_observation [(site, length requested)] (PreparationRefused (PreparationAllocationFailure site)).
Proof. intros. inversion H0; subst; congruence. Qed.

Theorem successful_reference_preparation_retains_requested_order_and_duplicates :
  forall allocate site roots requested calls resolved,
  ReferencesPreparationObserved allocate site roots requested (local_observation calls (PreparationReady resolved)) ->
  calls = [(site, length requested)] /\ length requested = length resolved /\
  forall position source, nth_error requested position = Some source ->
    exists target, nth_error resolved position = Some target /\ R.SourceRoots roots source = Some target.
Proof.
  intros. inversion H; subst. split; [reflexivity|].
  eapply R.root_resolution_preserves_requested_order_and_duplicates; eauto.
Qed.

Theorem available_reference_preparation_succeeds_from_its_actual_call : forall allocate site roots requested,
  allocate site (length requested) = true -> R.ReferencesAvailable (R.SourceRoots roots) requested ->
  exists resolved,
    ReferencesPreparationObserved allocate site roots requested
      (local_observation [(site, length requested)] (PreparationReady resolved)).
Proof.
  intros allocate site roots requested Hallocate Havailable.
  destruct (R.available_children_have_a_mapping _ _ Havailable) as [resolved Hresolved].
  exists resolved. apply references_prepared; assumption.
Qed.

Example duplicate_references_share_one_child_storage_request :
  ReferencesPreparationObserved (fun _ _ => true) (FieldChildren 2 3) [1;3] [1;1;0]
    (local_observation [(FieldChildren 2 3, 3)] (PreparationReady [3;3;1])).
Proof. apply references_prepared; [reflexivity|repeat constructor]. Qed.

Example child_storage_failure_precedes_a_missing_reference :
  ReferencesPreparationObserved (fun _ _ => false) (FieldChildren 2 3) [] [0]
    (local_observation [(FieldChildren 2 3, 1)] (PreparationRefused (PreparationAllocationFailure (FieldChildren 2 3)))).
Proof. apply references_storage_refused. reflexivity. Qed.

Example the_first_missing_child_reference_stops_the_existing_lookup_roster :
  ReferencesPreparationObserved (fun _ _ => true) (PairChildren 2 3 4) [1] [0;1]
    (local_observation [(PairChildren 2 3 4, 2)] (PreparationRefused (PreparationReferenceFailure 1))).
Proof.
  apply references_lookup_refused; [reflexivity|].
  exists [0], [1], []. split; [reflexivity|]. split; [repeat constructor|reflexivity].
Qed.

Definition prepare_direct_reference roots requested :=
  local_observation []
    (match R.SourceRoots roots requested with
     | Some resolved => PreparationReady resolved
     | None => PreparationRefused (PreparationReferenceFailure requested)
     end).

Theorem direct_reference_lookup_adds_no_allocation_request : forall roots requested,
  attempted_calls (prepare_direct_reference roots requested) = [].
Proof. reflexivity. Qed.

Theorem direct_reference_preparation_retains_the_exact_existing_mapping : forall roots requested resolved,
  R.SourceRoots roots requested = Some resolved ->
  prepare_direct_reference roots requested = local_observation [] (PreparationReady resolved).
Proof. intros. unfold prepare_direct_reference. now rewrite H. Qed.

Theorem direct_reference_failure_retains_the_requested_source_index : forall roots requested,
  R.SourceRoots roots requested = None ->
  prepare_direct_reference roots requested = local_observation [] (PreparationRefused (PreparationReferenceFailure requested)).
Proof. intros. unfold prepare_direct_reference. now rewrite H. Qed.

Definition prepare_inline_parent limits allocate source field used current additional :=
  match U.checked_parent_reservation limits used current additional (allocate (InlineParent source field) additional) with
  | U.ParentReserved pending =>
      local_observation [(InlineParent source field, additional)] (PreparationReady pending)
  | U.ParentRefused (U.AllocationFailure U.ParentChildrenSlots) =>
      local_observation [(InlineParent source field, additional)]
        (PreparationRefused (PreparationAllocationFailure (InlineParent source field)))
  | U.ParentRefused error => local_observation [] (PreparationRefused (PreparationParentFailure error))
  end.

Definition prepare_pathmap_parent limits allocate source field used current entries :=
  match U.checked_add (U.word_ceiling limits) entries 1 with
  | Some additional => prepare_inline_parent limits allocate source field used current additional
  | None => local_observation [] (PreparationRefused PreparationLengthOverflow)
  end.

Theorem inline_parent_preparation_reuses_the_existing_successful_reservation :
  forall limits allocate source field used current additional pending,
  U.checked_parent_reservation limits used current additional (allocate (InlineParent source field) additional) =
    U.ParentReserved pending ->
  prepare_inline_parent limits allocate source field used current additional =
    local_observation [(InlineParent source field, additional)] (PreparationReady pending).
Proof. intros. unfold prepare_inline_parent. now rewrite H. Qed.

Theorem inline_parent_preparation_requires_only_its_actual_additional_allocation :
  forall limits allocate source field used current additional,
  current + additional <= U.word_ceiling limits ->
  used + (current + additional) <= U.word_ceiling limits ->
  used + (current + additional) <= U.projected_child_limit limits ->
  allocate (InlineParent source field) additional = true ->
  prepare_inline_parent limits allocate source field used current additional =
    local_observation [(InlineParent source field, additional)] (PreparationReady (current + additional)).
Proof.
  intros. apply inline_parent_preparation_reuses_the_existing_successful_reservation.
  rewrite H2. apply U.parent_reservation_succeeds_at_exact_capacity_bounds; assumption.
Qed.

Theorem inline_parent_allocation_failure_retains_its_actual_source_and_field :
  forall limits allocate source field used current additional,
  U.checked_parent_reservation limits used current additional (allocate (InlineParent source field) additional) =
    U.ParentRefused (U.AllocationFailure U.ParentChildrenSlots) ->
  prepare_inline_parent limits allocate source field used current additional =
    local_observation [(InlineParent source field, additional)]
      (PreparationRefused (PreparationAllocationFailure (InlineParent source field))).
Proof. intros. unfold prepare_inline_parent. now rewrite H. Qed.

Theorem inline_parent_arithmetic_refusal_prevents_the_storage_request :
  forall limits allocate source field used current additional,
  U.checked_parent_reservation limits used current additional (allocate (InlineParent source field) additional) =
    U.ParentRefused U.WordOverflow ->
  prepare_inline_parent limits allocate source field used current additional =
    local_observation [] (PreparationRefused (PreparationParentFailure U.WordOverflow)).
Proof. intros. unfold prepare_inline_parent. now rewrite H. Qed.

Theorem inline_parent_limit_refusal_prevents_the_storage_request :
  forall limits allocate source field used current additional,
  U.checked_parent_reservation limits used current additional (allocate (InlineParent source field) additional) =
    U.ParentRefused U.ProjectedChildLimit ->
  prepare_inline_parent limits allocate source field used current additional =
    local_observation [] (PreparationRefused (PreparationParentFailure U.ProjectedChildLimit)).
Proof. intros. unfold prepare_inline_parent. now rewrite H. Qed.

Theorem pathmap_additional_capacity_checks_the_mode_slot_before_reservation :
  forall limits allocate source field used current entries,
  entries + 1 <= U.word_ceiling limits ->
  prepare_pathmap_parent limits allocate source field used current entries =
    prepare_inline_parent limits allocate source field used current (entries + 1).
Proof.
  intros. unfold prepare_pathmap_parent.
  now rewrite U.a_representable_sum_passes_the_existing_overflow_check by exact H.
Qed.

Theorem pathmap_mode_slot_overflow_prevents_the_parent_reservation :
  forall limits allocate source field used current entries,
  U.word_ceiling limits < entries + 1 ->
  prepare_pathmap_parent limits allocate source field used current entries =
    local_observation [] (PreparationRefused PreparationLengthOverflow).
Proof.
  intros. unfold prepare_pathmap_parent, U.checked_add.
  destruct (Nat.leb_spec0 (entries + 1) (U.word_ceiling limits)); [lia|reflexivity].
Qed.

Example an_empty_inline_field_still_attempts_its_zero_additional_reservation :
  prepare_inline_parent V.variable_scope_limits (fun _ _ => true) 0 0 0 0 0 =
    local_observation [(InlineParent 0 0, 0)] (PreparationReady 0).
Proof. reflexivity. Qed.

Example inline_reservation_limit_failure_precedes_its_allocator :
  prepare_inline_parent V.variable_scope_limits (fun _ _ => false) 0 0 3 0 1 =
    local_observation [] (PreparationRefused (PreparationParentFailure U.ProjectedChildLimit)).
Proof. reflexivity. Qed.

Example pathmap_capacity_includes_its_mode_slot :
  prepare_pathmap_parent V.variable_scope_limits (fun _ _ => true) 0 0 0 0 2 =
    local_observation [(InlineParent 0 0, 3)] (PreparationReady 3).
Proof. reflexivity. Qed.

Example a_missing_scope_body_needs_no_new_allocation_query :
  prepare_direct_reference [1] 1 =
    local_observation [] (PreparationRefused (PreparationReferenceFailure 1)).
Proof. reflexivity. Qed.

Theorem variable_byte_preparation_succeeds_from_its_exact_length_and_allocation :
  forall ceiling allocate site variable,
  length (B.variable_bytes variable) <= ceiling -> allocate site (length (B.variable_bytes variable)) = true ->
  prepare_variable_bytes ceiling allocate site variable =
    local_observation [(site, length (B.variable_bytes variable))] (PreparationReady (B.variable_bytes variable)).
Proof.
  intros ceiling allocate site [depth slot|identity] Hbound Hallocate.
  - rewrite B.bound_variable_payload_has_exactly_nine_bytes in Hallocate |- *.
    exact (proj1 (bound_variable_preparation_uses_the_existing_nine_byte_encoding _ _ _ _ _ Hallocate)).
  - pose proof (proj2 (B.free_variable_payload_retains_the_tag_and_complete_identity identity)) as Hlength.
    replace (length (B.variable_bytes (C.FreeVariable identity))) with (length identity + 1) in Hbound, Hallocate |- * by lia.
    exact (proj1 (free_variable_preparation_checks_the_complete_tagged_length _ _ _ _ Hbound Hallocate)).
Qed.

Theorem variable_payload_preparation_succeeds_with_its_two_actual_allocations :
  forall ceiling allocate source field variable,
  length (B.variable_bytes variable) <= ceiling ->
  allocate (DynamicBytes source field) (length (B.variable_bytes variable)) = true ->
  allocate (DynamicSegments source field) 1 = true ->
  prepare_single_segment allocate (DynamicSegments source field)
    (prepare_variable_bytes ceiling allocate (DynamicBytes source field) variable) =
  local_observation
    [(DynamicBytes source field, length (B.variable_bytes variable)); (DynamicSegments source field, 1)]
    (PreparationReady [B.variable_bytes variable]).
Proof.
  intros. rewrite variable_byte_preparation_succeeds_from_its_exact_length_and_allocation by assumption.
  apply successful_segment_preparation_retains_exactly_the_owned_bytes; [reflexivity|exact H1].
Qed.

Theorem scope_payload_preparation_succeeds_with_its_two_actual_allocations :
  forall allocate source field arity,
  allocate (DynamicBytes source field) 4 = true -> allocate (DynamicSegments source field) 1 = true ->
  prepare_single_segment allocate (DynamicSegments source field)
    (prepare_scope_bytes allocate (DynamicBytes source field) arity) =
  local_observation [(DynamicBytes source field, 4); (DynamicSegments source field, 1)]
    (PreparationReady [B.scope_bytes arity]).
Proof.
  intros. rewrite (proj1 (scope_preparation_uses_the_existing_four_byte_encoding _ _ _ H)).
  apply successful_segment_preparation_retains_exactly_the_owned_bytes; [reflexivity|exact H0].
Qed.

Definition observe_no_payload : LocalObservation (list B.Bytes) := local_observation [] (PreparationReady []).

Example absent_payload_has_no_copy_or_segment_allocation :
  attempted_calls observe_no_payload = [] /\ preparation_result observe_no_payload = PreparationReady [].
Proof. split; reflexivity. Qed.

Example a_failed_segment_request_retains_the_successful_variable_byte_call :
  prepare_single_segment (fun _ _ => false) (DynamicSegments 0 (Some 0))
    (prepare_variable_bytes 255 (fun _ _ => true) (DynamicBytes 0 (Some 0)) (C.BoundVariable 0 1)) =
  local_observation [(DynamicBytes 0 (Some 0), 9); (DynamicSegments 0 (Some 0), 1)]
    (PreparationRefused (PreparationAllocationFailure (DynamicSegments 0 (Some 0)))).
Proof. reflexivity. Qed.

Example the_existing_variable_and_scope_helpers_have_the_exact_preparation_calls :
  prepare_source_roots (fun _ _ => true) 2 = local_observation [(SourceRoots, 2)] (PreparationReady tt) /\
  prepare_initial_parent 255 (fun _ _ => true) 0 1 = local_observation [(InitialParent 0, 2)] (PreparationReady 2) /\
  prepare_single_segment (fun _ _ => true) (DynamicSegments 0 (Some 0))
    (prepare_variable_bytes 255 (fun _ _ => true) (DynamicBytes 0 (Some 0)) (C.BoundVariable 0 1)) =
    local_observation [(DynamicBytes 0 (Some 0), 9); (DynamicSegments 0 (Some 0), 1)]
      (PreparationReady [B.variable_bytes (C.BoundVariable 0 1)]) /\
  prepare_initial_parent 255 (fun _ _ => true) 1 1 = local_observation [(InitialParent 1, 2)] (PreparationReady 2) /\
  prepare_single_segment (fun _ _ => true) (DynamicSegments 1 (Some 0))
    (prepare_scope_bytes (fun _ _ => true) (DynamicBytes 1 (Some 0)) 2) =
    local_observation [(DynamicBytes 1 (Some 0), 4); (DynamicSegments 1 (Some 0), 1)]
      (PreparationReady [B.scope_bytes 2]) /\
  prepare_direct_reference [1] 0 = local_observation [] (PreparationReady 1).
Proof. repeat split; reflexivity. Qed.

Theorem inline_parent_storage_is_attempted_exactly_after_its_numeric_checks :
  forall limits allocate source field used current additional,
  attempted_calls (prepare_inline_parent limits allocate source field used current additional) =
    [(InlineParent source field, additional)] <->
  current + additional <= U.word_ceiling limits /\
  used + (current + additional) <= U.word_ceiling limits /\
  used + (current + additional) <= U.projected_child_limit limits.
Proof.
  intros. unfold prepare_inline_parent, U.checked_parent_reservation, U.checked_add.
  destruct (Nat.leb_spec0 (current + additional) (U.word_ceiling limits));
    [|cbn; split; intros H; [discriminate|lia]].
  destruct (Nat.leb_spec0 (used + (current + additional)) (U.word_ceiling limits));
    [|cbn; split; intros H; [discriminate|lia]].
  destruct (Nat.leb_spec0 (used + (current + additional)) (U.projected_child_limit limits));
    [|cbn; split; intros H; [discriminate|lia]].
  destruct (allocate (InlineParent source field) additional); cbn; split; intros; auto.
Qed.

End RewriteProjectionPreparation.
