From Stdlib Require Import List Strings.Ascii NArith PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionArena.
Import ListNotations.
Module A := RewriteProjectionArena.RewriteProjectionArena.
Module M := RewriteProjectionArena.M.
Module E := RewriteProjectionArena.E.
Module Q := RewriteProjectionArena.Q.
Module B := RewriteProjectionArena.B.
Module P := RewriteProjectionArena.P.
Module C := RewriteProjectionArena.C.
Module R := RewriteProjectionArena.R.

Module RewriteProjectionResources.

Definition inline_projection (projection : P.FieldProjection) :=
  match projection with
  | P.ProjectInlineValueCollection _
  | P.ProjectInlinePairCollection _ _
  | P.ProjectInlinePathMap _ _ _ _ => true
  | _ => false
  end.

Theorem an_admitted_inline_projection_is_the_only_field :
  forall position width schema projection order,
  Q.SchemaCompatible position width schema projection order ->
  inline_projection projection = true -> position = 0 /\ width = 1.
Proof.
  intros position width schema projection order Hchecked Hinline.
  destruct projection; cbn [inline_projection] in Hinline; try discriminate;
    destruct schema; cbn [Q.SchemaCompatible] in Hchecked; try contradiction;
    repeat match goal with key : option nat |- _ => destruct key end;
    cbn [Q.SchemaCompatible] in Hchecked; tauto.
Qed.

Theorem a_noninline_field_has_at_most_two_parent_children :
  forall projection field base compiled,
  inline_projection projection = false ->
  P.compile_field base projection field = Some compiled ->
  length (P.compiled_parent_children compiled) <= 2.
Proof.
  intros projection field base compiled Hordinary Hcompile.
  destruct projection; cbn [inline_projection] in Hordinary; try discriminate;
    destruct field; cbn [P.compile_field] in Hcompile; try discriminate;
    repeat match type of Hcompile with
    | context [if ?test then _ else _] => destruct test eqn:?
    | context [match ?value with Some _ => _ | None => _ end] => destruct value eqn:?
    | context [let '(_, _) := ?pair in _] => destruct pair eqn:?
    end; cbn in Hcompile; try discriminate;
    inversion Hcompile; subst; cbn [P.compiled_parent_children length]; lia.
Qed.

Theorem ordinary_field_rosters_fit_the_existing_initial_parent_capacity :
  forall projections fields base nodes children,
  Forall (fun projection => inline_projection projection = false) projections ->
  P.compile_fields base projections fields = Some (nodes, children) ->
  length children <= 2 * length fields.
Proof.
  induction projections as [|projection projections IH]; intros [|field fields] base nodes children Hordinary Hcompile;
    cbn [P.compile_fields] in Hcompile; try discriminate.
  - inversion Hcompile; subst. cbn. lia.
  - inversion Hordinary as [|projection' projections' Hfirst Hrest]; subst.
    destruct (P.compile_field base projection field) as [compiled|] eqn:Hfield; try discriminate.
    destruct (P.compile_fields (base + length (P.compiled_field_nodes compiled)) projections fields)
      as [[later_nodes later_children]|] eqn:Hlater; try discriminate.
    inversion Hcompile; subst.
    pose proof (a_noninline_field_has_at_most_two_parent_children _ _ _ _ Hfirst Hfield).
    specialize (IH fields _ _ _ Hrest Hlater). rewrite length_app. cbn. lia.
Qed.

Theorem checked_fields_outside_a_singleton_row_are_noninline :
  forall schemas observations position width,
  Q.FieldsCompatible position width schemas observations -> width <> 1 ->
  Forall (fun observation => inline_projection (Q.observed_projection observation) = false) observations.
Proof.
  induction schemas as [|schema schemas IH]; intros [|observation observations] position width Hchecked Hwidth;
    cbn [Q.FieldsCompatible] in Hchecked; try contradiction; [constructor|].
  destruct Hchecked as [[Hfits [Htemplates [Hschema Hseparation]]] Hrest].
  constructor.
  - destruct (inline_projection (Q.observed_projection observation)) eqn:Hinline; [|reflexivity].
    destruct (an_admitted_inline_projection_is_the_only_field _ _ _ _ _ Hschema Hinline). contradiction.
  - eapply IH; eauto.
Qed.

Theorem an_admitted_nonsingleton_row_needs_no_additional_parent_capacity :
  forall schemas observations fields base nodes children,
  Q.FieldsCompatible 0 (length schemas) schemas observations ->
  length schemas <> 1 ->
  P.compile_fields base (map Q.observed_projection observations) fields = Some (nodes, children) ->
  length children <= 2 * length fields.
Proof.
  intros schemas observations fields base nodes children Hchecked Hwidth Hcompile.
  eapply ordinary_field_rosters_fit_the_existing_initial_parent_capacity; [|exact Hcompile].
  apply Forall_map. eapply checked_fields_outside_a_singleton_row_are_noninline; eauto.
Qed.

Lemma successful_value_references_keep_the_entry_count : forall entries references,
  P.value_references entries = Some references -> length references = length entries.
Proof.
  induction entries as [|entry entries IH]; intros references H;
    cbn [P.value_references] in H; [inversion H; reflexivity|].
  destruct entry; try discriminate.
  destruct (P.value_references entries) as [later|] eqn:Hlater; try discriminate.
  inversion H; subst. cbn. f_equal. eapply IH; eauto.
Qed.

Lemma successful_pathmap_set_references_keep_the_entry_count : forall entries references,
  P.pathmap_set_references entries = Some references -> length references = length entries.
Proof.
  induction entries as [|entry entries IH]; intros references H;
    cbn [P.pathmap_set_references] in H; [inversion H; reflexivity|].
  destruct entry; try discriminate.
  destruct (P.pathmap_set_references entries) as [later|] eqn:Hlater; try discriminate.
  inversion H; subst. cbn. f_equal. eapply IH; eauto.
Qed.

Definition inline_additional_children projection field :=
  match projection, field with
  | P.ProjectInlineValueCollection _, C.CollectionRefs _ entries
  | P.ProjectInlinePairCollection _ _, C.CollectionRefs _ entries => Some (length entries)
  | P.ProjectInlinePathMap _ _ _ _, C.PathMapRefs _ entries => Some (S (length entries))
  | _, _ => None
  end.

Theorem an_inline_field_reserves_its_exact_parent_child_roster :
  forall projection field base compiled,
  inline_projection projection = true ->
  P.compile_field base projection field = Some compiled ->
  inline_additional_children projection field = Some (length (P.compiled_parent_children compiled)).
Proof.
  intros projection field base compiled Hinline Hcompile.
  destruct projection; cbn [inline_projection] in Hinline; try discriminate;
    destruct field; cbn [P.compile_field] in Hcompile; try discriminate.
  - destruct (Nat.eqb n n0); try discriminate.
    destruct (P.value_references l) as [references|] eqn:Hreferences; try discriminate.
    inversion Hcompile; subst. cbn [inline_additional_children P.compiled_parent_children].
    f_equal. symmetry. eapply successful_value_references_keep_the_entry_count; eauto.
  - destruct (Nat.eqb n n0); try discriminate.
    destruct (P.compile_pair_entries base m l) as [[nodes roots]|] eqn:Hpairs; try discriminate.
    inversion Hcompile; subst. cbn [inline_additional_children P.compiled_parent_children].
    destruct (E.existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [_ [Hroots _]].
    rewrite Hroots, length_seq. reflexivity.
  - destruct p.
    + destruct l; try discriminate. inversion Hcompile; subst. reflexivity.
    + destruct (P.pathmap_set_references l) as [references|] eqn:Hreferences; try discriminate.
      inversion Hcompile; subst. cbn [inline_additional_children P.compiled_parent_children length].
      f_equal. f_equal. symmetry. eapply successful_pathmap_set_references_keep_the_entry_count; eauto.
    + destruct (P.compile_pathmap_pair_entries (S base) m2 l) as [[nodes roots]|] eqn:Hpairs; try discriminate.
      inversion Hcompile; subst. cbn [inline_additional_children P.compiled_parent_children length].
      destruct (E.existing_pathmap_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [_ [Hroots _]].
      rewrite Hroots, length_seq. reflexivity.
Qed.

Theorem singleton_field_compilation_retains_its_exact_child_roster :
  forall projection field base nodes children,
  P.compile_fields base [projection] [field] = Some (nodes, children) ->
  exists compiled, P.compile_field base projection field = Some compiled /\
    nodes = P.compiled_field_nodes compiled /\ children = P.compiled_parent_children compiled.
Proof.
  intros projection field base nodes children H.
  cbn [P.compile_fields] in H.
  destruct (P.compile_field base projection field) as [compiled|] eqn:Hfield; try discriminate.
  inversion H; subst. exists compiled. repeat rewrite app_nil_r. auto.
Qed.

Theorem every_admitted_row_has_the_existing_parent_capacity_strategy :
  forall schemas observations fields base nodes children,
  Q.FieldsCompatible 0 (length schemas) schemas observations ->
  length fields = length schemas ->
  P.compile_fields base (map Q.observed_projection observations) fields = Some (nodes, children) ->
  length children <= 2 * length fields \/
  exists schema observation field,
    schemas = [schema] /\ observations = [observation] /\ fields = [field] /\
    inline_projection (Q.observed_projection observation) = true /\
    inline_additional_children (Q.observed_projection observation) field = Some (length children).
Proof.
  intros schemas observations fields base nodes children Hchecked Hlength Hcompile.
  destruct (Nat.eq_dec (length schemas) 1) as [Hone|Hmany].
  2: { left. eapply an_admitted_nonsingleton_row_needs_no_additional_parent_capacity; eauto. }
  pose proof (Q.checked_field_rosters_have_equal_lengths _ _ _ _ Hchecked) as Hobservations.
  destruct schemas as [|schema [|next schemas]]; cbn [length] in Hone; try discriminate.
  destruct observations as [|observation [|next observations]]; cbn [length] in Hobservations; try discriminate.
  destruct fields as [|field [|next fields]]; cbn [length] in Hlength; try discriminate.
  destruct (inline_projection (Q.observed_projection observation)) eqn:Hinline.
  - right. exists schema, observation, field. repeat split; try reflexivity; try exact Hinline.
    destruct (singleton_field_compilation_retains_its_exact_child_roster _ _ _ _ _ Hcompile)
      as [compiled [Hfield [_ Hchildren]]]. subst children.
    eapply an_inline_field_reserves_its_exact_parent_child_roster; eauto.
  - left. eapply ordinary_field_rosters_fit_the_existing_initial_parent_capacity; [|exact Hcompile].
    constructor; [exact Hinline|constructor].
Qed.

Definition raw_payload_bytes (segments : list B.Bytes) :=
  fold_right (fun segment total => length segment + total) 0 segments.
Definition observation_children (observation : E.NodeObservation) := snd (fst observation).
Definition observation_segments (observation : E.NodeObservation) := snd (fst (fst observation)).
Definition observation_child_count observation := length (observation_children observation).
Definition observation_payload_bytes observation := raw_payload_bytes (observation_segments observation).
Definition arena_child_count (observations : list E.NodeObservation) :=
  fold_right (fun observation total => observation_child_count observation + total) 0 observations.
Definition arena_payload_bytes (observations : list E.NodeObservation) :=
  fold_right (fun observation total => observation_payload_bytes observation + total) 0 observations.

Theorem raw_payload_accounting_preserves_segment_concatenation : forall fixed dynamic,
  raw_payload_bytes (fixed ++ dynamic) = raw_payload_bytes fixed + raw_payload_bytes dynamic.
Proof. induction fixed; intros; unfold raw_payload_bytes in *; cbn; [reflexivity|rewrite IHfixed; lia]. Qed.

Theorem child_accounting_preserves_arena_concatenation : forall before later,
  arena_child_count (before ++ later) = arena_child_count before + arena_child_count later.
Proof. induction before; intros; unfold arena_child_count in *; cbn; [reflexivity|rewrite IHbefore; lia]. Qed.

Theorem raw_payload_accounting_preserves_arena_concatenation : forall before later,
  arena_payload_bytes (before ++ later) = arena_payload_bytes before + arena_payload_bytes later.
Proof. induction before; intros; unfold arena_payload_bytes in *; cbn; [reflexivity|rewrite IHbefore; lia]. Qed.

Theorem every_emitted_prefix_has_bounded_child_and_payload_totals : forall before later,
  arena_child_count before <= arena_child_count (before ++ later) /\
  arena_payload_bytes before <= arena_payload_bytes (before ++ later).
Proof.
  intros. rewrite child_accounting_preserves_arena_concatenation,
    raw_payload_accounting_preserves_arena_concatenation. lia.
Qed.

Theorem present_empty_payloads_consume_a_segment_without_payload_bytes :
  length ([[]] : list B.Bytes) = 1 /\ raw_payload_bytes [[]] = 0.
Proof. split; reflexivity. Qed.

Theorem raw_payload_accounting_excludes_segment_framing : forall segments,
  length (B.segment_bytes segments) = 8 * length segments + raw_payload_bytes segments.
Proof.
  induction segments as [|segment segments IH].
  - reflexivity.
  - change (length (RewriteProjectionBytes.M.frame segment ++ B.segment_bytes segments) =
      8 * S (length segments) + (length segment + raw_payload_bytes segments)).
    rewrite length_app, RewriteProjectionBytes.M.frame_length, IH. lia.
Qed.

Theorem raw_payload_accounting_excludes_discriminant_framing : forall discriminant segments,
  length (B.operator_bytes (discriminant, segments)) =
    12 + 8 * length segments + raw_payload_bytes segments.
Proof.
  intros. unfold B.operator_bytes. cbn [fst snd].
  rewrite length_app, RewriteProjectionBytes.M.frame_length,
    RewriteProjectionBytes.M.little_bytes_length, raw_payload_accounting_excludes_segment_framing. lia.
Qed.

Record ProjectionLimits := projection_limits {
  word_ceiling : nat;
  index_ceiling : nat;
  projected_node_limit : nat;
  projected_child_limit : nat;
  segment_count_limit : nat;
  segment_byte_limit : nat;
  projected_payload_limit : nat
}.

Definition checked_add ceiling left right :=
  if Nat.leb (left + right) ceiling then Some (left + right) else None.

Theorem a_successful_checked_sum_is_exact_and_representable : forall ceiling left right result,
  checked_add ceiling left right = Some result -> result = left + right /\ result <= ceiling.
Proof.
  intros ceiling left right result H. unfold checked_add in H.
  destruct (Nat.leb (left + right) ceiling) eqn:Hbound; try discriminate.
  inversion H; subst. apply Nat.leb_le in Hbound. auto.
Qed.

Theorem a_representable_sum_passes_the_existing_overflow_check : forall ceiling left right,
  left + right <= ceiling -> checked_add ceiling left right = Some (left + right).
Proof. intros. unfold checked_add. destruct (Nat.leb_spec0 (left + right) ceiling); [reflexivity|lia]. Qed.

Inductive PushAllocation := PayloadSegmentSlots | FixedSegmentBytes (position : nat) | NodeSlot | LabelBytes | ParentChildrenSlots.
Definition AllocationResults := PushAllocation -> nat -> bool.
Inductive ProjectionFailure := WordOverflow | ProjectedNodeLimit | ProjectedChildLimit
  | PayloadSegmentLimit | SegmentByteLimit | ProjectedPayloadLimit | ProjectedIndexLimit
  | AllocationFailure (site : PushAllocation).

Inductive PayloadResult := PayloadCharged (used : nat) | PayloadRefused (error : ProjectionFailure) (used : nat).

Definition charge_payload limits used bytes :=
  match checked_add (word_ceiling limits) used bytes with
  | None => PayloadRefused WordOverflow used
  | Some total =>
      if Nat.leb total (projected_payload_limit limits)
      then PayloadCharged total else PayloadRefused ProjectedPayloadLimit total
  end.

Theorem successful_payload_charge_is_exact_and_bounded : forall limits used bytes result,
  charge_payload limits used bytes = PayloadCharged result ->
  result = used + bytes /\ result <= word_ceiling limits /\ result <= projected_payload_limit limits.
Proof.
  intros limits used bytes result H. unfold charge_payload in H.
  destruct (checked_add (word_ceiling limits) used bytes) as [total|] eqn:Hsum; try discriminate.
  destruct (Nat.leb total (projected_payload_limit limits)) eqn:Hlimit; try discriminate.
  inversion H; subst. apply a_successful_checked_sum_is_exact_and_representable in Hsum.
  apply Nat.leb_le in Hlimit. tauto.
Qed.

Theorem payload_overflow_keeps_the_previous_private_counter : forall limits used bytes,
  word_ceiling limits < used + bytes -> charge_payload limits used bytes = PayloadRefused WordOverflow used.
Proof.
  intros. unfold charge_payload, checked_add.
  destruct (Nat.leb_spec0 (used + bytes) (word_ceiling limits)); [lia|reflexivity].
Qed.

Theorem payload_limit_refusal_retains_the_private_assignment : forall limits used bytes,
  used + bytes <= word_ceiling limits -> projected_payload_limit limits < used + bytes ->
  charge_payload limits used bytes = PayloadRefused ProjectedPayloadLimit (used + bytes).
Proof.
  intros. unfold charge_payload. rewrite a_representable_sum_passes_the_existing_overflow_check by assumption.
  destruct (Nat.leb_spec0 (used + bytes) (projected_payload_limit limits)); [lia|reflexivity].
Qed.

Fixpoint charge_segments (dynamic : bool) limits (allocate : AllocationResults)
    position used (segments : list B.Bytes) : PayloadResult :=
  match segments with
  | [] => PayloadCharged used
  | segment :: later =>
      if dynamic && negb (Nat.leb (length segment) (segment_byte_limit limits))
      then PayloadRefused SegmentByteLimit used
      else match charge_payload limits used (length segment) with
      | PayloadRefused error total => PayloadRefused error total
      | PayloadCharged total =>
          if dynamic || allocate (FixedSegmentBytes position) (length segment)
          then charge_segments dynamic limits allocate (S position) total later
          else PayloadRefused (AllocationFailure (FixedSegmentBytes position)) total
      end
  end.

Theorem successful_segment_charges_preserve_the_exact_raw_total :
  forall segments dynamic limits allocate position used result,
  charge_segments dynamic limits allocate position used segments = PayloadCharged result ->
  result = used + raw_payload_bytes segments.
Proof.
  induction segments as [|segment segments IH]; intros dynamic limits allocate position used result H.
  - cbn [charge_segments] in H. inversion H; subst. unfold raw_payload_bytes. cbn. lia.
  - cbn [charge_segments] in H.
    destruct (dynamic && negb (Nat.leb (length segment) (segment_byte_limit limits))); try discriminate.
    destruct (charge_payload limits used (length segment)) as [total|error total] eqn:Hcharge; try discriminate.
    destruct (dynamic || allocate (FixedSegmentBytes position) (length segment)); try discriminate.
    apply successful_payload_charge_is_exact_and_bounded in Hcharge.
    specialize (IH _ _ _ _ _ _ H). unfold raw_payload_bytes in *. cbn. lia.
Qed.

Theorem successful_segment_charges_preserve_counter_bounds :
  forall segments dynamic limits allocate position used result,
  used <= word_ceiling limits -> used <= projected_payload_limit limits ->
  charge_segments dynamic limits allocate position used segments = PayloadCharged result ->
  result <= word_ceiling limits /\ result <= projected_payload_limit limits.
Proof.
  induction segments as [|segment segments IH]; intros dynamic limits allocate position used result Hword Hlimit H.
  - cbn [charge_segments] in H. inversion H; subst. auto.
  - cbn [charge_segments] in H.
    destruct (dynamic && negb (Nat.leb (length segment) (segment_byte_limit limits))); try discriminate.
    destruct (charge_payload limits used (length segment)) as [total|error total] eqn:Hcharge; try discriminate.
    destruct (dynamic || allocate (FixedSegmentBytes position) (length segment)); try discriminate.
    apply successful_payload_charge_is_exact_and_bounded in Hcharge. destruct Hcharge as [_ [Hword' Hlimit']].
    eapply IH; eauto.
Qed.

Record BuilderState := builder_state {
  emitted_nodes : list E.NodeObservation;
  used_children : nat;
  used_payload_bytes : nat
}.
Definition CountersExact state :=
  used_children state = arena_child_count (emitted_nodes state) /\
  used_payload_bytes state = arena_payload_bytes (emitted_nodes state).

Inductive PushResult := NodePushed (index : nat) (state : BuilderState)
  | PushRefused (error : ProjectionFailure) (state : BuilderState).

Definition push_observation (template : B.OperatorObservation) dynamic children order : E.NodeObservation :=
  (B.materialize_segments (fst template) (snd template) dynamic, children, order).

Definition checked_push limits (allocate : AllocationResults) label_length
    (template : B.OperatorObservation) dynamic children order before :=
  let nodes := emitted_nodes before in
  let refused := fun error child_total payload_total =>
    PushRefused error (builder_state nodes child_total payload_total) in
  match checked_add (word_ceiling limits) (length nodes) 1 with
  | None => refused WordOverflow (used_children before) (used_payload_bytes before)
  | Some next_count =>
    if negb (Nat.leb next_count (projected_node_limit limits))
    then refused ProjectedNodeLimit (used_children before) (used_payload_bytes before)
    else match checked_add (word_ceiling limits) (used_children before) (length children) with
    | None => refused WordOverflow (used_children before) (used_payload_bytes before)
    | Some child_total =>
      if negb (Nat.leb child_total (projected_child_limit limits))
      then refused ProjectedChildLimit child_total (used_payload_bytes before)
      else match checked_add (word_ceiling limits) (length (snd template)) (length dynamic) with
      | None => refused WordOverflow child_total (used_payload_bytes before)
      | Some segment_count =>
        if negb (Nat.leb segment_count (segment_count_limit limits))
        then refused PayloadSegmentLimit child_total (used_payload_bytes before)
        else if negb (allocate PayloadSegmentSlots segment_count)
        then refused (AllocationFailure PayloadSegmentSlots) child_total (used_payload_bytes before)
        else match charge_segments false limits allocate 0 (used_payload_bytes before) (snd template) with
        | PayloadRefused error total => refused error child_total total
        | PayloadCharged fixed_total =>
          match charge_segments true limits allocate 0 fixed_total dynamic with
          | PayloadRefused error total => refused error child_total total
          | PayloadCharged total =>
            if negb (allocate NodeSlot 1)
            then refused (AllocationFailure NodeSlot) child_total total
            else if negb (Nat.leb (length nodes) (index_ceiling limits))
            then refused ProjectedIndexLimit child_total total
            else if negb (allocate LabelBytes label_length)
            then refused (AllocationFailure LabelBytes) child_total total
            else NodePushed (length nodes)
              (builder_state (nodes ++ [push_observation template dynamic children order]) child_total total)
          end
        end
      end
    end
  end.

Theorem a_refused_push_does_not_append_its_pending_node :
  forall limits allocate label_length template dynamic children order before error after,
  checked_push limits allocate label_length template dynamic children order before = PushRefused error after ->
  emitted_nodes after = emitted_nodes before.
Proof.
  intros limits allocate label_length template dynamic children order before error after H.
  unfold checked_push in H.
  repeat match type of H with
  | context [if ?test then _ else _] => destruct test eqn:?
  | context [match ?value with Some _ => _ | None => _ end] => destruct value eqn:?
  | context [match ?value with PayloadCharged _ => _ | PayloadRefused _ _ => _ end] => destruct value eqn:?
  end; inversion H; subst; reflexivity.
Qed.

Theorem a_successful_push_retains_the_exact_existing_observation_and_index :
  forall limits allocate label_length template dynamic children order before index after,
  checked_push limits allocate label_length template dynamic children order before = NodePushed index after ->
  index = length (emitted_nodes before) /\
  emitted_nodes after = emitted_nodes before ++ [push_observation template dynamic children order] /\
  used_children after = used_children before + length children /\
  used_payload_bytes after = used_payload_bytes before + raw_payload_bytes (snd template ++ dynamic) /\
  index <= index_ceiling limits /\
  length (emitted_nodes after) <= projected_node_limit limits /\
  used_children after <= projected_child_limit limits.
Proof.
  intros limits allocate label_length template dynamic children order before index after H.
  unfold checked_push in H.
  repeat match type of H with
  | context [if ?test then _ else _] => destruct test eqn:?
  | context [match ?value with Some _ => _ | None => _ end] => destruct value eqn:?
  | context [match ?value with PayloadCharged _ => _ | PayloadRefused _ _ => _ end] => destruct value eqn:?
  end; try discriminate.
  inversion H; subst.
  repeat match goal with Hsum : checked_add _ _ _ = Some _ |- _ =>
    apply a_successful_checked_sum_is_exact_and_representable in Hsum end.
  repeat match goal with Hcharge : charge_segments _ _ _ _ _ _ = PayloadCharged _ |- _ =>
    apply successful_segment_charges_preserve_the_exact_raw_total in Hcharge end.
  repeat match goal with Htest : negb (Nat.leb _ _) = false |- _ =>
    apply Bool.negb_false_iff in Htest; apply Nat.leb_le in Htest end.
  cbn [emitted_nodes used_children used_payload_bytes].
  rewrite raw_payload_accounting_preserves_segment_concatenation, length_app. cbn [length]. intuition lia.
Qed.

Theorem a_successful_push_preserves_exact_arena_counters :
  forall limits allocate label_length template dynamic children order before index after,
  CountersExact before ->
  checked_push limits allocate label_length template dynamic children order before = NodePushed index after ->
  CountersExact after.
Proof.
  intros limits allocate label_length template dynamic children order before index after [Hchildren Hpayload] Hpush.
  apply a_successful_push_retains_the_exact_existing_observation_and_index in Hpush.
  destruct Hpush as [_ [Hnodes [Hchildren' [Hpayload' _]]]].
  unfold CountersExact. rewrite Hnodes, Hchildren', Hpayload',
    child_accounting_preserves_arena_concatenation, raw_payload_accounting_preserves_arena_concatenation.
  rewrite Hchildren, Hpayload.
  unfold arena_child_count, arena_payload_bytes, observation_child_count, observation_payload_bytes,
    observation_children, observation_segments, push_observation, B.materialize_segments.
  cbn [fold_right fst snd]. split; lia.
Qed.

Theorem payload_charging_succeeds_at_both_exact_bounds : forall limits used bytes,
  used + bytes <= word_ceiling limits -> used + bytes <= projected_payload_limit limits ->
  charge_payload limits used bytes = PayloadCharged (used + bytes).
Proof.
  intros. unfold charge_payload. rewrite a_representable_sum_passes_the_existing_overflow_check by assumption.
  destruct (Nat.leb_spec0 (used + bytes) (projected_payload_limit limits)); [reflexivity|lia].
Qed.

Theorem segment_charging_succeeds_with_finite_sums_and_successful_copies :
  forall segments dynamic limits allocate position used,
  Forall (fun segment => length segment <= segment_byte_limit limits) segments ->
  used + raw_payload_bytes segments <= word_ceiling limits ->
  used + raw_payload_bytes segments <= projected_payload_limit limits ->
  (forall offset bytes, allocate (FixedSegmentBytes offset) bytes = true) ->
  charge_segments dynamic limits allocate position used segments = PayloadCharged (used + raw_payload_bytes segments).
Proof.
  induction segments as [|segment segments IH]; intros dynamic limits allocate position used Hsegments Hword Hlimit Hcopy.
  - cbn [charge_segments raw_payload_bytes fold_right]. now rewrite Nat.add_0_r.
  - inversion Hsegments as [|segment' segments' Hsegment Hrest]; subst.
    assert (Htotal : raw_payload_bytes (segment :: segments) = length segment + raw_payload_bytes segments) by reflexivity.
    rewrite Htotal in Hword, Hlimit |- *.
    cbn [charge_segments].
    assert (Htest : Nat.leb (length segment) (segment_byte_limit limits) = true) by (apply Nat.leb_le; exact Hsegment).
    rewrite Htest. cbn [negb]. rewrite Bool.andb_false_r.
    rewrite payload_charging_succeeds_at_both_exact_bounds by lia.
    rewrite Hcopy, Bool.orb_true_r.
    rewrite IH; try exact Hrest; try exact Hcopy; try lia.
    f_equal. lia.
Qed.

Theorem checked_push_succeeds_when_its_actual_checks_and_allocations_succeed :
  forall limits allocate label_length template dynamic children order before,
  length (emitted_nodes before) + 1 <= word_ceiling limits ->
  length (emitted_nodes before) + 1 <= projected_node_limit limits ->
  used_children before + length children <= word_ceiling limits ->
  used_children before + length children <= projected_child_limit limits ->
  length (snd template) + length dynamic <= word_ceiling limits ->
  length (snd template) + length dynamic <= segment_count_limit limits ->
  used_payload_bytes before + raw_payload_bytes (snd template ++ dynamic) <= word_ceiling limits ->
  used_payload_bytes before + raw_payload_bytes (snd template ++ dynamic) <= projected_payload_limit limits ->
  Forall (fun segment => length segment <= segment_byte_limit limits) (snd template ++ dynamic) ->
  length (emitted_nodes before) <= index_ceiling limits ->
  (forall site amount, allocate site amount = true) ->
  checked_push limits allocate label_length template dynamic children order before =
    NodePushed (length (emitted_nodes before))
      (builder_state (emitted_nodes before ++ [push_observation template dynamic children order])
        (used_children before + length children)
        (used_payload_bytes before + raw_payload_bytes (snd template ++ dynamic))).
Proof.
  intros limits allocate label_length template dynamic children order before
    Hnodeword Hnodelimit Hchildword Hchildlimit Hsegmentword Hsegmentlimit Hpayloadword Hpayloadlimit Hsegments Hindex Hallocate.
  rewrite raw_payload_accounting_preserves_segment_concatenation in Hpayloadword, Hpayloadlimit |- *.
  apply Forall_app in Hsegments. destruct Hsegments as [Hfixed Hdynamic].
  unfold checked_push.
  repeat rewrite a_representable_sum_passes_the_existing_overflow_check by assumption.
  assert (Hn : Nat.leb (length (emitted_nodes before) + 1) (projected_node_limit limits) = true) by (apply Nat.leb_le; assumption).
  assert (Hc : Nat.leb (used_children before + length children) (projected_child_limit limits) = true) by (apply Nat.leb_le; assumption).
  assert (Hs : Nat.leb (length (snd template) + length dynamic) (segment_count_limit limits) = true) by (apply Nat.leb_le; assumption).
  assert (Hi : Nat.leb (length (emitted_nodes before)) (index_ceiling limits) = true) by (apply Nat.leb_le; assumption).
  rewrite Hn, Hc, Hs, Hallocate. cbn [negb].
  rewrite segment_charging_succeeds_with_finite_sums_and_successful_copies; try exact Hfixed; try lia; try (intros; apply Hallocate).
  rewrite segment_charging_succeeds_with_finite_sums_and_successful_copies; try exact Hdynamic; try lia; try (intros; apply Hallocate).
  rewrite Hallocate, Hi, Hallocate. cbn [negb]. f_equal. f_equal. lia.
Qed.

Inductive ParentReservation := ParentReserved (pending : nat) | ParentRefused (error : ProjectionFailure).
Definition checked_parent_reservation limits used current additional (allocation_succeeds : bool) :=
  match checked_add (word_ceiling limits) current additional with
  | None => ParentRefused WordOverflow
  | Some pending =>
      match checked_add (word_ceiling limits) used pending with
      | None => ParentRefused WordOverflow
      | Some projected =>
          if negb (Nat.leb projected (projected_child_limit limits))
          then ParentRefused ProjectedChildLimit
          else if allocation_succeeds then ParentReserved pending
          else ParentRefused (AllocationFailure ParentChildrenSlots)
      end
  end.

Theorem successful_parent_reservation_checks_pending_children_without_charging_them :
  forall limits used current additional succeeds pending,
  checked_parent_reservation limits used current additional succeeds = ParentReserved pending ->
  pending = current + additional /\ pending <= word_ceiling limits /\
  used + pending <= word_ceiling limits /\ used + pending <= projected_child_limit limits /\ succeeds = true.
Proof.
  intros limits used current additional succeeds pending H. unfold checked_parent_reservation in H.
  destruct (checked_add (word_ceiling limits) current additional) as [next|] eqn:Hnext; try discriminate.
  destruct (checked_add (word_ceiling limits) used next) as [total|] eqn:Htotal; try discriminate.
  destruct (negb (Nat.leb total (projected_child_limit limits))) eqn:Hlimit; try discriminate.
  destruct succeeds; try discriminate. inversion H; subst.
  apply a_successful_checked_sum_is_exact_and_representable in Hnext, Htotal.
  apply Bool.negb_false_iff, Nat.leb_le in Hlimit. intuition lia.
Qed.

Theorem parent_reservation_succeeds_at_exact_capacity_bounds : forall limits used current additional,
  current + additional <= word_ceiling limits ->
  used + (current + additional) <= word_ceiling limits ->
  used + (current + additional) <= projected_child_limit limits ->
  checked_parent_reservation limits used current additional true = ParentReserved (current + additional).
Proof.
  intros. unfold checked_parent_reservation.
  repeat rewrite a_representable_sum_passes_the_existing_overflow_check by assumption.
  destruct (Nat.leb_spec0 (used + (current + additional)) (projected_child_limit limits)); [reflexivity|lia].
Qed.

Theorem every_reserved_parent_prefix_fits_the_successful_reservation :
  forall limits used current additional succeeds pending emitted_prefix,
  checked_parent_reservation limits used current additional succeeds = ParentReserved pending ->
  emitted_prefix <= additional -> current + emitted_prefix <= pending.
Proof.
  intros. apply successful_parent_reservation_checks_pending_children_without_charging_them in H. intuition lia.
Qed.

Definition all_push_allocations_succeed : AllocationResults := fun _ _ => true.
Definition finite_test_limits := projection_limits 255 3 4 8 3 8 16.
Definition finite_test_template : B.OperatorObservation := (7%N, [[ascii_of_nat 9]]).
Definition empty_builder := builder_state [] 0 0.

Example repeated_children_and_fixed_dynamic_payload_have_exact_counters :
  checked_push finite_test_limits all_push_allocations_succeed 4 finite_test_template
    [[ascii_of_nat 1; ascii_of_nat 2]] [0;0] false empty_builder =
  NodePushed 0 (builder_state
    [push_observation finite_test_template [[ascii_of_nat 1; ascii_of_nat 2]] [0;0] false] 2 3).
Proof. reflexivity. Qed.

Example a_late_label_failure_keeps_private_charges_without_appending :
  checked_push finite_test_limits (fun site _ => match site with LabelBytes => false | _ => true end)
    4 finite_test_template [[ascii_of_nat 1; ascii_of_nat 2]] [0;0] false empty_builder =
  PushRefused (AllocationFailure LabelBytes) (builder_state [] 2 3).
Proof. reflexivity. Qed.

Example a_payload_limit_failure_keeps_the_assigned_counter :
  checked_push (projection_limits 255 3 4 8 3 8 2) all_push_allocations_succeed
    4 finite_test_template [[ascii_of_nat 1; ascii_of_nat 2]] [0;0] false empty_builder =
  PushRefused ProjectedPayloadLimit (builder_state [] 2 3).
Proof. reflexivity. Qed.

Example the_last_representable_node_index_is_admitted :
  checked_push (projection_limits 255 0 1 0 0 0 0) all_push_allocations_succeed
    1 (0%N, []) [] [] false empty_builder =
  NodePushed 0 (builder_state [push_observation (0%N, []) [] [] false] 0 0).
Proof. reflexivity. Qed.

Example parent_reservation_does_not_preapprove_later_auxiliary_children :
  checked_parent_reservation finite_test_limits 0 0 8 true = ParentReserved 8 /\
  checked_parent_reservation finite_test_limits 2 0 8 true = ParentRefused ProjectedChildLimit.
Proof. split; reflexivity. Qed.

Theorem a_materialized_node_uses_the_same_successful_push_observation :
  forall template tokens segments node observation,
  E.NodeMaterializes template tokens segments node observation ->
  observation = push_observation template segments (P.machine_node_children node) (P.machine_node_canonicalize node).
Proof. intros template tokens segments node observation [_ H]. exact H. Qed.

Theorem materialization_preserves_the_actual_child_occurrence_count :
  forall template tokens segments node observation,
  E.NodeMaterializes template tokens segments node observation ->
  observation_child_count observation = length (P.machine_node_children node) /\
  observation_payload_bytes observation = raw_payload_bytes (snd template ++ segments).
Proof.
  intros template tokens segments node observation H.
  apply a_materialized_node_uses_the_same_successful_push_observation in H. rewrite H. split; reflexivity.
Qed.

Theorem a_successful_push_of_an_existing_materialization_preserves_it :
  forall limits allocate label_length template tokens segments node observation before index after,
  E.NodeMaterializes template tokens segments node observation ->
  checked_push limits allocate label_length template segments
    (P.machine_node_children node) (P.machine_node_canonicalize node) before = NodePushed index after ->
  emitted_nodes after = emitted_nodes before ++ [observation] /\
  index = length (emitted_nodes before).
Proof.
  intros limits allocate label_length template tokens segments node observation before index after Hmaterial Hpush.
  apply a_materialized_node_uses_the_same_successful_push_observation in Hmaterial.
  apply a_successful_push_retains_the_exact_existing_observation_and_index in Hpush.
  destruct Hpush as [Hindex [Hnodes _]]. rewrite Hmaterial. auto.
Qed.

Theorem whole_arena_observations_retain_the_exact_total_child_count :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  arena_child_count concrete = fold_right (fun node total => length (P.machine_node_children node) + total) 0 emitted.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete Harena.
  assert (Hlength : length concrete = length emitted).
  { eapply A.the_concrete_arena_has_exactly_one_observation_per_emitted_node; eauto. }
  assert (Hposition : forall position node observation,
      nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
      observation_child_count observation = length (P.machine_node_children node)).
  { intros position node observation Hnode Hobservation.
    destruct (A.every_arena_output_retains_its_actual_source_role _ _ _ _ _ _ _ _ _ _ Harena Hnode)
      as (index & source & chunk & offset & root & role & observed & Hsource & Hchunk & Hroot & Hposition & Hlocal & Hlocalobs & Hglobalobs & Horigin & Hmain).
    assert (observed = observation) by congruence. subst observed.
    destruct Horigin as (declaration & row & Hrow & Hheader & Hrole).
    destruct role as [[field_index local_offset]|].
    - destruct Hrole as (source_field & schema & field_observation & template & tokens & segments & mapped_fields & mapped_field & before_nodes & before_children & compiled & Hfield & Hschema & Hmachine & Hfield_origin & Hmaterial & Hrest).
      exact (proj1 (materialization_preserves_the_actual_child_occurrence_count _ _ _ _ _ Hmaterial)).
    - destruct Hrole as (tokens & segments & Hpayload & Hmaterial).
      exact (proj1 (materialization_preserves_the_actual_child_occurrence_count _ _ _ _ _ Hmaterial)). }
  clear Harena.
  revert concrete Hlength Hposition.
  induction emitted as [|node emitted IH]; intros [|observation concrete] Hlength Hposition;
    cbn [length] in Hlength; try discriminate; [reflexivity|].
  assert (Hhead : observation_child_count observation = length (P.machine_node_children node)).
  { eapply (Hposition 0); reflexivity. }
  assert (Htail : arena_child_count concrete = fold_right (fun node total => length (P.machine_node_children node) + total) 0 emitted).
  { apply IH; [lia|]. intros position node' observation' Hnode Hobs.
    eapply (Hposition (S position)); eauto. }
  change (observation_child_count observation + arena_child_count concrete =
    length (P.machine_node_children node) + fold_right (fun node total => length (P.machine_node_children node) + total) 0 emitted).
  now rewrite Hhead, Htail.
Qed.

Example projected_node_refusal_precedes_all_local_allocations :
  checked_push (projection_limits 255 3 0 8 3 8 16) (fun _ _ => false)
    4 finite_test_template [] [0] false empty_builder =
  PushRefused ProjectedNodeLimit empty_builder.
Proof. reflexivity. Qed.

Example projected_child_refusal_retains_only_the_child_assignment :
  checked_push (projection_limits 255 3 4 0 3 8 16) all_push_allocations_succeed
    4 finite_test_template [] [0] false empty_builder =
  PushRefused ProjectedChildLimit (builder_state [] 1 0).
Proof. reflexivity. Qed.

Example segment_slot_refusal_precedes_payload_charges :
  checked_push (projection_limits 255 3 4 8 1 8 16) all_push_allocations_succeed
    4 finite_test_template [[]] [0] false empty_builder =
  PushRefused PayloadSegmentLimit (builder_state [] 1 0).
Proof. reflexivity. Qed.

Example dynamic_segment_refusal_preserves_earlier_fixed_payload_charge :
  checked_push (projection_limits 255 3 4 8 3 1 16) all_push_allocations_succeed
    4 finite_test_template [[ascii_of_nat 1; ascii_of_nat 2]] [] false empty_builder =
  PushRefused SegmentByteLimit (builder_state [] 0 1).
Proof. reflexivity. Qed.

Example segment_storage_allocation_failure_precedes_payload_charges :
  checked_push finite_test_limits (fun site _ => match site with PayloadSegmentSlots => false | _ => true end)
    4 finite_test_template [] [0] false empty_builder =
  PushRefused (AllocationFailure PayloadSegmentSlots) (builder_state [] 1 0).
Proof. reflexivity. Qed.

Example fixed_copy_failure_preserves_its_charge :
  checked_push finite_test_limits (fun site _ => match site with FixedSegmentBytes _ => false | _ => true end)
    4 finite_test_template [] [0] false empty_builder =
  PushRefused (AllocationFailure (FixedSegmentBytes 0)) (builder_state [] 1 1).
Proof. reflexivity. Qed.

Example node_slot_allocation_failure_preserves_both_counters :
  checked_push finite_test_limits (fun site _ => match site with NodeSlot => false | _ => true end)
    4 finite_test_template [] [0] false empty_builder =
  PushRefused (AllocationFailure NodeSlot) (builder_state [] 1 1).
Proof. reflexivity. Qed.

Example index_refusal_follows_node_reservation_without_appending :
  checked_push (projection_limits 255 0 4 8 3 8 16) all_push_allocations_succeed
    4 finite_test_template [] [] false
    (builder_state [push_observation (0%N, []) [] [] false] 0 0) =
  PushRefused ProjectedIndexLimit (builder_state [push_observation (0%N, []) [] [] false] 0 1).
Proof. reflexivity. Qed.

Example word_overflow_precedes_node_limit_and_allocation_checks :
  checked_push (projection_limits 0 3 4 8 3 8 16) all_push_allocations_succeed
    4 finite_test_template [] [] false empty_builder = PushRefused WordOverflow empty_builder.
Proof. reflexivity. Qed.

Example present_empty_payload_obeys_segment_limit_with_zero_raw_bytes :
  checked_push (projection_limits 255 0 1 0 1 0 0) all_push_allocations_succeed
    1 (0%N, []) [[]] [] false empty_builder =
  NodePushed 0 (builder_state [push_observation (0%N, []) [[]] [] false] 0 0).
Proof. reflexivity. Qed.

Example parent_capacity_requires_checked_arithmetic_before_allocation :
  checked_parent_reservation (projection_limits 3 3 4 8 3 8 16) 0 2 2 true = ParentRefused WordOverflow /\
  checked_parent_reservation finite_test_limits 0 2 2 false = ParentRefused (AllocationFailure ParentChildrenSlots).
Proof. split; reflexivity. Qed.

Inductive RuntimeLimitName := RuntimeProjectedNodes | RuntimeProjectedChildren
  | RuntimePayloadSegments | RuntimeSegmentBytes | RuntimeProjectedPayloadBytes.
Inductive RuntimeFailure := RuntimeLengthOverflow | RuntimeLimitExceeded (name : RuntimeLimitName) | RuntimeAllocation.
Definition erase_failure error :=
  match error with
  | WordOverflow => RuntimeLengthOverflow
  | ProjectedNodeLimit | ProjectedIndexLimit => RuntimeLimitExceeded RuntimeProjectedNodes
  | ProjectedChildLimit => RuntimeLimitExceeded RuntimeProjectedChildren
  | PayloadSegmentLimit => RuntimeLimitExceeded RuntimePayloadSegments
  | SegmentByteLimit => RuntimeLimitExceeded RuntimeSegmentBytes
  | ProjectedPayloadLimit => RuntimeLimitExceeded RuntimeProjectedPayloadBytes
  | AllocationFailure _ => RuntimeAllocation
  end.

Theorem all_local_allocation_sites_retain_the_existing_runtime_error : forall site,
  erase_failure (AllocationFailure site) = RuntimeAllocation.
Proof. reflexivity. Qed.

Theorem node_count_and_index_refusals_retain_the_same_runtime_error :
  erase_failure ProjectedNodeLimit = RuntimeLimitExceeded RuntimeProjectedNodes /\
  erase_failure ProjectedIndexLimit = RuntimeLimitExceeded RuntimeProjectedNodes.
Proof. split; reflexivity. Qed.

Theorem mixed_inline_rows_are_refused_by_existing_admission :
  forall position width schema observation,
  width <> 1 -> inline_projection (Q.observed_projection observation) = true ->
  ~ Q.FieldCompatible position width schema observation.
Proof.
  intros position width schema observation Hwidth Hinline [_ [_ [Hschema _]]].
  destruct (an_admitted_inline_projection_is_the_only_field _ _ _ _ _ Hschema Hinline). contradiction.
Qed.

Definition initial_parent_capacity ceiling field_count :=
  if Nat.leb (field_count * 2) ceiling then Some (field_count * 2) else None.

Theorem initial_parent_capacity_is_the_exact_checked_field_multiple : forall ceiling fields capacity,
  initial_parent_capacity ceiling fields = Some capacity -> capacity = 2 * fields /\ capacity <= ceiling.
Proof.
  intros ceiling fields capacity H. unfold initial_parent_capacity in H.
  destruct (Nat.leb (fields * 2) ceiling) eqn:Hbound; try discriminate.
  inversion H; subst. apply Nat.leb_le in Hbound. split; lia.
Qed.

Theorem ordinary_parent_output_fits_the_actual_successful_initial_reservation :
  forall ceiling capacity projections fields base nodes children,
  initial_parent_capacity ceiling (length fields) = Some capacity ->
  Forall (fun projection => inline_projection projection = false) projections ->
  P.compile_fields base projections fields = Some (nodes, children) ->
  length children <= capacity /\ capacity <= ceiling.
Proof.
  intros ceiling capacity projections fields base nodes children Hcapacity Hordinary Hcompile.
  apply initial_parent_capacity_is_the_exact_checked_field_multiple in Hcapacity.
  pose proof (ordinary_field_rosters_fit_the_existing_initial_parent_capacity _ _ _ _ _ Hordinary Hcompile).
  intuition lia.
Qed.

Example parent_field_multiplication_has_an_independent_overflow_boundary :
  initial_parent_capacity 3 2 = None /\ initial_parent_capacity 4 2 = Some 4.
Proof. split; reflexivity. Qed.

Example two_scope_fields_use_the_existing_four_parent_slots : forall template domain arity body,
  P.compile_fields 0 [P.ProjectScope domain template; P.ProjectScope domain template]
    [C.ScopeRef domain arity body; C.ScopeRef domain arity body] =
  Some ([P.leaf (P.instantiate template [arity]); P.leaf (P.instantiate template [arity])],
    [0;body;1;body]).
Proof. intros. cbn [P.compile_fields P.compile_field]. rewrite Nat.eqb_refl. reflexivity. Qed.

End RewriteProjectionResources.
