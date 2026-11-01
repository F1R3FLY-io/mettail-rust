From Stdlib Require Import List Strings.Ascii NArith PeanoNat Lia.
From RuntimeGrammar Require Import KernelOperatorMaterialization.
From IntegratedRewrite Require Import RewriteProjectionRoots.
Import ListNotations.
Module M := KernelOperatorMaterialization.KernelOperatorMaterialization.
Module C := RewriteProjectionRoots.C.

Module RewriteProjectionBytes.

Definition Bytes := list ascii.
Definition WordFits width (value : N) := (value < 256 ^ N.of_nat width)%N.
Definition LengthFits (bytes : Bytes) := WordFits 8 (N.of_nat (length bytes)).

Fixpoint little_value (bytes : Bytes) : N :=
  match bytes with
  | [] => 0%N
  | first :: rest => (N_of_ascii first + 256 * little_value rest)%N
  end.

Theorem bounded_little_endian_encoding_recovers_its_value : forall width value,
  WordFits width value -> little_value (M.little_bytes width value) = value.
Proof.
  induction width as [|width IH]; intros value Hbound.
  - unfold WordFits in Hbound. cbn in Hbound. cbn. lia.
  - cbn [M.little_bytes little_value].
    rewrite N_ascii_embedding; [|apply N.mod_lt; discriminate].
    rewrite IH.
    + pose proof (N.div_mod value 256 ltac:(discriminate)). lia.
    + unfold WordFits in *. apply N.Div0.div_lt_upper_bound.
      rewrite Nat2N.inj_succ, N.pow_succ_r in Hbound by lia. exact Hbound.
Qed.

Theorem bounded_little_endian_encoding_is_injective : forall width left right,
  WordFits width left -> WordFits width right ->
  M.little_bytes width left = M.little_bytes width right -> left = right.
Proof.
  intros width left right Hleft Hright Hequal.
  apply (f_equal little_value) in Hequal.
  rewrite bounded_little_endian_encoding_recovers_its_value in Hequal by exact Hleft.
  rewrite bounded_little_endian_encoding_recovers_its_value in Hequal by exact Hright. exact Hequal.
Qed.

Lemma a_known_prefix_is_recovered_by_its_length : forall (A : Type) (prefix tail : list A),
  firstn (length prefix) (prefix ++ tail) = prefix.
Proof. intros. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r. Qed.

Lemma equal_prefix_lengths_allow_exact_split : forall (A : Type) (left right left_tail right_tail : list A),
  length left = length right -> left ++ left_tail = right ++ right_tail -> left = right /\ left_tail = right_tail.
Proof.
  intros A left right left_tail right_tail Hlength Hequal.
  assert (Hprefix : firstn (length left) (left ++ left_tail) = firstn (length left) (right ++ right_tail)) by now rewrite Hequal.
  rewrite a_known_prefix_is_recovered_by_its_length, Hlength, a_known_prefix_is_recovered_by_its_length in Hprefix.
  subst right. split; [reflexivity|]. now apply app_inv_head in Hequal.
Qed.

Theorem bounded_frame_has_unique_payload_and_tail : forall left right left_tail right_tail,
  LengthFits left -> LengthFits right ->
  M.frame left ++ left_tail = M.frame right ++ right_tail -> left = right /\ left_tail = right_tail.
Proof.
  intros left right left_tail right_tail Hleft Hright Hequal.
  unfold M.frame in Hequal. repeat rewrite <- app_assoc in Hequal.
  destruct (equal_prefix_lengths_allow_exact_split ascii
    (M.little_bytes 8 (N.of_nat (length left))) (M.little_bytes 8 (N.of_nat (length right)))
    (left ++ left_tail) (right ++ right_tail)) as [Hheader Hpayload].
  - repeat rewrite M.little_bytes_length. reflexivity.
  - exact Hequal.
  - assert (Hlength : length left = length right).
    { apply Nat2N.inj. eapply bounded_little_endian_encoding_is_injective; eauto. }
    eapply equal_prefix_lengths_allow_exact_split; eauto.
Qed.

Definition segment_bytes (segments : list Bytes) := concat (map M.frame segments).
Definition SegmentsFit segments := Forall LengthFits segments.

Lemma a_framed_segment_cannot_be_empty : forall bytes tail, M.frame bytes ++ tail <> [].
Proof.
  intros bytes tail Hequal. apply (f_equal (@length ascii)) in Hequal.
  rewrite length_app, M.frame_length in Hequal. simpl in Hequal. lia.
Qed.

Theorem bounded_segment_sequences_have_exact_identity : forall left right,
  SegmentsFit left -> SegmentsFit right -> segment_bytes left = segment_bytes right -> left = right.
Proof.
  induction left as [|first rest IH]; intros right Hleft Hright Hequal; destruct right as [|other later].
  - reflexivity.
  - exfalso. apply (a_framed_segment_cannot_be_empty other (segment_bytes later)). symmetry. exact Hequal.
  - exfalso. apply (a_framed_segment_cannot_be_empty first (segment_bytes rest)). exact Hequal.
  - inversion Hleft as [|first' rest' Hfirst Hrest]; subst.
    inversion Hright as [|other' later' Hother Hlater]; subst.
    change (M.frame first ++ segment_bytes rest = M.frame other ++ segment_bytes later) in Hequal.
    destruct (bounded_frame_has_unique_payload_and_tail _ _ _ _ Hfirst Hother Hequal) as [Hhead Htail].
    f_equal; [exact Hhead|eapply IH; eauto].
Qed.

Definition OperatorObservation := (N * list Bytes)%type.
Definition operator_bytes (observation : OperatorObservation) :=
  M.frame (M.little_bytes 4 (fst observation)) ++ segment_bytes (snd observation).
Definition OperatorFits (observation : OperatorObservation) :=
  WordFits 4 (fst observation) /\ SegmentsFit (snd observation).

Lemma discriminant_segment_has_a_representable_length : forall discriminant,
  LengthFits (M.little_bytes 4 discriminant).
Proof. intros. unfold LengthFits, WordFits. rewrite M.little_bytes_length. vm_compute. reflexivity. Qed.

Theorem complete_framed_operator_observation_is_injective : forall left right,
  OperatorFits left -> OperatorFits right -> operator_bytes left = operator_bytes right -> left = right.
Proof.
  intros [left_discriminant left_segments] [right_discriminant right_segments]
    [Hleft_discriminant Hleft_segments] [Hright_discriminant Hright_segments] Hequal.
  destruct (bounded_frame_has_unique_payload_and_tail _ _ _ _
    (discriminant_segment_has_a_representable_length left_discriminant)
    (discriminant_segment_has_a_representable_length right_discriminant) Hequal) as [Hdiscriminant Hsegments].
  assert (left_discriminant = right_discriminant).
  { eapply bounded_little_endian_encoding_is_injective; eauto. }
  assert (left_segments = right_segments).
  { eapply bounded_segment_sequences_have_exact_identity; eauto. }
  subst. reflexivity.
Qed.

Theorem operator_byte_count_preserves_every_segment_header : forall discriminant segments,
  length (operator_bytes (discriminant, segments)) =
    12 + fold_right (fun segment count => 8 + length segment + count) 0 segments.
Proof.
  intros discriminant segments. unfold operator_bytes, segment_bytes. cbn [fst snd].
  rewrite length_app, M.frame_length, M.little_bytes_length.
  induction segments as [|segment segments IH]; cbn [map concat fold_right]; [reflexivity|].
  rewrite length_app, M.frame_length. lia.
Qed.

Definition materialize_segments discriminant fixed dynamic : OperatorObservation := (discriminant, fixed ++ dynamic).

Theorem materialization_preserves_segment_positions : forall discriminant fixed dynamic,
  fst (materialize_segments discriminant fixed dynamic) = discriminant /\
  firstn (length fixed) (snd (materialize_segments discriminant fixed dynamic)) = fixed /\
  skipn (length fixed) (snd (materialize_segments discriminant fixed dynamic)) = dynamic.
Proof.
  intros. split; [reflexivity|]. split.
  - apply a_known_prefix_is_recovered_by_its_length.
  - unfold materialize_segments. cbn [snd]. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem a_known_fixed_segment_prefix_determines_dynamic_segments : forall discriminant fixed left right,
  materialize_segments discriminant fixed left = materialize_segments discriminant fixed right -> left = right.
Proof.
  intros discriminant fixed left right Hequal. unfold materialize_segments in Hequal. injection Hequal as Hequal.
  now apply app_inv_head in Hequal.
Qed.

Definition U32Fits (value : nat) := WordFits 4 (N.of_nat value).
Definition Octets (values : list nat) := Forall (fun value => value < 256) values.
Definition octet_bytes (values : list nat) : Bytes := map ascii_of_nat values.
Definition scope_bytes (arity : nat) := M.little_bytes 4 (N.of_nat arity).

Definition variable_bytes (variable : C.TermVariable) : Bytes :=
  match variable with
  | C.BoundVariable depth slot => ascii_of_nat 0 :: scope_bytes depth ++ scope_bytes slot
  | C.FreeVariable identity => ascii_of_nat 1 :: octet_bytes identity
  end.

Definition VariableFits variable :=
  match variable with
  | C.BoundVariable depth slot => U32Fits depth /\ U32Fits slot
  | C.FreeVariable identity => Octets identity
  end.

Theorem admitted_octet_bytes_recover_every_identity_element : forall identity,
  Octets identity -> map nat_of_ascii (octet_bytes identity) = identity.
Proof.
  intros identity H. unfold octet_bytes. induction H; [reflexivity|].
  cbn [map]. rewrite nat_ascii_embedding by exact H. now rewrite IHForall.
Qed.

Theorem admitted_octet_encoding_is_injective : forall left right,
  Octets left -> Octets right -> octet_bytes left = octet_bytes right -> left = right.
Proof.
  intros left right Hleft Hright Hequal. apply (f_equal (map nat_of_ascii)) in Hequal.
  rewrite admitted_octet_bytes_recover_every_identity_element in Hequal by exact Hleft.
  rewrite admitted_octet_bytes_recover_every_identity_element in Hequal by exact Hright. exact Hequal.
Qed.

Theorem bounded_scope_encoding_retains_exact_arity : forall left right,
  U32Fits left -> U32Fits right -> scope_bytes left = scope_bytes right -> left = right.
Proof. intros. apply Nat2N.inj. eapply bounded_little_endian_encoding_is_injective; eauto. Qed.

Theorem scope_arity_payload_has_exactly_four_bytes : forall arity, length (scope_bytes arity) = 4.
Proof. intros. apply M.little_bytes_length. Qed.

Theorem bound_variable_payload_has_exactly_nine_bytes : forall depth slot,
  length (variable_bytes (C.BoundVariable depth slot)) = 9.
Proof. intros. cbn [variable_bytes length]. rewrite length_app. repeat rewrite scope_arity_payload_has_exactly_four_bytes. reflexivity. Qed.

Theorem free_variable_payload_retains_the_tag_and_complete_identity : forall identity,
  variable_bytes (C.FreeVariable identity) = ascii_of_nat 1 :: octet_bytes identity /\
  length (variable_bytes (C.FreeVariable identity)) = 1 + length identity.
Proof. intros. split; [reflexivity|]. cbn [variable_bytes length]. unfold octet_bytes. now rewrite length_map. Qed.

Theorem variable_payload_never_confuses_bound_and_free_roles : forall depth slot identity,
  variable_bytes (C.BoundVariable depth slot) <> variable_bytes (C.FreeVariable identity).
Proof. intros depth slot identity Hequal. discriminate. Qed.

Theorem admitted_variable_payload_determines_its_exact_coordinates_or_identity : forall left right,
  VariableFits left -> VariableFits right -> variable_bytes left = variable_bytes right -> left = right.
Proof.
  intros [left_depth left_slot|left_identity] [right_depth right_slot|right_identity] Hleft Hright Hequal;
    cbn [VariableFits variable_bytes] in *; try discriminate.
  - destruct Hleft as [Hleft_depth Hleft_slot]. destruct Hright as [Hright_depth Hright_slot].
    pose proof (f_equal (@tl ascii) Hequal) as Hpayload.
    change (scope_bytes left_depth ++ scope_bytes left_slot =
      scope_bytes right_depth ++ scope_bytes right_slot) in Hpayload.
    destruct (equal_prefix_lengths_allow_exact_split ascii (scope_bytes left_depth) (scope_bytes right_depth)
      (scope_bytes left_slot) (scope_bytes right_slot)) as [Hdepth Hslot].
    + repeat rewrite scope_arity_payload_has_exactly_four_bytes. reflexivity.
    + exact Hpayload.
    + f_equal; eapply bounded_scope_encoding_retains_exact_arity; eauto.
  - pose proof (f_equal (@tl ascii) Hequal) as Hidentity.
    change (octet_bytes left_identity = octet_bytes right_identity) in Hidentity.
    f_equal. eapply admitted_octet_encoding_is_injective; eauto.
Qed.

Theorem selected_scope_template_recovers_its_bounded_arity : forall discriminant fixed left right,
  U32Fits left -> U32Fits right ->
  materialize_segments discriminant fixed [scope_bytes left] = materialize_segments discriminant fixed [scope_bytes right] -> left = right.
Proof.
  intros discriminant fixed left right Hleft Hright Hequal.
  apply a_known_fixed_segment_prefix_determines_dynamic_segments in Hequal.
  apply (f_equal (hd [])) in Hequal.
  change (scope_bytes left = scope_bytes right) in Hequal.
  eapply bounded_scope_encoding_retains_exact_arity; eauto.
Qed.

Theorem selected_variable_template_recovers_its_admitted_reference : forall discriminant fixed left right,
  VariableFits left -> VariableFits right ->
  materialize_segments discriminant fixed [variable_bytes left] = materialize_segments discriminant fixed [variable_bytes right] -> left = right.
Proof.
  intros discriminant fixed left right Hleft Hright Hequal.
  apply a_known_fixed_segment_prefix_determines_dynamic_segments in Hequal.
  apply (f_equal (hd [])) in Hequal.
  change (variable_bytes left = variable_bytes right) in Hequal.
  eapply admitted_variable_payload_determines_its_exact_coordinates_or_identity; eauto.
Qed.

Theorem exact_operator_bytes_retain_selected_dynamic_segments : forall discriminant fixed left right,
  WordFits 4 discriminant -> SegmentsFit fixed -> SegmentsFit left -> SegmentsFit right ->
  operator_bytes (materialize_segments discriminant fixed left) = operator_bytes (materialize_segments discriminant fixed right) -> left = right.
Proof.
  intros discriminant fixed left right Hdiscriminant Hfixed Hleft Hright Hequal.
  apply a_known_fixed_segment_prefix_determines_dynamic_segments with (discriminant := discriminant) (fixed := fixed).
  apply complete_framed_operator_observation_is_injective; [| |exact Hequal]; split; try exact Hdiscriminant;
    unfold SegmentsFit in *; apply Forall_app; auto.
Qed.

Theorem an_empty_dynamic_segment_remains_observable : forall discriminant fixed,
  materialize_segments discriminant fixed [[]] <> materialize_segments discriminant fixed [].
Proof.
  intros discriminant fixed Hequal. apply a_known_fixed_segment_prefix_determines_dynamic_segments in Hequal. discriminate.
Qed.

Theorem unframed_concatenation_does_not_determine_operator_identity :
  concat [[ascii_of_nat 7; ascii_of_nat 8]] = concat [[ascii_of_nat 7]; [ascii_of_nat 8]] /\
  operator_bytes (3%N, [[ascii_of_nat 7; ascii_of_nat 8]]) <>
    operator_bytes (3%N, [[ascii_of_nat 7]; [ascii_of_nat 8]]).
Proof. split; [reflexivity|]. discriminate. Qed.

Theorem out_of_range_word_encoding_is_not_assumed_injective :
  M.little_bytes 1 0%N = M.little_bytes 1 256%N /\ ~ WordFits 1 256%N.
Proof. split; [reflexivity|]. unfold WordFits. vm_compute. discriminate. Qed.

Theorem zero_scope_arity_has_its_actual_fixed_width_payload :
  U32Fits 0 /\ scope_bytes 0 = [ascii_of_nat 0; ascii_of_nat 0; ascii_of_nat 0; ascii_of_nat 0].
Proof. split; [unfold U32Fits, WordFits; vm_compute; reflexivity|reflexivity]. Qed.

Theorem maximum_u32_arity_has_its_actual_fixed_width_payload :
  WordFits 4 4294967295%N /\ M.little_bytes 4 4294967295%N =
    [ascii_of_nat 255; ascii_of_nat 255; ascii_of_nat 255; ascii_of_nat 255].
Proof. split; [unfold WordFits; vm_compute; reflexivity|reflexivity]. Qed.

Theorem non_utf8_free_identity_is_preserved_as_bytes :
  VariableFits (C.FreeVariable [0; 128; 255]) /\
  map nat_of_ascii (variable_bytes (C.FreeVariable [0; 128; 255])) = [1; 0; 128; 255].
Proof. split; [repeat constructor; lia|reflexivity]. Qed.

Theorem an_outer_reference_across_an_empty_frame_retains_both_coordinates :
  VariableFits (C.BoundVariable 1 1) /\
  map nat_of_ascii (variable_bytes (C.BoundVariable 1 1)) = [0; 1; 0; 0; 0; 1; 0; 0; 0].
Proof. split; [split; unfold U32Fits, WordFits; vm_compute; reflexivity|reflexivity]. Qed.

End RewriteProjectionBytes.
