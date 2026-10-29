From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From RuntimeGrammar Require Import CarrierProjection TypedProjectionRelation.
Import ListNotations.

Module PredicateReceiptGroups.
Module A := TypedProjectionRelation.InstalledProjectionAdapter.

Section Storage.
Variables Source Normalization Projection : Type.

Record Group := group {
  normalization : option Normalization;
  projections : list Projection
}.

Record IndexedGroup := indexed_group {
  source_index : nat;
  group_value : Group
}.

Definition Entry := (Source * list Group)%type.
Definition source_roster (entries : list Entry) := map fst entries.
Definition owned_groups (entries : list Entry) :=
  flat_map (fun entry => map (fun g => (fst entry, g)) (snd entry)) entries.

Fixpoint store_from (index : nat) (entries : list Entry) : list IndexedGroup :=
  match entries with
  | [] => []
  | (_, groups) :: rest =>
      map (indexed_group index) groups ++ store_from (S index) rest
  end.

Definition store := store_from 0.
Definition recover sources := A.admit_all IndexedGroup Source Group group_value
  (fun g => nth_error sources (source_index g)).

Lemma recover_append : forall sources left right first second,
  recover sources left = Some first -> recover sources right = Some second ->
  recover sources (left ++ right) = Some (first ++ second).
Proof.
  intros sources left. induction left as [|g rest IH]; intros right first second L R.
  - cbn [recover A.admit_all] in L. inversion L; subst. exact R.
  - cbn [recover A.admit_all] in L.
    destruct (nth_error sources (source_index g)) as [source|] eqn:Found;
      try discriminate.
    destruct (recover sources rest) as [tail|] eqn:Tail;
      try discriminate.
    inversion L; subst. cbn [app recover A.admit_all].
    rewrite Found. rewrite (IH right tail second eq_refl R). reflexivity.
Qed.

Lemma recover_block : forall sources index source groups,
  nth_error sources index = Some source ->
  recover sources (map (indexed_group index) groups) =
    Some (map (fun g => (source, g)) groups).
Proof.
  intros sources index source groups Found. induction groups as [|g rest IH].
  - reflexivity.
  - cbn [map recover A.admit_all source_index group_value]. rewrite Found, IH.
    reflexivity.
Qed.

Lemma recover_store_with_prefix : forall entries prefix,
  recover (prefix ++ source_roster entries) (store_from (length prefix) entries) =
    Some (owned_groups entries).
Proof.
  induction entries as [|[source groups] rest IH]; intros prefix; [reflexivity|].
  cbn [store_from owned_groups flat_map fst snd]. apply recover_append.
  - apply recover_block. unfold source_roster. cbn [map fst].
    rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - specialize (IH (prefix ++ [source])).
    rewrite length_app in IH. cbn [length] in IH.
    replace (length prefix + 1) with (S (length prefix)) in IH by lia.
    rewrite <- app_assoc in IH. exact IH.
Qed.

Theorem indexed_storage_reconstructs_every_group : forall entries,
  recover (source_roster entries) (store entries) = Some (owned_groups entries).
Proof. intros. exact (recover_store_with_prefix entries []). Qed.

Theorem indexed_storage_preserves_group_count : forall entries,
  length (store entries) = length (owned_groups entries).
Proof.
  intros. pose proof (indexed_storage_reconstructs_every_group entries) as Restored.
  apply A.admitted_family_has_every_occurrence in Restored. symmetry; exact Restored.
Qed.

Theorem indexed_storage_preserves_local_rosters : forall entries,
  map group_value (store entries) = map snd (owned_groups entries).
Proof.
  intros. pose proof (indexed_storage_reconstructs_every_group entries) as Restored.
  apply A.admitted_receipts_preserve_order_and_multiplicity in Restored.
  symmetry; exact Restored.
Qed.

Theorem source_occurrence_has_its_original_index :
  forall entries offset index source groups g,
  nth_error entries index = Some (source, groups) -> In g groups ->
  In (indexed_group (offset + index) g) (store_from offset entries).
Proof.
  induction entries as [|[head head_groups] rest IH];
    intros offset index source groups g Found Member; destruct index; try discriminate.
  - inversion Found; subst. cbn [store_from]. rewrite Nat.add_0_r.
    apply in_or_app; left. apply in_map. exact Member.
  - cbn [nth_error] in Found. cbn [store_from]. apply in_or_app; right.
    replace (offset + S index) with (S offset + index) by lia.
    eapply IH; eassumption.
Qed.

Theorem missing_source_index_refuses_reconstruction : forall sources groups failed,
  In failed groups -> nth_error sources (source_index failed) = None ->
  recover sources groups = None.
Proof. intros. eapply A.any_failed_occurrence_refuses_the_whole_family; eassumption. Qed.

Definition expanded_owned (entries : list Entry) :=
  flat_map (fun owned => map
    (fun receipt => (fst owned, normalization (snd owned), receipt))
    (projections (snd owned))) (owned_groups entries).

Definition expanded_stored sources groups :=
  option_map (flat_map (fun owned => map
    (fun receipt => (fst owned, normalization (snd owned), receipt))
    (projections (snd owned)))) (recover sources groups).

Theorem indexed_storage_preserves_every_receipt_pair : forall entries,
  expanded_stored (source_roster entries) (store entries) = Some (expanded_owned entries).
Proof.
  intros. unfold expanded_stored. rewrite indexed_storage_reconstructs_every_group.
  reflexivity.
Qed.

Section Admission.
Variables Candidate Value : Type.
Variable receipt_of : Candidate -> Projection.
Variable admit : Candidate -> option Value.

Definition Branch := (option Normalization * A.KernelFamily Candidate)%type.
Definition SourceInput := (Source * list Branch)%type.

Definition admit_branch (branch : Branch) : option Group :=
  option_map (fun outputs => group (fst branch) (map snd outputs))
    (A.admit_kernel_family Candidate Value Projection receipt_of admit (snd branch)).

Definition admit_source (input : SourceInput) : option Entry :=
  option_map (fun outputs => (fst input, map fst outputs))
    (A.admit_all Branch Group unit (fun _ => tt) admit_branch (snd input)).

Definition admit_sources (inputs : list SourceInput) :=
  option_map (map fst)
    (A.admit_all SourceInput Entry unit (fun _ => tt) admit_source inputs).

Definition prepare (inputs : list SourceInput) :=
  option_map (fun entries => (source_roster entries, store entries)) (admit_sources inputs).

Theorem admitted_branch_preserves_exact_roster : forall norm candidates checked,
  admit_branch (norm, A.CompleteFamily Candidate candidates) = Some checked ->
  normalization checked = norm /\ projections checked = map receipt_of candidates.
Proof.
  intros norm candidates checked Admitted. unfold admit_branch in Admitted.
  cbn [fst snd A.admit_kernel_family] in Admitted.
  destruct (A.admit_all Candidate Value Projection receipt_of admit candidates)
    as [outputs|] eqn:Outputs; try discriminate.
  inversion Admitted; subst checked. cbn [normalization projections]. split; [reflexivity|].
  eapply A.admitted_receipts_preserve_order_and_multiplicity; exact Outputs.
Qed.

Theorem incomplete_branch_has_no_group : forall norm,
  admit_branch (norm, A.IncompleteFamily Candidate) = None.
Proof. reflexivity. Qed.

Theorem failed_member_has_no_group : forall norm candidates failed,
  In failed candidates -> admit failed = None ->
  admit_branch (norm, A.CompleteFamily Candidate candidates) = None.
Proof.
  intros norm candidates failed Member Failed. unfold admit_branch.
  cbn [fst snd A.admit_kernel_family].
  rewrite (A.any_failed_occurrence_refuses_the_whole_family
    Candidate Value Projection receipt_of admit candidates failed Member Failed).
  reflexivity.
Qed.

Lemma failed_branch_has_no_source : forall source branches failed,
  In failed branches -> admit_branch failed = None ->
  admit_source (source, branches) = None.
Proof.
  intros source branches failed Member Failed. unfold admit_source. cbn [fst snd].
  rewrite (A.any_failed_occurrence_refuses_the_whole_family
    Branch Group unit (fun _ => tt) admit_branch branches failed Member Failed).
  reflexivity.
Qed.

Lemma failed_source_has_no_preparation : forall inputs failed,
  In failed inputs -> admit_source failed = None -> prepare inputs = None.
Proof.
  intros inputs failed Member Failed. unfold prepare, admit_sources.
  rewrite (A.any_failed_occurrence_refuses_the_whole_family
    SourceInput Entry unit (fun _ => tt) admit_source inputs failed Member Failed).
  reflexivity.
Qed.

Theorem incomplete_nested_family_has_no_prepared_prefix :
  forall inputs source branches norm,
  In (source, branches) inputs ->
  In (norm, A.IncompleteFamily Candidate) branches -> prepare inputs = None.
Proof.
  intros. eapply failed_source_has_no_preparation; [eassumption|].
  eapply failed_branch_has_no_source; [eassumption|]. apply incomplete_branch_has_no_group.
Qed.

Theorem failed_nested_member_has_no_prepared_prefix :
  forall inputs source branches norm candidates failed,
  In (source, branches) inputs ->
  In (norm, A.CompleteFamily Candidate candidates) branches ->
  In failed candidates -> admit failed = None -> prepare inputs = None.
Proof.
  intros. eapply failed_source_has_no_preparation; [eassumption|].
  eapply failed_branch_has_no_source; [eassumption|].
  eapply failed_member_has_no_group; eassumption.
Qed.

Lemma admitted_source_keeps_its_source : forall input entry,
  admit_source input = Some entry -> fst entry = fst input.
Proof.
  intros input entry Admitted. unfold admit_source in Admitted.
  destruct (A.admit_all Branch Group unit (fun _ => tt) admit_branch (snd input));
    inversion Admitted; reflexivity.
Qed.

Theorem preparation_preserves_source_order_and_multiplicity : forall inputs entries,
  admit_sources inputs = Some entries -> source_roster entries = map fst inputs.
Proof.
  intros inputs entries Admitted. unfold admit_sources in Admitted.
  destruct (A.admit_all SourceInput Entry unit (fun _ => tt) admit_source inputs)
    as [outputs|] eqn:Outputs; try discriminate.
  inversion Admitted; subst entries. clear Admitted.
  apply A.complete_admission_exactly_preserves_occurrences in Outputs.
  induction Outputs as [|input output inputs outputs [Accepted Receipt] Rest IH].
  - reflexivity.
  - change (fst (fst output) :: source_roster (map fst outputs) =
      fst input :: map fst inputs).
    rewrite (admitted_source_keeps_its_source input (fst output) Accepted).
    f_equal. exact IH.
Qed.

Theorem prepared_storage_reconstructs_the_admitted_groups : forall inputs sources stored,
  prepare inputs = Some (sources, stored) ->
  exists entries, admit_sources inputs = Some entries /\
    sources = map fst inputs /\
    recover sources stored = Some (owned_groups entries) /\
    expanded_stored sources stored = Some (expanded_owned entries).
Proof.
  intros inputs sources stored Prepared. unfold prepare in Prepared.
  destruct (admit_sources inputs) as [entries|] eqn:Admitted; try discriminate.
  inversion Prepared; subst sources stored. exists entries. split; [reflexivity|].
  split; [now apply preparation_preserves_source_order_and_multiplicity|].
  split.
  - apply indexed_storage_reconstructs_every_group.
  - apply indexed_storage_preserves_every_receipt_pair.
Qed.

End Admission.
End Storage.
End PredicateReceiptGroups.
