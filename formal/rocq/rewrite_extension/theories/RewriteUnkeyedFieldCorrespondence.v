From Stdlib Require Import List PeanoNat Lia Sorting.Permutation Sorting.Sorted Strings.String ZArith NArith.
From RuntimeGrammar Require Import CanonicalSemanticArena.
From IntegratedRewrite Require Import RewriteRecursiveSourceTyping RewriteInstalledNativeSourceJoins RewriteProductOccurrence.
Import ListNotations.
Module Canonical := CanonicalSemanticArena.CanonicalSemanticArena.
Module Recursive := RewriteRecursiveSourceTyping.RewriteRecursiveSourceTyping.
Module Native := RewriteInstalledNativeSourceJoins.RewriteInstalledNativeSourceJoins.
Module Construct := RewriteProductOccurrence.P.
Module Product := RewriteProductOccurrence.RewriteProductOccurrence.
Module Fields := RewriteFieldOccurrences.RewriteFieldOccurrences.
Module Q := RewriteRecursiveSourceTyping.Q.
Module C := RewriteRecursiveSourceTyping.C.
Module F := RewriteRecursiveSourceTyping.F.
Module T := RewriteRecursiveSourceTyping.T.
Module K := RewriteProjectionRows.K.
Module Roots := RewriteProjectionRoots.RewriteProjectionRoots.

Module O := RewriteRecursiveSourceTyping.O.
Module G := RewriteRecursiveSourceTyping.G.
Module B := RewriteRecursiveSourceTyping.B.
Module D := RewriteRecursiveSourceTyping.D.
Module E := RewriteRecursiveSourceTyping.E.
Module S := RewriteRecursiveSourceTyping.S.
Module View := RewriteRecursiveSourceTyping.View.
Module Typing := RewriteRecursiveSourceTyping.Typing.
Module NativeBase := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.
Module Args := RewriteRecursiveSourceTyping.Args.
Module H := RewriteRecursiveSourceTyping.H.
Module R := RewriteRecursiveSourceTyping.R.
Module Params := RewriteRecursiveSourceTyping.Params.
Module Types := RewriteRecursiveSourceTyping.Types.
Module Bytes := RewriteRecursiveSourceTyping.Bytes.
Module Atom := RewriteInstalledNativeSourceJoins.Atom.
Module Admission := RewriteFieldOccurrences.A.
Module Bridge := RewriteConstructorArguments.Bridge.
Module U := RewriteSourceBoundTyping.RewriteSourceBoundTyping.
Module Leaf := RewriteFieldLeafTyping.RewriteFieldLeafTyping.

Module RewriteUnkeyedFieldCorrespondence.

Inductive UnkeyedNormalForm : Q.SchemaView -> C.Field -> C.Field -> Prop :=
| normal_sequence : forall category references,
    UnkeyedNormalForm (Q.SchemaSequence category) (C.SequenceRefs references) (C.SequenceRefs references)
| normal_optional_absent : forall category,
    UnkeyedNormalForm (Q.SchemaOptionalSequence category) (C.OptionalSequenceRefs None) (C.OptionalSequenceRefs None)
| normal_optional_present : forall category references,
    UnkeyedNormalForm (Q.SchemaOptionalSequence category)
      (C.OptionalSequenceRefs (Some references)) (C.OptionalSequenceRefs (Some references))
| normal_list : forall category references,
    UnkeyedNormalForm (Q.SchemaCollection K.AdmissionList None category)
      (C.CollectionRefs (Q.collection_code K.AdmissionList) (map C.CollectionValue references))
      (C.CollectionRefs (Q.collection_code K.AdmissionList) (map C.CollectionValue references))
| normal_bag : forall category references,
    UnkeyedNormalForm (Q.SchemaCollection K.AdmissionBag None category)
      (C.CollectionRefs (Q.collection_code K.AdmissionBag) (map C.CollectionValue references))
      (C.CollectionRefs (Q.collection_code K.AdmissionBag) (map C.CollectionValue (Canonical.canonical_bag references)))
| normal_set : forall category references,
    UnkeyedNormalForm (Q.SchemaCollection K.AdmissionSet None category)
      (C.CollectionRefs (Q.collection_code K.AdmissionSet) (map C.CollectionValue references))
      (C.CollectionRefs (Q.collection_code K.AdmissionSet) (map C.CollectionValue (Canonical.canonical_set references))).

Definition MappedNormalForm resolve schema original mapped normalized :=
  Roots.FieldReferencesMapped resolve original mapped /\ UnkeyedNormalForm schema mapped normalized.

Theorem value_collection_references_retain_the_exact_ordered_roster : forall kind references,
  C.field_refs (C.CollectionRefs kind (map C.CollectionValue references)) = references.
Proof.
  intros kind references. induction references as [|reference references IH]; [reflexivity|].
  change (reference :: C.field_refs (C.CollectionRefs kind (map C.CollectionValue references)) = reference :: references).
  now rewrite IH.
Qed.

Theorem value_entry_mapping_retains_the_complete_reference_vector : forall left right,
  map C.CollectionValue left = map C.CollectionValue right -> left = right.
Proof.
  intros left right Hequal.
  apply (f_equal (fun entries => C.field_refs (C.CollectionRefs 0 entries))) in Hequal.
  now rewrite !value_collection_references_retain_the_exact_ordered_roster in Hequal.
Qed.

Theorem sequence_normalization_preserves_the_complete_mapped_field : forall category references normalized,
  UnkeyedNormalForm (Q.SchemaSequence category) (C.SequenceRefs references) normalized ->
  normalized = C.SequenceRefs references.
Proof. intros. inversion H. reflexivity. Qed.

Theorem optional_sequence_normalization_preserves_absence_and_present_order : forall category references normalized,
  UnkeyedNormalForm (Q.SchemaOptionalSequence category) (C.OptionalSequenceRefs references) normalized ->
  normalized = C.OptionalSequenceRefs references.
Proof. intros. inversion H; reflexivity. Qed.

Theorem absent_and_present_empty_sequences_are_distinct_fields :
  C.OptionalSequenceRefs None <> C.OptionalSequenceRefs (Some []).
Proof. discriminate. Qed.

Theorem list_normalization_preserves_the_complete_mapped_field : forall category references normalized,
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionList None category)
    (C.CollectionRefs (Q.collection_code K.AdmissionList) (map C.CollectionValue references)) normalized ->
  normalized = C.CollectionRefs (Q.collection_code K.AdmissionList) (map C.CollectionValue references).
Proof. intros. inversion H; subst. reflexivity. Qed.

Theorem canonical_bag_fields_retain_every_occurrence : forall category references normalized,
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionBag None category)
    (C.CollectionRefs (Q.collection_code K.AdmissionBag) (map C.CollectionValue references)) normalized ->
  Permutation references (C.field_refs normalized).
Proof.
  intros category references normalized Hnormal. inversion Hnormal; subst.
  match goal with Hequal : map C.CollectionValue _ = map C.CollectionValue _ |- _ =>
    apply value_entry_mapping_retains_the_complete_reference_vector in Hequal; subst end.
  rewrite value_collection_references_retain_the_exact_ordered_roster.
  apply Canonical.canonical_bag_preserves_multiplicity.
Qed.

Theorem canonical_bag_fields_preserve_duplicate_counts : forall category references normalized reference,
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionBag None category)
    (C.CollectionRefs (Q.collection_code K.AdmissionBag) (map C.CollectionValue references)) normalized ->
  count_occ Nat.eq_dec references reference = count_occ Nat.eq_dec (C.field_refs normalized) reference.
Proof. intros. apply Permutation_count_occ. eapply canonical_bag_fields_retain_every_occurrence; eauto. Qed.

Theorem a_set_normal_form_has_unique_mapped_references : forall category mapped normalized,
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionSet None category) mapped normalized ->
  NoDup (C.field_refs normalized).
Proof.
  intros. inversion H; subst. rewrite value_collection_references_retain_the_exact_ordered_roster.
  apply Canonical.canonical_set_has_unique_elements.
Qed.

Theorem all_unkeyed_normal_forms_preserve_mapped_reference_membership : forall schema mapped normalized,
  UnkeyedNormalForm schema mapped normalized -> forall reference,
  In reference (C.field_refs normalized) <-> In reference (C.field_refs mapped).
Proof.
  intros schema mapped normalized Hnormal reference. destruct Hnormal; try reflexivity;
    rewrite !value_collection_references_retain_the_exact_ordered_roster.
  - split; apply Permutation_in; [apply Permutation_sym|]; apply Canonical.canonical_bag_preserves_multiplicity.
  - apply Canonical.canonical_set_preserves_membership.
Qed.

Definition ChildObservation := (F.Value * nat)%type.
Definition child_support observe (observations : list ChildObservation) :=
  Product.product_support observe (map fst observations).

Theorem field_child_support_has_exact_selected_dependency_membership : forall observe observations names,
  child_support observe observations = Some names -> forall name,
  In name names <-> exists observation part,
    In observation observations /\ T.dependencies observe (fst observation) = Some part /\ In name part.
Proof.
  intros observe observations names Hsupport name.
  rewrite (Product.product_support_retains_exactly_the_child_dependencies _ _ _ Hsupport name).
  split.
  - intros (value & part & Hin & Hpart & Hname). apply in_map_iff in Hin.
    destruct Hin as [observation [Hvalue Hin]]. exists observation, part. subst value. auto.
  - intros (observation & part & Hin & Hpart & Hname). exists (fst observation), part.
    split; [apply in_map; exact Hin|auto].
Qed.

Theorem one_unknown_child_keeps_the_complete_field_support_unknown : forall observe observations observation,
  In observation observations -> T.dependencies observe (fst observation) = None ->
  child_support observe observations = None.
Proof.
  intros. eapply Product.an_unknown_child_keeps_product_support_unknown; [apply in_map; eassumption|eassumption].
Qed.

Theorem complete_field_child_support_observes_every_selected_value : forall observe observations,
  (exists names, child_support observe observations = Some names) <->
  Forall (fun observation => T.FullyObserved observe (fst observation)) observations.
Proof.
  intros observe observations. unfold child_support, Product.product_support.
  rewrite T.collection_observation_is_complete, !Forall_map.
  split; intros Hall; apply Forall_forall; intros observation Hin;
    apply Forall_forall with (x := observation) in Hall; try exact Hin.
  - apply T.support_observation_covers_every_retained_leaf. exact Hall.
  - apply T.support_observation_covers_every_retained_leaf. exact Hall.
Qed.

Theorem equal_selected_value_membership_preserves_support_completeness : forall observe left right,
  (forall observation, In observation left <-> In observation right) ->
  ((exists names, child_support observe left = Some names) <->
   (exists names, child_support observe right = Some names)).
Proof.
  intros observe left right Hsame.
  rewrite !complete_field_child_support_observes_every_selected_value.
  split; intros Hall; apply Forall_forall; intros observation Hin;
    apply Forall_forall with (x := observation) in Hall; [exact Hall|apply Hsame; exact Hin|
      exact Hall|apply Hsame; exact Hin].
Qed.

Theorem equal_selected_value_membership_preserves_complete_support_membership :
  forall observe left right left_names right_names,
  (forall observation, In observation left <-> In observation right) ->
  child_support observe left = Some left_names -> child_support observe right = Some right_names ->
  forall name, In name left_names <-> In name right_names.
Proof.
  intros observe left right left_names right_names Hsame Hleft Hright name.
  rewrite (field_child_support_has_exact_selected_dependency_membership _ _ _ Hleft name),
    (field_child_support_has_exact_selected_dependency_membership _ _ _ Hright name).
  split; intros [observation [part [Hin Hpart]]]; exists observation, part; split; [apply Hsame; exact Hin|exact Hpart|
    apply Hsame; exact Hin|exact Hpart].
Qed.

Example list_bag_and_set_keep_their_distinct_mapped_reference_results :
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionList None 8)
    (C.CollectionRefs 2 (map C.CollectionValue [3;0;3])) (C.CollectionRefs 2 (map C.CollectionValue [3;0;3])) /\
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionBag None 8)
    (C.CollectionRefs 0 (map C.CollectionValue [3;0;3])) (C.CollectionRefs 0 (map C.CollectionValue [0;3;3])) /\
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionSet None 8)
    (C.CollectionRefs 1 (map C.CollectionValue [3;0;3])) (C.CollectionRefs 1 (map C.CollectionValue [0;3])).
Proof. split; [constructor|]. split; [apply (normal_bag 8 [3;0;3])|apply (normal_set 8 [3;0;3])]. Qed.

Example an_empty_child_roster_is_observed_but_an_unknown_child_is_not :
  child_support (fun _ => None) [] = Some [] /\
  child_support (fun _ => None) [(F.Atom 7, 10)] = None.
Proof. split; reflexivity. Qed.

Example dropping_an_unobserved_selected_value_changes_support_completeness :
  child_support (fun atom => if Nat.eqb atom 0 then Some [] else None)
    [(F.Atom 0, 10); (F.Atom 1, 10)] = None /\
  child_support (fun atom => if Nat.eqb atom 0 then Some [] else None)
    [(F.Atom 0, 10)] = Some [].
Proof. split; reflexivity. Qed.

Definition UnkeyedField schema field := exists normalized, UnkeyedNormalForm schema field normalized.

Theorem unkeyed_fields_have_no_scope_carrier : forall schema field,
  UnkeyedField schema field -> Fields.NonScope field.
Proof. intros schema field [normalized Hnormal]. destruct Hnormal; intros domain arity body; discriminate. Qed.

Section SelectedNormalization.
Context {Key : Type}.

Definition SelectedAgreement (original : list (Key * ChildObservation)) :=
  forall key left right, In (key, left) original -> In (key, right) original -> left = right.

Definition RetainedSelection (original selected : list (Key * ChildObservation)) :=
  incl selected original /\ forall key, In key (map fst selected) <-> In key (map fst original).

Theorem a_complete_observation_function_supplies_selected_agreement : forall keys (observe : Key -> ChildObservation),
  SelectedAgreement (map (fun key => (key, observe key)) keys).
Proof.
  intros keys observe key left right Hleft Hright. apply in_map_iff in Hleft, Hright.
  destruct Hleft as [first [Hfirst Hmember]], Hright as [second [Hsecond Hother]].
  injection Hfirst as <- <-. injection Hsecond as <- <-. reflexivity.
Qed.

Theorem each_retained_key_has_an_actual_selected_occurrence : forall (original : list (Key * ChildObservation)) keys,
  incl keys (map fst original) ->
  exists selected, map fst selected = keys /\ incl selected original.
Proof.
  intros original keys. induction keys as [|key keys IH]; intros Hincluded.
  - exists []. split; [reflexivity|intros value H; contradiction].
  - assert (Hkey : In key (map fst original)) by (apply Hincluded; now left).
    apply in_map_iff in Hkey. destruct Hkey as [[actual observation] [Hequal Hmember]]. cbn in Hequal. subst actual.
    destruct IH as [selected [Hkeys Hselected]].
    + intros found Hfound. apply Hincluded. now right.
    + exists ((key, observation) :: selected). split; [cbn; now rewrite Hkeys|].
      intros pair [Hpair|Hpair]; [subst pair; exact Hmember|now apply Hselected].
Qed.

Theorem complete_selected_agreement_preserves_exact_pair_membership : forall original selected,
  SelectedAgreement original -> RetainedSelection original selected ->
  forall pair, In pair selected <-> In pair original.
Proof.
  intros original selected Hagreement [Hincluded Hkeys] [key observation]. split; [apply Hincluded|].
  intros Hpair.
  assert (Hkey : In key (map fst selected)).
  { apply Hkeys. apply in_map_iff. exists (key, observation). auto. }
  apply in_map_iff in Hkey. destruct Hkey as [[actual chosen] [Hequal Hselected]]. cbn in Hequal. subst actual.
  assert (chosen = observation) by (eapply Hagreement; [apply Hincluded; exact Hselected|exact Hpair]).
  now subst chosen.
Qed.

Theorem complete_selected_agreement_preserves_value_membership : forall original selected,
  SelectedAgreement original -> RetainedSelection original selected ->
  forall observation, In observation (map snd selected) <-> In observation (map snd original).
Proof.
  intros original selected Hagreement Hselection observation. split; intros Hin;
    apply in_map_iff in Hin; destruct Hin as [pair [Hequal Hpair]];
    apply in_map_iff; exists pair; split; [exact Hequal| |exact Hequal|];
    apply (complete_selected_agreement_preserves_exact_pair_membership _ _ Hagreement Hselection); exact Hpair.
Qed.

Theorem complete_selected_agreement_preserves_all_observation_properties : forall original selected property,
  SelectedAgreement original -> RetainedSelection original selected ->
  Forall property (map snd original) -> Forall property (map snd selected).
Proof.
  intros original selected property Hagreement Hselection Hall.
  apply Forall_forall. intros observation Hin. apply Forall_forall with (x := observation) in Hall; [exact Hall|].
  apply (complete_selected_agreement_preserves_value_membership _ _ Hagreement Hselection). exact Hin.
Qed.

Theorem complete_selected_agreement_preserves_support_completion : forall observe original selected,
  SelectedAgreement original -> RetainedSelection original selected ->
  ((exists names, child_support observe (map snd original) = Some names) <->
   (exists names, child_support observe (map snd selected) = Some names)).
Proof.
  intros observe original selected Hagreement Hselection.
  apply equal_selected_value_membership_preserves_support_completeness.
  intros observation. symmetry. eapply complete_selected_agreement_preserves_value_membership; eassumption.
Qed.

Theorem complete_selected_agreement_preserves_support_membership : forall observe original selected before after,
  SelectedAgreement original -> RetainedSelection original selected ->
  child_support observe (map snd original) = Some before ->
  child_support observe (map snd selected) = Some after ->
  forall name, In name before <-> In name after.
Proof.
  intros observe original selected before after Hagreement Hselection Hbefore Hafter.
  eapply equal_selected_value_membership_preserves_complete_support_membership; [|exact Hbefore|exact Hafter].
  intros observation. symmetry. eapply complete_selected_agreement_preserves_value_membership; eassumption.
Qed.

Theorem complete_selected_agreement_cannot_discard_unknown_support : forall observe original selected,
  SelectedAgreement original -> RetainedSelection original selected ->
  child_support observe (map snd original) = None -> child_support observe (map snd selected) = None.
Proof.
  intros observe original selected Hagreement Hselection Hunknown.
  destruct (child_support observe (map snd selected)) as [names|] eqn:Hselected; [|reflexivity].
  exfalso. assert (Hcomplete : exists names, child_support observe (map snd original) = Some names).
  { apply (complete_selected_agreement_preserves_support_completion _ _ _ Hagreement Hselection). eauto. }
  destruct Hcomplete as [before Hbefore]. congruence.
Qed.

Theorem pair_permutation_preserves_every_selected_observation : forall (original selected : list (Key * ChildObservation)),
  Permutation original selected -> Permutation (map snd original) (map snd selected).
Proof. intros. now apply Permutation_map. Qed.

Theorem pair_permutation_preserves_support_completion : forall observe (original selected : list (Key * ChildObservation)),
  Permutation original selected ->
  ((exists names, child_support observe (map snd original) = Some names) <->
   (exists names, child_support observe (map snd selected) = Some names)).
Proof.
  intros observe original selected Hpermutation.
  apply equal_selected_value_membership_preserves_support_completeness. intros observation.
  pose proof (pair_permutation_preserves_every_selected_observation _ _ Hpermutation) as Hvalues.
  split; apply Permutation_in; [exact Hvalues|now apply Permutation_sym].
Qed.
End SelectedNormalization.

Definition CanonicalBagSelection (original selected : list (nat * ChildObservation)) :=
  Permutation original selected /\ map fst selected = Canonical.canonical_bag (map fst original).

Definition CanonicalSetSelection (original selected : list (nat * ChildObservation)) :=
  incl selected original /\ map fst selected = Canonical.canonical_set (map fst original).

Theorem canonical_bag_order_transports_every_complete_selected_occurrence : forall original,
  exists selected, CanonicalBagSelection original selected.
Proof.
  intros original.
  pose proof (Canonical.canonical_bag_preserves_multiplicity (map fst original)) as Hkeys.
  apply Permutation_sym in Hkeys.
  destruct (@Permutation_map_inv (nat * ChildObservation) nat fst _ _ Hkeys)
    as [selected [Horder Hpermutation]].
  exists selected. split; [exact Hpermutation|now symmetry].
Qed.

Theorem canonical_set_order_selects_only_actual_child_occurrences : forall original,
  exists selected, CanonicalSetSelection original selected.
Proof.
  intros original.
  destruct (each_retained_key_has_an_actual_selected_occurrence original
    (Canonical.canonical_set (map fst original))) as [selected [Hkeys Hincluded]].
  - intros key Hin. exact (proj1 (Canonical.canonical_set_preserves_membership (map fst original) key) Hin).
  - exists selected. split; assumption.
Qed.

Theorem canonical_set_selection_has_unique_references_and_complete_key_membership : forall original selected,
  CanonicalSetSelection original selected ->
  NoDup (map fst selected) /\ RetainedSelection original selected.
Proof.
  intros original selected [Hincluded Hkeys]. split.
  - rewrite Hkeys. apply Canonical.canonical_set_has_unique_elements.
  - split; [exact Hincluded|]. intros key. rewrite Hkeys. apply Canonical.canonical_set_preserves_membership.
Qed.

Theorem canonical_set_selection_preserves_complete_observations_under_agreement : forall original selected,
  CanonicalSetSelection original selected -> SelectedAgreement original ->
  forall observation, In observation (map snd selected) <-> In observation (map snd original).
Proof.
  intros original selected Hselection Hagreement.
  eapply complete_selected_agreement_preserves_value_membership; [exact Hagreement|].
  exact (proj2 (canonical_set_selection_has_unique_references_and_complete_key_membership _ _ Hselection)).
Qed.

Theorem canonical_bag_selection_preserves_full_pair_multiplicity : forall original selected pair decide,
  CanonicalBagSelection original selected ->
  count_occ decide original pair = count_occ decide selected pair.
Proof. intros original selected pair decide [Hpermutation Hkeys]. now apply Permutation_count_occ. Qed.

Theorem canonical_reference_mapping_retains_each_original_child_value :
  forall resolve original mapped (observations : list ChildObservation),
  Roots.FieldReferencesMapped resolve original mapped ->
  List.length observations = List.length (C.field_refs original) ->
  Forall2 (fun left right => resolve (fst left) = Some (fst right) /\ snd left = snd right)
    (combine (C.field_refs original) observations) (combine (C.field_refs mapped) observations).
Proof.
  intros resolve original mapped observations Hmapped Hlength.
  apply Roots.field_reference_transport_retains_every_ordered_reference in Hmapped.
  apply Roots.remapped_children_are_exact_ordered_pairs in Hmapped.
  revert observations Hlength. induction Hmapped as [|before after befores afters Hlookup Htail IH];
    intros observations Hlength; destruct observations as [|observation observations]; cbn in *; try discriminate.
  - constructor.
  - constructor; [auto|apply IH; lia].
Qed.

Example a_set_reference_collision_alone_cannot_preserve_unknown_support :
  let original := [(0, (F.Atom 0, 10)); (0, (F.Atom 1, 10))] in
  let selected := [(0, (F.Atom 0, 10))] in
  CanonicalSetSelection original selected /\ ~ SelectedAgreement original /\
  child_support (fun atom => if Nat.eqb atom 0 then Some [] else None) (map snd original) = None /\
  child_support (fun atom => if Nat.eqb atom 0 then Some [] else None) (map snd selected) = Some [].
Proof.
  cbn zeta. split.
  - split; [intros pair [Hpair|Hpair]; [subst; now left|contradiction]|reflexivity].
  - split; [|split; reflexivity].
    intros Hagreement. assert ((F.Atom 0, 10) = (F.Atom 1, 10)).
    { apply (Hagreement 0); cbn; auto. }
    discriminate.
Qed.

Section KernelNormalization.
Context {Key : Type}.
Variable key_before : Key -> Key -> Prop.
Definition KernelOccurrence := ((Key * nat) * ChildObservation)%type.
Definition kernel_key (occurrence : KernelOccurrence) := fst (fst occurrence).
Definition kernel_class (occurrence : KernelOccurrence) := snd (fst occurrence).
Definition kernel_key_view (occurrence : KernelOccurrence) := (kernel_key occurrence, snd occurrence).
Definition KernelOrder (left right : KernelOccurrence) :=
  key_before (kernel_key left) (kernel_key right) \/
  (kernel_key left = kernel_key right /\ kernel_class left <= kernel_class right).
Definition ExactKeyAt (find : nat -> nat) (exact_key : nat -> option Key)
    (input : nat * ChildObservation) (selected : KernelOccurrence) :=
  kernel_class selected = find (fst input) /\
  exact_key (kernel_class selected) = Some (kernel_key selected) /\ snd selected = snd input.
Definition ExactKeyRoster find exact_key := Forall2 (ExactKeyAt find exact_key).
Definition KernelBagSelection (original selected : list KernelOccurrence) :=
  Permutation original selected /\ StronglySorted KernelOrder selected.
Definition FirstKeyOccurrence (sorted : list KernelOccurrence) (selected : KernelOccurrence) :=
  exists prefix suffix, sorted = prefix ++ selected :: suffix /\
    Forall (fun earlier => kernel_key earlier <> kernel_key selected) prefix.
Inductive KernelSetSelection (original selected : list KernelOccurrence) : Prop :=
| kernel_set_selection : forall sorted,
    KernelBagSelection original sorted -> Forall (FirstKeyOccurrence sorted) selected ->
    NoDup (map kernel_key selected) ->
    (forall key, In key (map kernel_key selected) <-> In key (map kernel_key original)) ->
    StronglySorted KernelOrder selected -> KernelSetSelection original selected.

Theorem exact_key_acquisition_preserves_every_ordered_child_observation : forall find exact_key original selected,
  ExactKeyRoster find exact_key original selected ->
  map snd selected = map snd original /\ List.length selected = List.length original.
Proof.
  intros find exact_key original selected Hroster. induction Hroster; cbn; [auto|].
  destruct H as [_ [_ Hvalue]], IHHroster as [Hvalues Hlength]. split; congruence.
Qed.

Theorem an_unavailable_ground_key_cannot_create_a_keyed_observation : forall find exact_key input selected,
  exact_key (find (fst input)) = None -> ~ ExactKeyAt find exact_key input selected.
Proof. intros find exact_key input selected Hmissing [Hclass [Hkey Hvalue]]. rewrite Hclass in Hkey. congruence. Qed.

Theorem kernel_bag_normalization_preserves_full_occurrence_multiplicity : forall original selected occurrence decide,
  KernelBagSelection original selected ->
  count_occ decide original occurrence = count_occ decide selected occurrence.
Proof. intros original selected occurrence decide [Hpermutation Hsorted]. now apply Permutation_count_occ. Qed.

Theorem kernel_bag_normalization_preserves_complete_support : forall observe original selected,
  KernelBagSelection original selected ->
  ((exists names, child_support observe (map snd original) = Some names) <->
   (exists names, child_support observe (map snd selected) = Some names)).
Proof.
  intros observe original selected [Hpermutation Hsorted].
  apply pair_permutation_preserves_support_completion. exact Hpermutation.
Qed.

Lemma strongly_sorted_prefixes_retain_their_sorted_suffixes : forall prefix suffix,
  StronglySorted KernelOrder (prefix ++ suffix) -> StronglySorted KernelOrder suffix.
Proof.
  induction prefix as [|first prefix IH]; intros suffix Hsorted; [exact Hsorted|].
  apply IH. exact (proj1 (StronglySorted_inv Hsorted)).
Qed.

Theorem the_first_sorted_key_occurrence_has_the_least_representative_class :
  (forall key, ~ key_before key key) -> forall sorted selected candidate,
  StronglySorted KernelOrder sorted -> FirstKeyOccurrence sorted selected ->
  In candidate sorted -> kernel_key candidate = kernel_key selected ->
  kernel_class selected <= kernel_class candidate.
Proof.
  intros Hirreflexive sorted selected candidate Hsorted [prefix [suffix [Hlist Hfirst]]] Hmember Hkey.
  subst sorted. apply in_app_or in Hmember. destruct Hmember as [Hbefore | [Hequal | Hafter]].
  - apply Forall_forall with (x := candidate) in Hfirst; [contradiction|exact Hbefore].
  - now subst candidate.
  - apply strongly_sorted_prefixes_retain_their_sorted_suffixes in Hsorted.
    destruct (StronglySorted_inv Hsorted) as [Hsuffix Hall].
    apply Forall_forall with (x := candidate) in Hall; [|exact Hafter].
    destruct Hall as [Hstrict | [_ Hclass]]; [rewrite Hkey in Hstrict; exfalso; eapply Hirreflexive; exact Hstrict|exact Hclass].
Qed.

Theorem kernel_set_selection_retains_only_actual_complete_occurrences : forall original selected,
  KernelSetSelection original selected -> incl selected original.
Proof.
  intros original selected [sorted [Hpermutation Hsorted] Hfirst Hdistinct Hkeys Hselected] occurrence Hin.
  apply Forall_forall with (x := occurrence) in Hfirst; [|exact Hin].
  destruct Hfirst as [prefix [suffix [Hlist Hbefore]]].
  eapply Permutation_in; [apply Permutation_sym; exact Hpermutation|].
  rewrite Hlist. apply in_or_app. right. now left.
Qed.

Theorem kernel_set_selection_keeps_the_least_actual_class_for_each_key :
  (forall key, ~ key_before key key) -> forall original selected occurrence candidate,
  KernelSetSelection original selected -> In occurrence selected -> In candidate original ->
  kernel_key candidate = kernel_key occurrence -> kernel_class occurrence <= kernel_class candidate.
Proof.
  intros Hirreflexive original selected occurrence candidate
    [sorted [Hpermutation Hsorted] Hfirst Hdistinct Hkeys Hselected] Hoccurrence Hcandidate Hkey.
  eapply the_first_sorted_key_occurrence_has_the_least_representative_class; [exact Hirreflexive|exact Hsorted| | |exact Hkey].
  - now apply Forall_forall with (x := occurrence) in Hfirst.
  - eapply Permutation_in; [exact Hpermutation|exact Hcandidate].
Qed.

Theorem kernel_set_selection_supplies_the_exact_key_observation_selection : forall original selected,
  KernelSetSelection original selected ->
  RetainedSelection (map kernel_key_view original) (map kernel_key_view selected).
Proof.
  intros original selected Hselected. split.
  - intros pair Hpair. apply in_map_iff in Hpair. destruct Hpair as [occurrence [Hpair Hin]].
    apply in_map_iff. exists occurrence. split; [exact Hpair|].
    eapply kernel_set_selection_retains_only_actual_complete_occurrences; eauto.
  - intros key. rewrite !map_map. destruct Hselected as [sorted Hbag Hfirst Hdistinct Hkeys Hsorted]. exact (Hkeys key).
Qed.

Theorem kernel_set_selection_preserves_support_only_under_complete_selected_agreement : forall observe original selected,
  KernelSetSelection original selected -> SelectedAgreement (map kernel_key_view original) ->
  ((exists names, child_support observe (map snd original) = Some names) <->
   (exists names, child_support observe (map snd selected) = Some names)).
Proof.
  intros observe original selected Hselected Hagreement.
  pose proof (complete_selected_agreement_preserves_support_completion observe
    (map kernel_key_view original) (map kernel_key_view selected) Hagreement
    (kernel_set_selection_supplies_the_exact_key_observation_selection original selected Hselected)) as Hsupport.
  now rewrite !map_map in Hsupport.
Qed.

Theorem kernel_set_selection_preserves_complete_dependency_membership : forall observe original selected before after,
  KernelSetSelection original selected -> SelectedAgreement (map kernel_key_view original) ->
  child_support observe (map snd original) = Some before ->
  child_support observe (map snd selected) = Some after ->
  forall name, In name before <-> In name after.
Proof.
  intros observe original selected before after Hselected Hagreement Hbefore Hafter name.
  eapply complete_selected_agreement_preserves_support_membership
    with (observe := observe) (original := map kernel_key_view original) (selected := map kernel_key_view selected).
  - exact Hagreement.
  - now apply kernel_set_selection_supplies_the_exact_key_observation_selection.
  - rewrite map_map. exact Hbefore.
  - rewrite map_map. exact Hafter.
Qed.

End KernelNormalization.

Inductive CompleteUnkeyedSelection : D.CollectionKind -> list (nat * ChildObservation) ->
    list (nat * ChildObservation) -> Prop :=
| complete_list_selection : forall original,
    CompleteUnkeyedSelection D.ListKind original original
| complete_bag_selection : forall original selected,
    CanonicalBagSelection original selected -> CompleteUnkeyedSelection D.BagKind original selected
| complete_set_selection : forall original selected,
    CanonicalSetSelection original selected -> SelectedAgreement original ->
    CompleteUnkeyedSelection D.SetKind original selected.

Theorem complete_unkeyed_selection_retains_only_actual_pairs : forall kind original selected,
  CompleteUnkeyedSelection kind original selected -> incl selected original.
Proof.
  intros kind original selected Hselection. destruct Hselection.
  - apply incl_refl.
  - destruct H as [Hpermutation _]. intros pair Hin.
    eapply Permutation_in; [apply Permutation_sym; exact Hpermutation|exact Hin].
  - exact (proj1 H).
Qed.

Theorem complete_unkeyed_selection_preserves_exact_observation_membership : forall kind original selected,
  CompleteUnkeyedSelection kind original selected ->
  forall observation, In observation (map snd selected) <-> In observation (map snd original).
Proof.
  intros kind original selected Hselection observation. destruct Hselection.
  - reflexivity.
  - destruct H as [Hpermutation _].
    pose proof (pair_permutation_preserves_every_selected_observation _ _ Hpermutation) as Hvalues.
    split; intros Hin; eapply Permutation_in; [apply Permutation_sym; exact Hvalues|exact Hin|exact Hvalues|exact Hin].
  - eapply canonical_set_selection_preserves_complete_observations_under_agreement; eassumption.
Qed.

Theorem complete_unkeyed_selection_preserves_complete_support : forall observe kind original selected,
  CompleteUnkeyedSelection kind original selected ->
  ((exists names, child_support observe (map snd original) = Some names) <->
   (exists names, child_support observe (map snd selected) = Some names)).
Proof.
  intros observe kind original selected Hselection.
  apply equal_selected_value_membership_preserves_support_completeness. intros observation.
  symmetry. eapply complete_unkeyed_selection_preserves_exact_observation_membership. exact Hselection.
Qed.


Section Source.
Import Args.
Context {Source Category Variant Entry Grammar Bindings Field : Type}.
Variable categories : Source -> list Category.
Variable category_name : Category -> string.
Variable category_tag : Category -> nat.
Variable roster : Source -> Category -> list Variant.
Variable layout : Source -> Category -> list Entry.
Variable source_kind : Variant -> B.SourceKind.
Variable variant_label : Variant -> string.
Variable entry_variant : Entry -> Variant.
Variable constructor_tag : Entry -> nat.
Variable accepted_discriminant : Entry -> option nat.
Variable grammar_category : Source -> string -> option nat.
Variable production_lookup : Source -> string -> string -> option (nat * nat).
Variable generated_constructor : Source -> Category -> Entry -> option nat.
Variable qualified_label : Source -> Category -> Variant -> Bytes.Bytes.
Variable artifact_fields : Source -> Category -> Entry -> option (list Q.SchemaView).
Variable artifact_payload : Source -> Category -> Entry -> option (option nat).
Variable signature : Source -> list Q.SignatureRow.
Variable context : Source -> Q.ProjectionContext Grammar Bindings.
Variable nodes : Source -> list Q.SourceNode.
Variable codecs : Source -> G.CodecEnvironment.
Variable category_sort : Source -> O.CategorySorts.
Variable reconstruction_plan : Source -> Category -> Entry -> option R.ConstructorPlan.
Variable descriptors : Source -> list R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.
Variable installed_bindings : Source -> list H.ConstructorBinding.
Variable installed_signature : Source -> nat -> option E.AdmittedSignature.
Variable installed_sort : Source -> nat -> option (string * E.AdmittedSortShape).
Variable recorded_grammar_label : Source -> nat -> option string.
Variable parameter_store : Source -> Params.SourceStore.
Variable parameter_context : Source -> Category -> Entry -> nat.
Variable source_slots : Source -> Category -> Entry -> list Slot.
Variable source_slot_schema : Source -> Category -> Entry -> Slot -> Q.SchemaView.
Variable source_type : Source -> nat -> Types.SourceType.
Variable source_name : Source -> nat -> string.
Variable source_type_name : Source -> nat -> string.
Variable resolve_sort : Source -> string -> option nat.
Variable theory_binders : Source -> list TheoryBinderObservation.
Variable native_type : Source -> Category -> option string.
Variable boolean_atom_schema : Source -> nat -> bool.
Variable source_boolean : Source -> nat -> option bool.
Variable reflected_boolean_text : Source -> nat -> option string.
Variable reflected_children : Source -> nat -> list nat.
Variable reflected_owner : Source -> nat -> option S.SourceOwner.
Variable reflected_category : Source -> nat -> option nat.
Variable reflected_constructor : Source -> nat -> string -> option nat.
Variable installed_fingerprint : Source -> string.
Variable reflected_fingerprint : Source -> nat -> option string.
Variable value_context : Source -> View.SourceContext.
Variable carrier_view : Source -> nat -> option NativeBase.LiteralCarrier.
Context {State : Type}.
Variable authored : Source -> Category -> list Variant.
Variable initial : Source -> Category -> State.
Variable implicit_callback : Source -> Category -> State -> bool * State.
Variable variable_callback : Source -> Category -> State -> Variant * State.
Variable native_callback : Source -> Category -> list Variant -> State -> option Variant * State.
Variable hol_callback : Source -> Category -> State -> list Variant * State.
Variable raw_pair : Variant -> option (nat * nat).
Variable plain_field sequence_field : nat -> Field.
Variable raw_result : Source -> Category -> nat.
Variable declared_domains : Source -> list nat.
Variable admitted_domain : Source -> Category -> nat -> bool.
Variable limits : O.ScopeLimits.
Variable maximum_depth : nat.
Variable ambient : list F.Binding.
Variable ambient_lookup : O.AmbientLookup.
Variable ambient_carriers : Source -> RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.AmbientCarriers.
Context {NativeHandle : Type}.
Variable native_type_handle : Source -> Category -> option NativeHandle.
Variable collection_kind : Source -> Category -> option nat.
Variable native_ast : NativeHandle -> RewriteGeneratedNativeDispatch.Native.SourceType.
Variable compact_terminal : NativeHandle -> string.
Variable atom_schemas : Source -> nat -> option Atom.BuiltinSchema.
Variable source_string : Source -> nat -> option (list nat).
Variable source_integer : Source -> nat -> option Z.
Variable utf8 : list nat -> bool.
Variable payload_limit : nat.

Definition RecursiveChild := @Recursive.SourceValueAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers.

Definition NativeChild := @Native.NativeLiteralAt Source Category Variant Entry Grammar Bindings
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort source_boolean reflected_boolean_text reflected_children reflected_owner
  reflected_category reflected_constructor installed_fingerprint reflected_fingerprint value_context installed_sort carrier_view
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas source_string source_integer utf8 payload_limit.

Inductive ChildAt source : list O.Frame -> nat -> F.Value -> nat -> Prop :=
| recursive_child : forall frames root value expected,
    RecursiveChild source frames root value expected -> ChildAt source frames root value expected
| native_child : forall frames ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
    NativeChild source ci ordinal ri category variant entry row projection root canonical_source
      tag coefficient literal bytes schema label owner operator expected ->
    NoDup (map F.binder_identity (O.lexical_scope frames ambient)) ->
    ChildAt source frames root (F.Atom operator) expected.

Definition RegisteredChild source frames (observation : ChildObservation) :=
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient)
    (fst observation) (snd observation).

Theorem actual_recursive_and_native_children_derive_registered_typing : forall source frames root value expected,
  ChildAt source frames root value expected -> RegisteredChild source frames (value, expected).
Proof.
  intros source frames root value expected Hchild. destruct Hchild.
  - unfold RecursiveChild in H. apply Recursive.recursive_source_observations_derive_registered_typing in H. exact H.
  - destruct H as [Hnative Hdecoded]. destruct Hnative.
    unfold RegisteredChild. cbn. eapply T.RegisteredAtom; [exact H0|exists D.Syntax; eassumption|].
    unfold View.literal_sorts.
    match goal with Hop : View.context_operators _ _ = Some _ |- _ => now rewrite Hop end.
Qed.

Theorem every_selected_child_retains_its_actual_source_root : forall source frames root value expected,
  ChildAt source frames root value expected -> exists target, nth_error (nodes source) root = Some target.
Proof.
  intros source frames root value expected Hchild. destruct Hchild.
  - unfold RecursiveChild in H. apply Recursive.recursive_source_observations_retain_an_actual_canonical_root in H. exact H.
  - destruct H as [Hnative Hdecoded]. destruct Hnative. eauto.
Qed.

Theorem missing_source_roots_refuse_both_child_routes : forall source frames root value expected,
  nth_error (nodes source) root = None -> ~ ChildAt source frames root value expected.
Proof.
  intros source frames root value expected Hmissing Hchild.
  destruct (every_selected_child_retains_its_actual_source_root _ _ _ _ _ Hchild) as [target Htarget].
  congruence.
Qed.

Definition SourceFieldCarrier source := @Fields.FieldCarrierAt Grammar Bindings (context source) (nodes source) (codecs source)
  (category_sort source) (View.context_sorts (value_context source)) limits.

Definition SourceFieldOccurrence source := @Fields.FieldOccurrenceAt Grammar Bindings (context source) (nodes source) (codecs source)
  (category_sort source) (View.context_sorts (value_context source)) limits.

Record FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations : Prop := {
  field_children_carrier : SourceFieldCarrier source frames ambient binder_roster parent position canonical_source
    row_index row projection schema field typed extended;
  field_children_unkeyed : UnkeyedField schema field;
  field_children_occurrences : Forall2
    (fun reference observation => ChildAt source extended reference (fst observation) (snd observation))
    (C.field_refs field) observations
}.

Theorem complete_field_children_retain_the_exact_carrier_count_and_types :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
  List.length observations = List.length (C.field_refs field) /\
  Forall (RegisteredChild source extended) observations.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations [Hcarrier Hunkeyed Hchildren].
  split.
  - destruct Hcarrier as [Hselected]. eapply Fields.a_selected_typed_field_recovers_the_complete_original_field. exact Hselected.
  - split; [symmetry; now apply Forall2_length in Hchildren|].
    induction Hchildren as [|reference [value expected] references observations Hchild Htail IH].
    + constructor.
    + constructor; [eapply actual_recursive_and_native_children_derive_registered_typing; exact Hchild|exact IH].
Qed.

Theorem each_observed_child_keeps_its_exact_field_occurrence_and_backward_target :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations index observation,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations ->
  nth_error observations index = Some observation ->
  exists reference category target declaration,
    SourceFieldOccurrence source frames ambient binder_roster parent position canonical_source row_index row projection
      schema field typed index reference category extended /\
    ChildAt source extended reference (fst observation) (snd observation) /\
    reference < parent /\ nth_error (nodes source) reference = Some target /\
    nth_error (Q.context_signature (context source)) (fst target) = Some declaration /\
    Q.signature_operator_id declaration = fst target /\ Q.HeaderMatches declaration (C.node_op (snd target)) /\
    C.core_category (C.node_op (snd target)) = category.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations index observation [Hcarrier Hunkeyed Hchildren] Hobservation.
  destruct (Fields.every_right_occurrence_has_its_exact_left_observation _ _ _ _ _ Hchildren index observation Hobservation)
    as [reference [Hreference Hchild]].
  destruct (Fields.every_original_reference_has_its_exact_category_and_frame_transition
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcarrier Hreference)
    as [category [Hoccurrence Htyped]].
  destruct (Fields.each_field_occurrence_retains_its_actual_backward_source_target
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoccurrence)
    as [target [declaration Htarget]].
  exists reference, category, target, declaration. split; [exact Hoccurrence|]. split; assumption.
Qed.

Theorem unkeyed_field_children_keep_the_incoming_frames :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations -> extended = frames.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations [Hcarrier Hunkeyed Hchildren].
  destruct Hcarrier as [_ _ _ Hframes]. eapply Fields.ordinary_fields_keep_the_incoming_lexical_frames; [|exact Hframes].
  eapply unkeyed_fields_have_no_scope_carrier. exact Hunkeyed.
Qed.

Theorem complete_field_children_cannot_omit_a_repeated_occurrence :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations,
  List.length observations <> List.length (C.field_refs field) ->
  ~ FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
      schema field typed extended observations.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations Hlength Hchildren.
  apply Hlength. exact (proj1 (proj2 (complete_field_children_retain_the_exact_carrier_count_and_types
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hchildren))).
Qed.

Theorem derived_homogeneous_results_type_every_collection_child : forall source frames observations element,
  Forall (RegisteredChild source frames) observations ->
  Forall (fun observation => snd observation = element) observations ->
  Forall2 (T.RegisteredTyped (View.context_sorts (value_context source))
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope frames ambient)) (map fst observations) (repeat element (List.length observations)).
Proof.
  intros source frames observations element Htyped. induction Htyped as [|[value result] observations Hhead Htail IH];
    intros Hresults; [constructor|].
  inversion Hresults; subst. cbn in *. constructor; [unfold RegisteredChild in Hhead; cbn in Hhead; congruence|auto].
Qed.

Theorem a_wrong_derived_result_refuses_homogeneous_collection_typing : forall observations element observation,
  In observation observations -> snd observation <> element ->
  ~ Forall (fun selected : ChildObservation => snd selected = element) observations.
Proof.
  intros observations element observation Hin Hwrong Hall. apply Hwrong.
  now apply Forall_forall with (x := observation) in Hall.
Qed.

Definition FieldRoster (field : C.Field) (observations : list ChildObservation) :=
  combine (C.field_refs field) observations.

Theorem the_complete_field_roster_retains_every_actual_child :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations ->
  Forall (fun pair => ChildAt source extended (fst pair) (fst (snd pair)) (snd (snd pair)))
    (FieldRoster field observations).
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations [_ _ Hchildren].
  unfold FieldRoster. induction Hchildren; cbn; constructor; assumption.
Qed.

Theorem selecting_complete_field_pairs_preserves_actual_child_typing :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations selected,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations ->
  incl selected (FieldRoster field observations) ->
  Forall (RegisteredChild source extended) (map snd selected).
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations selected Hfield Hincluded.
  pose proof (the_complete_field_roster_retains_every_actual_child
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfield) as Hchildren.
  apply Forall_map. apply Forall_forall. intros [reference [value result]] Hin. cbn.
  apply Forall_forall with (x := (reference, (value, result))) in Hchildren;
    [|apply Hincluded; exact Hin].
  eapply actual_recursive_and_native_children_derive_registered_typing. exact Hchildren.
Qed.

Variable argument_child_observed : Source -> S.SourceOwner -> list O.Frame -> nat ->
  Construct.S.Value -> F.Value -> nat -> Prop.

Definition ArgumentHandoff source owner frames arguments selected :=
  Forall2 (fun argument pair => argument_child_observed source owner frames
    (fst pair) argument (fst (snd pair)) (snd (snd pair))) arguments selected.

Definition UnkeyedDeclared kind := kind = D.ListKind \/ kind = D.BagKind \/ kind = D.SetKind.

Record CollectionHeadAt source owner frames supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared : Prop := {
  collection_head_owner : owner = View.context_owner (value_context source);
  collection_head_supplied : supplied = K.LogicApplication operator arguments;
  collection_head_source : Construct.SourceApply construction_sorts authored_arena authored_root shape;
  collection_head_enum : Construct.apply_operator shape =
    Construct.CollectionOperator result element (Typing.runtime_collection_kind declared);
  collection_head_mode : Construct.apply_mode shape = None;
  collection_head_sort : nth_error construction_sorts result =
    Some (Construct.CollectionSort (Typing.runtime_collection_kind declared) None element);
  collection_head_descriptor : D.lookup result (View.context_sorts (value_context source)) =
    Some (D.Collection declared None element);
  collection_head_unkeyed : UnkeyedDeclared declared;
  collection_head_operator : View.context_operators (value_context source) operator =
    Some (Construct.apply_operator shape);
  collection_head_arguments : ArgumentHandoff source owner frames arguments selected
}.

Theorem supplied_collection_heads_derive_the_exact_operator_contract :
  forall source owner frames supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared,
  CollectionHeadAt source owner frames supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared ->
  Typing.OperatorNodeContract (value_context source) operator
    (repeat element (List.length selected)) result.
Proof.
  intros source owner frames supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared Hhead.
  destruct Hhead as [Howner Hsupplied Hsource Henum Hmode Hsort Hdescriptor Hkind Hoperator Harguments].
  rewrite Henum in Hoperator.
  eapply Typing.operator_collection with (mode := None); [exact Hoperator|].
  constructor. exists declared, None. split; [exact Hdescriptor|]. split; [reflexivity|].
  assert (Hrepeat : Forall (eq element) (repeat element (List.length selected))).
  { induction (List.length selected); constructor; auto. }
  destruct Hkind as [Hkind|[Hkind|Hkind]]; subst declared; cbn; auto.
Qed.

Theorem selected_collection_heads_and_actual_field_children_derive_registered_typing :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations selected owner supplied construction_sorts authored_arena authored_root
    shape operator arguments result element declared,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations ->
  incl selected (FieldRoster field observations) ->
  CollectionHeadAt source owner extended supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  Forall (fun observation => snd observation = element) (map snd selected) ->
  T.RegisteredTyped (View.context_sorts (value_context source))
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope extended ambient) (F.Node operator (map fst (map snd selected))) result.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations selected owner supplied construction_sorts authored_arena authored_root
    shape operator arguments result element declared Hfield Hincluded Hhead Hscope Hresults.
  pose proof (selecting_complete_field_pairs_preserves_actual_child_typing
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfield Hincluded) as Htyped.
  pose proof (derived_homogeneous_results_type_every_collection_child
    _ _ _ _ Htyped Hresults) as Hvalues.
  rewrite length_map in Hvalues.
  eapply T.RegisteredNode with (arguments := repeat element (List.length selected)); [exact Hscope| | | |exact Hvalues].
  - exists (D.Collection declared None element). exact (collection_head_descriptor _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead).
  - assert (Hknown : forall values results,
      Forall2 (T.RegisteredTyped (View.context_sorts (value_context source))
        (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
        (O.lexical_scope extended ambient)) values results ->
      Forall (T.RegisteredSort (View.context_sorts (value_context source))) results).
    { intros values results Hroster. induction Hroster; constructor;
        [eapply T.registered_typing_requires_known_result_sorts; exact H|exact IHHroster]. }
    eapply Hknown. exact Hvalues.
  - eapply supplied_collection_heads_derive_the_exact_operator_contract. exact Hhead.
Qed.

Theorem supplied_collection_arguments_retain_every_selected_position :
  forall source owner frames supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared,
  CollectionHeadAt source owner frames supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared ->
  List.length arguments = List.length selected /\
  forall index pair, nth_error selected index = Some pair ->
    exists argument, nth_error arguments index = Some argument /\
      argument_child_observed source owner frames (fst pair) argument (fst (snd pair)) (snd (snd pair)).
Proof.
  intros source owner frames supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared Hhead.
  destruct Hhead as [_ _ _ _ _ _ _ _ _ Harguments]. split.
  - now apply Forall2_length in Harguments.
  - intros index pair Hpair. unfold ArgumentHandoff in Harguments.
    exact (Fields.every_right_occurrence_has_its_exact_left_observation _ _ _ _ _ Harguments index pair Hpair).
Qed.

Theorem a_missing_supplied_argument_refuses_the_complete_handoff : forall source owner frames arguments selected,
  List.length arguments <> List.length selected -> ~ ArgumentHandoff source owner frames arguments selected.
Proof. intros source owner frames arguments selected Hlength Hhandoff. apply Hlength. now apply Forall2_length in Hhandoff. Qed.

Theorem an_alternate_label_cannot_replace_the_same_supplied_application :
  forall (supplied : Construct.S.Value) operator alternate arguments other_arguments,
  supplied = K.LogicApplication operator arguments ->
  supplied = K.LogicApplication alternate other_arguments -> operator = alternate /\ arguments = other_arguments.
Proof. intros supplied operator alternate arguments other_arguments Hfirst Hsecond. rewrite Hfirst in Hsecond. injection Hsecond. auto. Qed.

Theorem selected_collection_node_support_is_exactly_the_complete_child_support : forall observe operator (selected : list (nat * ChildObservation)),
  T.dependencies observe (F.Node operator (map fst (map snd selected))) = child_support observe (map snd selected).
Proof. reflexivity. Qed.

Corollary complete_normalized_field_selections_derive_the_supplied_collection_type :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations selected owner supplied construction_sorts authored_arena authored_root
    shape operator arguments result element declared category,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations ->
  schema = Q.SchemaCollection (Typing.runtime_collection_kind declared) None category ->
  CompleteUnkeyedSelection declared (FieldRoster field observations) selected ->
  CollectionHeadAt source owner extended supplied selected construction_sorts authored_arena authored_root
    shape operator arguments result element declared ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  Forall (fun observation => snd observation = element) (map snd selected) ->
  T.RegisteredTyped (View.context_sorts (value_context source))
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope extended ambient) (F.Node operator (map fst (map snd selected))) result /\
  List.length arguments = List.length selected /\
  forall observe,
    (exists names, child_support observe (map snd (FieldRoster field observations)) = Some names) <->
    (exists names, T.dependencies observe (F.Node operator (map fst (map snd selected))) = Some names).
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations selected owner supplied construction_sorts authored_arena authored_root
    shape operator arguments result element declared category Hfield Hschema Hselection Hhead Hscope Hresults.
  split.
  - eapply selected_collection_heads_and_actual_field_children_derive_registered_typing;
      [exact Hfield| |exact Hhead|exact Hscope|exact Hresults].
    eapply complete_unkeyed_selection_retains_only_actual_pairs. exact Hselection.
  - split.
    + exact (proj1 (supplied_collection_arguments_retain_every_selected_position
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead)).
    + intros observe. rewrite selected_collection_node_support_is_exactly_the_complete_child_support.
      eapply complete_unkeyed_selection_preserves_complete_support. exact Hselection.
Qed.


End Source.



Theorem appending_source_nodes_preserves_each_selected_lookup : forall A (before after : list A) index value,
  nth_error before index = Some value -> nth_error (before ++ after) index = Some value.
Proof.
  intros A before after index value Hlookup. rewrite nth_error_app1; [exact Hlookup|].
  apply nth_error_Some. rewrite Hlookup. discriminate.
Qed.

Section FieldPrefix.
Context {Grammar Bindings : Type}.
Variable before after : Q.ProjectionContext Grammar Bindings.
Variable sources added : list Q.SourceNode.
Hypothesis signature_prefix : forall index row,
  nth_error (Q.context_signature before) index = Some row ->
  nth_error (Q.context_signature after) index = Some row.
Hypothesis image_prefix : forall index projection,
  nth_error (Q.context_image before) index = Some projection ->
  nth_error (Q.context_image after) index = Some projection.

Theorem an_extended_projection_retains_each_original_selected_row : forall index row projection,
  Q.SelectedProjectionRow before index row projection -> Q.SelectedProjectionRow after index row projection.
Proof.
  intros index row projection [Hrow [Hprojection Hrest]].
  split; [now apply signature_prefix|]. split; [now apply image_prefix|exact Hrest].
Qed.

Theorem an_extended_source_preserves_each_actual_typed_reference : forall parent category reference,
  Admission.TypedReference before sources parent category reference ->
  Admission.TypedReference after (sources ++ added) parent category reference.
Proof.
  intros parent category reference [Hbackward [target [row [Htarget [Hrow Hrest]]]]].
  split; [exact Hbackward|]. exists target, row.
  split; [now apply appending_source_nodes_preserves_each_selected_lookup|].
  split; [now apply signature_prefix|exact Hrest].
Qed.

Theorem source_extension_retains_the_entire_selected_field :
  forall codecs parent position source index row projection schema field typed,
  Fields.SelectedField before sources codecs parent position source index row projection schema field typed ->
  Fields.SelectedField after (sources ++ added) codecs parent position source index row projection schema field typed.
Proof.
  intros codecs parent position source index row projection schema field typed
    [Hsource Hindex Hrow Hheader Hfield Hschema [Hshape Hreferences] Hdecode].
  constructor; try assumption.
  - now apply appending_source_nodes_preserves_each_selected_lookup.
  - now apply an_extended_projection_retains_each_original_selected_row.
  - split; [exact Hshape|].
    unfold Admission.FieldReferencesTyped in *.
    change (Forall2 (Admission.TypedReference after (sources ++ added) parent)
      (Admission.reference_categories schema field) (C.field_refs field)).
    change (Forall2 (Admission.TypedReference before sources parent)
      (Admission.reference_categories schema field) (C.field_refs field)) in Hreferences.
    induction Hreferences; constructor; auto.
    now apply an_extended_source_preserves_each_actual_typed_reference.
Qed.

Theorem source_extension_preserves_the_actual_scope_body_lookup :
  forall category_sorts sorts schema limits frames ambient roster field body extended,
  O.ScopeView category_sorts sorts (map snd sources) schema limits frames ambient roster field body extended ->
  O.ScopeView category_sorts sorts (map snd (sources ++ added)) schema limits frames ambient roster field body extended.
Proof.
  intros category_sorts sorts schema limits frames ambient roster field body extended Hscope.
  destruct Hscope. econstructor; try eassumption.
  rewrite map_app. now apply appending_source_nodes_preserves_each_selected_lookup.
Qed.

Theorem source_extension_preserves_the_field_frame_transition :
  forall category_sorts sorts limits frames ambient roster schema field extended,
  Fields.FieldFrames category_sorts sorts (map snd sources) limits frames ambient roster schema field extended ->
  Fields.FieldFrames category_sorts sorts (map snd (sources ++ added)) limits frames ambient roster schema field extended.
Proof.
  intros category_sorts sorts limits frames ambient roster schema field extended Hframes.
  destruct Hframes.
  - constructor. assumption.
  - apply Fields.scoped_field_frames. now apply source_extension_preserves_the_actual_scope_body_lookup.
Qed.

Theorem a_checked_source_extension_preserves_the_complete_field_carrier :
  forall codecs category_sorts sorts limits frames ambient roster parent position source index row projection schema field typed extended,
  Fields.FieldCarrierAt before sources codecs category_sorts sorts limits frames ambient roster
    parent position source index row projection schema field typed extended ->
  C.well_formed_arena (map snd (sources ++ added)) -> Q.UniqueOperatorPairs (Q.context_signature after) ->
  Fields.FieldCarrierAt after (sources ++ added) codecs category_sorts sorts limits frames ambient roster
    parent position source index row projection schema field typed extended.
Proof.
  intros codecs category_sorts sorts limits frames ambient roster parent position source index row projection schema field typed extended
    [Hselected Harena Hunique Hframes] Harena_after Hunique_after.
  constructor; try assumption.
  - now apply source_extension_retains_the_entire_selected_field.
  - now apply source_extension_preserves_the_field_frame_transition.
Qed.
End FieldPrefix.

Section Fixture.
Import Args NativeBase.
Definition FixtureChildAt boolean source_signature source_context source_nodes := @ChildAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => source_signature) (fun _ => source_context) (fun _ => source_nodes) (fun _ => native_fixture_codecs)
  composed_category_sort composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true)
  (fun _ => [B.fixture_installed_binding])
  (fun _ constructor => if Nat.eqb constructor 99 then Some B.fixture_installed_signature else None)
  (fun _ => native_fixture_installed_sort)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => composed_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then composed_slots else [])
  composed_slot_schema composed_source_type composed_source_name composed_type_name composed_resolve_sort (fun _ => [composed_binder_metadata])
  (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some boolean else None)
  (fun _ root => if Nat.eqb root 1 then Some (boolean_reflected_label boolean) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => Recursive.recursive_fixture_context boolean)
  (fun _ tag => if Nat.eqb tag 0 then Some BooleanCarrier else None)
  nat (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (B.fixture_hol, S state))
  B.fixture_pair B.fixture_plain B.fixture_sequence
  (fun _ _ => 7) (fun _ => [8]) (fun _ _ domain => Nat.eqb domain 8)
  (O.scope_limits 8 8) 8 [] (fun _ => None) (fun _ => [])
  unit Native.fixture_handle (fun _ _ => None) (Native.fixture_ast "bool"%string) (fun _ => "bool"%string)
  (fun _ tag => if Nat.eqb tag 0 then Some Atom.BooleanSchema else None)
  (fun _ _ => None) (fun _ _ => None) (fun _ => true) 1.

Definition FixtureFieldAt boolean source_signature source_context source_nodes := @FieldChildrenAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => source_signature) (fun _ => source_context) (fun _ => source_nodes) (fun _ => native_fixture_codecs)
  composed_category_sort composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true)
  (fun _ => [B.fixture_installed_binding])
  (fun _ constructor => if Nat.eqb constructor 99 then Some B.fixture_installed_signature else None)
  (fun _ => native_fixture_installed_sort)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => composed_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then composed_slots else [])
  composed_slot_schema composed_source_type composed_source_name composed_type_name composed_resolve_sort (fun _ => [composed_binder_metadata])
  (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some boolean else None)
  (fun _ root => if Nat.eqb root 1 then Some (boolean_reflected_label boolean) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => Recursive.recursive_fixture_context boolean)
  (fun _ tag => if Nat.eqb tag 0 then Some BooleanCarrier else None)
  nat (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (B.fixture_hol, S state))
  B.fixture_pair B.fixture_plain B.fixture_sequence
  (fun _ _ => 7) (fun _ => [8]) (fun _ _ domain => Nat.eqb domain 8)
  (O.scope_limits 8 8) 8 [] (fun _ => None) (fun _ => [])
  unit Native.fixture_handle (fun _ _ => None) (Native.fixture_ast "bool"%string) (fun _ => "bool"%string)
  (fun _ tag => if Nat.eqb tag 0 then Some Atom.BooleanSchema else None)
  (fun _ _ => None) (fun _ _ => None) (fun _ => true) 1.

Definition PrefixVariableAt boolean added := @U.VariableAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => native_fixture_nodes boolean ++ added) (fun _ => native_fixture_codecs)
  composed_category_sort (fun _ => composed_sorts).

Theorem the_original_name_observation_survives_a_checked_source_extension : forall boolean added,
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ added)) ->
  PrefixVariableAt boolean added tt 1 0 7 1 2 102 composed_name_row composed_name_projection 0 (7, composed_name_node)
    (C.BoundVariable 0 0) (F.binding 20 20) 20 (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None).
Proof.
  intros boolean added Harena.
  pose proof (native_fixture_name_uses_the_actual_name_producer boolean) as Hname.
  destruct Hname. constructor; try assumption.
  eapply a_checked_source_extension_preserves_the_complete_field_carrier
    with (before := composed_context) (sources := native_fixture_nodes boolean).
  - intros index row Hrow. exact Hrow.
  - intros index projection Hprojection. exact Hprojection.
  - eassumption.
  - exact Harena.
  - exact composed_rows_have_unique_grammar_operator_pairs.
Qed.

Theorem the_retained_name_enters_the_actual_child_relation : forall boolean added,
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ added)) ->
  FixtureChildAt boolean composed_signature composed_context (native_fixture_nodes boolean ++ added)
    tt composed_frames 0 (F.Bound (F.binding 20 20)) 20.
Proof.
  intros boolean added Harena. eapply recursive_child. eapply Recursive.source_leaf. eapply Leaf.variable_leaf.
  exact (the_original_name_observation_survives_a_checked_source_extension boolean added Harena).
Qed.

Definition sequence_node references := C.node (C.core_op 7 48 6 None) [C.ChildRef 1; C.SequenceRefs references].
Definition sequence_added references := [(6, sequence_node references)].

Theorem sequence_parents_have_only_actual_backward_references : forall boolean references,
  Forall (fun reference => reference < 3) references ->
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ sequence_added references)).
Proof.
  intros boolean references Hbackward [|[|[|[|index]]]] observed Hlookup; cbn in Hlookup.
  - injection Hlookup as <-. constructor.
  - injection Hlookup as <-. constructor.
  - injection Hlookup as <-. repeat constructor; lia.
  - injection Hlookup as <-. constructor; [lia|]. now rewrite app_nil_r.
  - destruct index; discriminate.
Qed.
Theorem the_sequence_parent_retains_its_actual_field_carrier : forall boolean references,
  Forall (eq 0) references ->
  Fields.FieldCarrierAt composed_context (native_fixture_nodes boolean ++ sequence_added references)
    native_fixture_codecs (composed_category_sort tt) composed_sorts (O.scope_limits 8 8)
    composed_frames [] [] 3 1 (6, sequence_node references) 6 (B.fixture_row 7) (U.fixture_projection 7)
    (Q.SchemaSequence 8) (C.SequenceRefs references) (G.TypedSequence references) composed_frames.
Proof.
  intros boolean references Hreferences. constructor.
  - constructor; try reflexivity.
    + apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
      reflexivity.
    + repeat split; reflexivity.
    + split; [split; exact I|].
      change (Forall2 (Admission.TypedReference composed_context
        (native_fixture_nodes boolean ++ sequence_added references) 3) (repeat 8 (List.length references)) references).
      assert (Hzero : Admission.TypedReference composed_context
        (native_fixture_nodes boolean ++ sequence_added references) 3 8 0).
      { split; [lia|]. exists (7, composed_name_node), composed_name_row. repeat split; reflexivity. }
      generalize dependent (sequence_added references).
      induction Hreferences as [|reference references Hreference Hreferences IH]; intros added Hzero; cbn.
      * constructor.
      * constructor; [now subst reference|now apply IH].
  - apply sequence_parents_have_only_actual_backward_references.
    eapply Forall_impl; [|exact Hreferences]. intros reference Hreference. subst reference. lia.
  - exact composed_rows_have_unique_grammar_operator_pairs.
  - constructor. intros domain arity body. discriminate.
Qed.

Theorem the_sequence_field_joins_every_repeated_actual_name_child : forall boolean references,
  Forall (eq 0) references ->
  FixtureFieldAt boolean composed_signature composed_context (native_fixture_nodes boolean ++ sequence_added references)
    tt composed_frames [] 3 1 (6, sequence_node references) 6 (B.fixture_row 7) (U.fixture_projection 7)
    (Q.SchemaSequence 8) (C.SequenceRefs references) (G.TypedSequence references) composed_frames
    (repeat (F.Bound (F.binding 20 20), 20) (List.length references)).
Proof.
  intros boolean references Hreferences.
  assert (Harena : C.well_formed_arena (map snd (native_fixture_nodes boolean ++ sequence_added references))).
  { apply sequence_parents_have_only_actual_backward_references.
    eapply Forall_impl; [|exact Hreferences]. intros reference Hreference. subst reference. lia. }
  constructor.
  - exact (the_sequence_parent_retains_its_actual_field_carrier boolean references Hreferences).
  - exists (C.SequenceRefs references). constructor.
  - change (Forall2 (fun reference observation =>
      FixtureChildAt boolean composed_signature composed_context (native_fixture_nodes boolean ++ sequence_added references)
        tt composed_frames reference (fst observation) (snd observation)) references
      (repeat (F.Bound (F.binding 20 20), 20) (List.length references))).
    pose proof (the_retained_name_enters_the_actual_child_relation boolean (sequence_added references) Harena) as Hname.
    clear Harena. generalize dependent (sequence_added references).
    induction Hreferences as [|reference references Hreference Hreferences IH]; intros added Hname; cbn.
    + constructor.
    + constructor; [now subst reference|now apply IH].
Qed.

Example empty_and_repeated_sequences_have_complete_source_children : forall boolean,
  FixtureFieldAt boolean composed_signature composed_context (native_fixture_nodes boolean ++ sequence_added [])
    tt composed_frames [] 3 1 (6, sequence_node []) 6 (B.fixture_row 7) (U.fixture_projection 7)
    (Q.SchemaSequence 8) (C.SequenceRefs []) (G.TypedSequence []) composed_frames [] /\
  FixtureFieldAt boolean composed_signature composed_context (native_fixture_nodes boolean ++ sequence_added [0;0])
    tt composed_frames [] 3 1 (6, sequence_node [0;0]) 6 (B.fixture_row 7) (U.fixture_projection 7)
    (Q.SchemaSequence 8) (C.SequenceRefs [0;0]) (G.TypedSequence [0;0]) composed_frames
    [(F.Bound (F.binding 20 20),20); (F.Bound (F.binding 20 20),20)].
Proof. intros boolean. split; apply the_sequence_field_joins_every_repeated_actual_name_child; repeat constructor. Qed.

Example the_repeated_sequence_has_complete_nonempty_lexical_support :
  child_support (fun _ => None) [(F.Bound (F.binding 20 20),20); (F.Bound (F.binding 20 20),20)] = Some [20;20].
Proof. reflexivity. Qed.

Definition added_row schema := Q.signature_row 8 (G.operator_layout 7 51 8 None)
  (list_ascii_of_string "Fixture::Proc::Field"%string) (inl 12) None [schema].
Definition added_projection observation := Q.machine_row 8 (8%N, [])
  (list_ascii_of_string "Fixture::Proc::Field"%string) [observation].
Definition extended_signature schema := composed_signature ++ [added_row schema].
Definition extended_context schema observation : Q.ProjectionContext unit unit :=
  Q.projection_context unit unit tt tt (extended_signature schema)
    (Q.context_image composed_context ++ [added_projection observation]).
Definition added_node field := C.node (C.core_op 7 51 8 None) [field].
Definition added_sources field := [(8, added_node field)].

Lemma checked_row_rosters_compose_at_their_exact_next_index : forall declarations projections start extra extra_projection,
  Q.RowsCheckedFrom start declarations projections ->
  Q.RowsCheckedFrom (start + List.length declarations) extra extra_projection ->
  Q.RowsCheckedFrom start (declarations ++ extra) (projections ++ extra_projection).
Proof.
  induction declarations as [|declaration declarations IH]; intros [|projection projections] start extra extra_projection Hbefore Hafter;
    cbn in Hbefore; try contradiction.
  - now rewrite Nat.add_0_r in Hafter.
  - destruct Hbefore as [Hdeclaration [Hprojection [Hcompatible Hlater]]].
    cbn. split; [exact Hdeclaration|]. split; [exact Hprojection|]. split; [exact Hcompatible|].
    apply IH; [exact Hlater|]. cbn in Hafter. now rewrite Nat.add_succ_r in Hafter.
Qed.

Theorem each_added_field_row_retains_the_checked_prefix : forall schema observation,
  Q.FieldCompatible 0 1 schema observation -> Q.RowsChecked (extended_context schema observation).
Proof.
  intros schema observation Hfield.
  change (Q.RowsCheckedFrom 0 (extended_signature schema)
    (Q.context_image composed_context ++ [added_projection observation])).
  apply checked_row_rosters_compose_at_their_exact_next_index.
  - exact composed_rows_are_completely_checked.
  - change (Q.RowsCheckedFrom 8 [added_row schema] [added_projection observation]).
    split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [repeat constructor; vm_compute; reflexivity|].
    split; [exact Hfield|exact I].
Qed.

Theorem each_added_row_has_a_fresh_grammar_operator_pair : forall schema,
  Q.UniqueOperatorPairs (extended_signature schema).
Proof.
  intros schema. unfold Q.UniqueOperatorPairs. cbn.
  repeat constructor; cbn; intuition discriminate.
Qed.

Theorem each_original_signature_lookup_survives_the_added_row : forall schema index row,
  nth_error composed_signature index = Some row -> nth_error (extended_signature schema) index = Some row.
Proof. intros. now apply appending_source_nodes_preserves_each_selected_lookup. Qed.

Theorem each_original_projection_lookup_survives_the_added_row : forall schema observation index projection,
  nth_error (Q.context_image composed_context) index = Some projection ->
  nth_error (Q.context_image (extended_context schema observation)) index = Some projection.
Proof. intros. now apply appending_source_nodes_preserves_each_selected_lookup. Qed.

Theorem the_added_parent_preserves_backward_source_order : forall boolean field,
  Forall (fun reference => reference < 3) (C.field_refs field) ->
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ added_sources field)).
Proof.
  intros boolean field Hbackward [|[|[|[|index]]]] observed Hlookup; cbn in Hlookup.
  - injection Hlookup as <-. constructor.
  - injection Hlookup as <-. constructor.
  - injection Hlookup as <-. repeat constructor; lia.
  - injection Hlookup as <-. cbn. now rewrite app_nil_r.
  - destruct index; discriminate.
Qed.

Theorem a_checked_added_field_has_its_exact_source_carrier : forall boolean schema observation field typed,
  Q.FieldCompatible 0 1 schema observation ->
  Admission.StructuralFieldAdmission schema field ->
  Admission.FieldReferencesTyped (extended_context schema observation)
    (native_fixture_nodes boolean ++ added_sources field) 3 schema field ->
  G.decode_typed_field native_fixture_codecs (Q.erase_schema schema) field = Some typed ->
  Fields.NonScope field ->
  Fields.FieldCarrierAt (extended_context schema observation) (native_fixture_nodes boolean ++ added_sources field)
    native_fixture_codecs (composed_category_sort tt) composed_sorts (O.scope_limits 8 8)
    composed_frames [] [] 3 0 (8, added_node field) 8 (added_row schema) (added_projection observation)
    schema field typed composed_frames.
Proof.
  intros boolean schema observation field typed Hcompatible Hstructural Hreferences Hdecode Hnonscope.
  constructor.
  - constructor; try reflexivity; try assumption.
    + apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _
        (each_added_field_row_retains_the_checked_prefix schema observation Hcompatible))). reflexivity.
    + repeat split; reflexivity.
    + split; assumption.
  - apply the_added_parent_preserves_backward_source_order.
    eapply Admission.typed_field_references_are_exact_ordered_backward_references. exact Hreferences.
  - apply each_added_row_has_a_fresh_grammar_operator_pair.
  - constructor. exact Hnonscope.
Qed.

Definition collection_observation kind := Q.field_observation
  (RewriteSourceBoundTyping.P.ProjectInlineValueCollection (Q.collection_code kind)) [] (Q.collection_canonicalize kind).
Definition collection_field kind references := C.CollectionRefs (Q.collection_code kind) (map C.CollectionValue references).

Theorem each_unkeyed_collection_projection_checks_the_actual_single_field : forall kind,
  Q.FieldCompatible 0 1 (Q.SchemaCollection kind None 7) (collection_observation kind).
Proof. intros kind. repeat split; try reflexivity; constructor. Qed.

Theorem native_and_constructor_roots_have_the_actual_collection_category : forall boolean kind references,
  Forall (fun reference => reference = 1 \/ reference = 2) references ->
  Admission.FieldReferencesTyped (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind references)) 3
    (Q.SchemaCollection kind None 7) (collection_field kind references).
Proof.
  intros boolean kind references Hreferences.
  unfold Admission.FieldReferencesTyped, collection_field.
  rewrite value_collection_references_retain_the_exact_ordered_roster.
  cbn [Admission.reference_categories]. rewrite length_map.
  assert (Hnative : Admission.TypedReference
    (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind references)) 3 7 1).
  { split; [lia|]. exists (2, native_fixture_node boolean), (B.fixture_row 3). repeat split; reflexivity. }
  assert (Hconstructor : Admission.TypedReference
    (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind references)) 3 7 2).
  { split; [lia|]. exists (0, composed_ordinary_node), (B.fixture_row 0). repeat split; reflexivity. }
  fold (collection_field kind references).
  generalize dependent (added_sources (collection_field kind references)).
  induction Hreferences as [|reference references Hreference Hreferences IH]; intros added Hnative Hconstructor; cbn.
  - constructor.
  - constructor; [destruct Hreference; subst; assumption|now apply IH].
Qed.

Theorem every_unkeyed_collection_retains_its_actual_source_field : forall boolean kind references,
  Forall (fun reference => reference = 1 \/ reference = 2) references ->
  Fields.FieldCarrierAt (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind references))
    native_fixture_codecs (composed_category_sort tt) composed_sorts (O.scope_limits 8 8)
    composed_frames [] [] 3 0 (8, added_node (collection_field kind references)) 8
    (added_row (Q.SchemaCollection kind None 7)) (added_projection (collection_observation kind))
    (Q.SchemaCollection kind None 7) (collection_field kind references)
    (G.TypedCollection (Q.collection_code kind) (map C.CollectionValue references)) composed_frames.
Proof.
  intros boolean kind references Hreferences. apply a_checked_added_field_has_its_exact_source_carrier.
  - apply each_unkeyed_collection_projection_checks_the_actual_single_field.
  - split; [split; [reflexivity|]|exact I]. apply Forall_map. apply Forall_forall. intros. exact I.
  - now apply native_and_constructor_roots_have_the_actual_collection_category.
  - cbn [Q.erase_schema G.decode_typed_field collection_field]. now rewrite Nat.eqb_refl.
  - intros domain arity body. discriminate.
Qed.

Definition ExtendedVariableAt boolean schema observation added := @U.VariableAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => extended_signature schema) (fun _ => extended_context schema observation)
  (fun _ => native_fixture_nodes boolean ++ added) (fun _ => native_fixture_codecs)
  composed_category_sort (fun _ => composed_sorts).

Theorem the_original_name_retains_its_producer_and_field_in_the_extended_signature :
  forall boolean schema observation added,
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ added)) ->
  ExtendedVariableAt boolean schema observation added tt 1 0 7 1 2 102 composed_name_row composed_name_projection
    0 (7, composed_name_node) (C.BoundVariable 0 0) (F.binding 20 20) 20
    (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None).
Proof.
  intros boolean schema observation added Harena.
  pose proof (native_fixture_name_uses_the_actual_name_producer boolean) as Hname.
  destruct Hname as [Hbound Hsignature Hkind Hschema Hpayload Hmain Hfields Hcarrier Hreference Hexpected Hdecode].
  constructor; try assumption; try reflexivity.
  - destruct Hbound.
    constructor; try assumption; reflexivity.
  - eapply a_checked_source_extension_preserves_the_complete_field_carrier
      with (before := composed_context) (sources := native_fixture_nodes boolean).
    + apply each_original_signature_lookup_survives_the_added_row.
    + apply each_original_projection_lookup_survives_the_added_row.
    + eassumption.
    + exact Harena.
    + apply each_added_row_has_a_fresh_grammar_operator_pair.
Qed.

Theorem the_extended_name_enters_the_same_actual_child_relation : forall boolean schema observation added,
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ added)) ->
  FixtureChildAt boolean (extended_signature schema) (extended_context schema observation)
    (native_fixture_nodes boolean ++ added) tt composed_frames 0 (F.Bound (F.binding 20 20)) 20.
Proof.
  intros boolean schema observation added Harena.
  eapply recursive_child. eapply Recursive.source_leaf. eapply Leaf.variable_leaf.
  exact (the_original_name_retains_its_producer_and_field_in_the_extended_signature boolean schema observation added Harena).
Qed.

Theorem the_existing_native_join_enters_the_extended_source_context : forall boolean schema observation added frames,
  NoDup (map F.binder_identity (O.lexical_scope frames [])) ->
  FixtureChildAt boolean (extended_signature schema) (extended_context schema observation)
    (native_fixture_nodes boolean ++ added) tt frames 1 (F.Atom 61) 10.
Proof.
  intros boolean schema observation added frames Hunique.
  pose proof (Native.the_actual_boolean_source_supplies_both_complete_joins
    (fun _ => true) 1 boolean (boolean_index boolean)) as [Hnative Hdecoded].
  unfold FixtureChildAt. eapply native_child with (ci := 0) (ordinal := 3) (ri := 2) (category := 0)
    (variant := 3) (entry := 3) (row := B.fixture_row 3) (projection := U.fixture_projection 3)
    (canonical_source := (2, native_fixture_node boolean)) (tag := 0) (coefficient := boolean_index boolean)
    (literal := S.BooleanLiteral boolean) (bytes := boolean_bytes boolean) (schema := Atom.BooleanSchema)
    (label := boolean_reflected_label boolean) (owner := native_fixture_owner).
  - split; [|exact Hdecoded]. destruct Hnative. constructor; try assumption; try reflexivity.
    + destruct native_source_row. constructor; try assumption; reflexivity.
    + inversion native_source_payload; subst. constructor; assumption.
    + exists boolean_codec. split; [reflexivity|]. destruct boolean; reflexivity.
    + destruct boolean; reflexivity.
  - exact Hunique.
Qed.

Definition optional_observation := Q.field_observation
  (RewriteSourceBoundTyping.P.ProjectOptionalSequence
    (Q.abstract_template (90%N, [])) (Q.abstract_template (91%N, []))) [(90%N, []); (91%N, [])] false.
Definition optional_references (references : option (list nat)) :=
  match references with None => [] | Some selected => selected end.

Theorem the_optional_sequence_row_has_distinct_checked_templates :
  Q.FieldCompatible 0 1 (Q.SchemaOptionalSequence 8) optional_observation.
Proof. repeat constructor; vm_compute; congruence. Qed.

Theorem every_optional_name_occurrence_has_its_actual_target_category : forall boolean references,
  Forall (eq 0) (optional_references references) ->
  Admission.FieldReferencesTyped (extended_context (Q.SchemaOptionalSequence 8) optional_observation)
    (native_fixture_nodes boolean ++ added_sources (C.OptionalSequenceRefs references)) 3
    (Q.SchemaOptionalSequence 8) (C.OptionalSequenceRefs references).
Proof.
  intros boolean [references|] Hreferences; [|constructor].
  cbn in Hreferences.
  change (Forall2 (Admission.TypedReference (extended_context (Q.SchemaOptionalSequence 8) optional_observation)
    (native_fixture_nodes boolean ++ added_sources (C.OptionalSequenceRefs (Some references))) 3)
    (repeat 8 (List.length references)) references).
  assert (Hzero : Admission.TypedReference (extended_context (Q.SchemaOptionalSequence 8) optional_observation)
    (native_fixture_nodes boolean ++ added_sources (C.OptionalSequenceRefs (Some references))) 3 8 0).
  { split; [lia|]. exists (7, composed_name_node), composed_name_row. repeat split; reflexivity. }
  generalize dependent (added_sources (C.OptionalSequenceRefs (Some references))).
  induction Hreferences as [|reference references Hreference Hreferences IH]; intros added Hzero; cbn.
  - constructor.
  - constructor; [now subst reference|now apply IH].
Qed.

Theorem each_optional_sequence_retains_its_complete_actual_source_children : forall boolean references,
  Forall (eq 0) (optional_references references) ->
  FixtureFieldAt boolean (extended_signature (Q.SchemaOptionalSequence 8))
    (extended_context (Q.SchemaOptionalSequence 8) optional_observation)
    (native_fixture_nodes boolean ++ added_sources (C.OptionalSequenceRefs references))
    tt composed_frames [] 3 0 (8, added_node (C.OptionalSequenceRefs references)) 8
    (added_row (Q.SchemaOptionalSequence 8)) (added_projection optional_observation)
    (Q.SchemaOptionalSequence 8) (C.OptionalSequenceRefs references) (G.TypedOptionalSequence references) composed_frames
    (repeat (F.Bound (F.binding 20 20), 20) (List.length (optional_references references))).
Proof.
  intros boolean references Hreferences.
  pose proof (every_optional_name_occurrence_has_its_actual_target_category boolean references Hreferences) as Htyped.
  assert (Harena : C.well_formed_arena
    (map snd (native_fixture_nodes boolean ++ added_sources (C.OptionalSequenceRefs references)))).
  { apply the_added_parent_preserves_backward_source_order.
    eapply Admission.typed_field_references_are_exact_ordered_backward_references. exact Htyped. }
  constructor.
  - apply a_checked_added_field_has_its_exact_source_carrier.
    + exact the_optional_sequence_row_has_distinct_checked_templates.
    + split; exact I.
    + exact Htyped.
    + reflexivity.
    + intros domain arity body. discriminate.
  - exists (C.OptionalSequenceRefs references). destruct references; constructor.
  - change (Forall2 (fun reference observation =>
      FixtureChildAt boolean (extended_signature (Q.SchemaOptionalSequence 8))
        (extended_context (Q.SchemaOptionalSequence 8) optional_observation)
        (native_fixture_nodes boolean ++ added_sources (C.OptionalSequenceRefs references))
        tt composed_frames reference (fst observation) (snd observation))
      (optional_references references)
      (repeat (F.Bound (F.binding 20 20), 20) (List.length (optional_references references)))).
    pose proof (the_extended_name_enters_the_same_actual_child_relation boolean
      (Q.SchemaOptionalSequence 8) optional_observation (added_sources (C.OptionalSequenceRefs references)) Harena) as Hname.
    clear Harena Htyped. destruct references as [references|]; [|constructor]. cbn in Hreferences.
    generalize dependent (added_sources (C.OptionalSequenceRefs (Some references))).
    induction Hreferences as [|reference references Hreference Hreferences IH]; intros added Hname; cbn.
    + constructor.
    + constructor; [now subst reference|now apply IH].
Qed.

Definition FixtureRecursiveAt boolean source_signature source_context source_nodes := @Recursive.SourceValueAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => source_signature) (fun _ => source_context) (fun _ => source_nodes) (fun _ => native_fixture_codecs)
  composed_category_sort composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true)
  (fun _ => [B.fixture_installed_binding])
  (fun _ constructor => if Nat.eqb constructor 99 then Some B.fixture_installed_signature else None)
  (fun _ => native_fixture_installed_sort)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => composed_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then composed_slots else [])
  composed_slot_schema composed_source_type composed_source_name composed_type_name composed_resolve_sort (fun _ => [composed_binder_metadata])
  (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some boolean else None)
  (fun _ root => if Nat.eqb root 1 then Some (boolean_reflected_label boolean) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => Recursive.recursive_fixture_context boolean)
  (fun _ tag => if Nat.eqb tag 0 then Some BooleanCarrier else None)
  nat (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (B.fixture_hol, S state))
  B.fixture_pair B.fixture_plain B.fixture_sequence
  (fun _ _ => 7) (fun _ => [8]) (fun _ _ domain => Nat.eqb domain 8)
  (O.scope_limits 8 8) 8 [] (fun _ => None) (fun _ => []).

Definition ExtendedUnaryScopeAt boolean schema observation added := @U.UnaryScopeAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => extended_signature schema) (fun _ => extended_context schema observation)
  (fun _ => native_fixture_nodes boolean ++ added) (fun _ => native_fixture_codecs)
  composed_category_sort (fun _ => composed_sorts) (nat * bool)%type composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true).

Theorem the_original_boolean_enters_the_extended_recursive_source_closure : forall boolean schema observation added frames,
  NoDup (map F.binder_identity (O.lexical_scope frames [])) ->
  FixtureRecursiveAt boolean (extended_signature schema) (extended_context schema observation)
    (native_fixture_nodes boolean ++ added) tt frames 1 (F.Atom 61) 10.
Proof.
  intros boolean schema observation added frames Hunique.
  pose proof (Recursive.the_extended_fixture_retains_its_original_native_admission boolean) as Hboolean.
  eapply Recursive.source_leaf. eapply Leaf.boolean_leaf with (ci := 0) (ordinal := 3) (ri := 2)
    (category := 0) (variant := 3) (entry := 3) (row := B.fixture_row 3) (projection := U.fixture_projection 3)
    (canonical_source := (2, native_fixture_node boolean)) (schema := 0) (coefficient := boolean_index boolean)
    (value := boolean) (text := RewriteNativeLiteralTyping.N.encode_boolean boolean) (owner := native_fixture_owner).
  - destruct Hboolean as [Hbound Hsig Hrole Htype Hschema Hschema_payload Hcomplete_schema Hnode Hindex Hselected
      Hheader Hvalue Hpayload Hcomplete_fields Hcodec Hdecode Htext Hnullary Hdecoded Howner Hcategory Hbranch
      Hfingerprint Hcontext_owner Hregistry Hnominal Hsyntax Hcarrier Hnamed Hadmission Hoperator].
    constructor; try assumption; try reflexivity. destruct Hbound. constructor; try assumption; reflexivity.
  - exact Hunique.
Qed.

Theorem the_original_scope_retains_its_complete_source_occurrence : forall boolean schema observation added,
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ added)) ->
  ExtendedUnaryScopeAt boolean schema observation added tt 0 0 0 0 0 0
    (B.fixture_row 0) (U.fixture_projection 0) (B.fixture_descriptor 0)
    2 (0, composed_ordinary_node) "Name"%string "Proc"%string [R.CategoryField 1 R.Required] [Q.SchemaChild 8] 0
    (O.scope_schema 8 7 1 (Some 1)) [C.ChildRef 0] 8 1 1 [F.binding 10 20] 30 20 10
    (O.scope_limits 8 8) composed_frames [] composed_extended.
Proof.
  intros boolean schema observation added Harena.
  pose proof (native_fixture_scope_retains_its_actual_name_and_literal_body boolean) as Hscope.
  destruct Hscope as [Hbinder Hsignature Hkind Hfields Hprefix Hoccurrence Hfunction Hdomain Hbody Hdecode].
  constructor; try assumption; try reflexivity.
  - destruct Hbinder as [Hdescriptor Hnames Hsource_fields Hindices Hactions Hschemas Hmatch Hplan Hcomplete
      Hsource_domain Hsource_body Htag Hbounds Hinvertible].
    constructor; try assumption. destruct Hdescriptor as [Hbound Hindex Hcategory Hconstructor Hdiscriminant Hshape].
    constructor; try assumption. destruct Hbound. constructor; try assumption; reflexivity.
  - destruct Hoccurrence as [Hcarrier Hrest]. split; [|exact Hrest].
    eapply a_checked_source_extension_preserves_the_complete_field_carrier
      with (before := composed_context) (sources := native_fixture_nodes boolean).
    + apply each_original_signature_lookup_survives_the_added_row.
    + apply each_original_projection_lookup_survives_the_added_row.
    + exact Hcarrier.
    + exact Harena.
    + apply each_added_row_has_a_fresh_grammar_operator_pair.
Qed.

Theorem the_original_constructor_retains_its_actual_name_and_scoped_native_body :
  forall boolean schema observation added,
  C.well_formed_arena (map snd (native_fixture_nodes boolean ++ added)) ->
  FixtureRecursiveAt boolean (extended_signature schema) (extended_context schema observation)
    (native_fixture_nodes boolean ++ added) tt composed_frames 2 (F.Node 99 native_fixture_values) 10.
Proof.
  intros boolean schema observation added Harena.
  pose proof (the_complete_constructor_accepts_both_native_boolean_bodies boolean) as Hconstructor.
  destruct Hconstructor as [Hbinding Hsignature Hnode Hindex Hrow Hheader Hparameters Hslots Hmetadata Hfields Hdecode
    Htypedfields Hvalues Hdomains Hoccurrences Hresult Hunique Hscope].
  eapply Recursive.source_constructor with (ci := 0) (ordinal := 0) (ri := 0) (category := 0) (variant := 0) (entry := 0)
    (row := B.fixture_row 0) (projection := U.fixture_projection 0) (binding := B.fixture_installed_binding)
    (canonical_source := (0, composed_ordinary_node)) (leaves := composed_leaves) (slots := composed_slots)
    (stored := map (@Some F.Value) native_fixture_values) (typed_operator := G.typed_op 7 41 0 None)
    (typed_fields := [G.TypedChild 0; G.TypedScope 8 1 1]); [|reflexivity].
  constructor; try assumption; try reflexivity.
  - destruct Hbinding as [Hbound Hrest]. split; [|exact Hrest]. destruct Hbound. constructor; try assumption; reflexivity.
  - intros argument position value expected Hassociation Hvalue Hexpected.
    pose proof Hassociation as [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]].
    destruct argument as [|[|argument]]; cbn in Hvalue, Hexpected, Hleaf.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * eapply required_child_argument with (original := 10) (name := 100) (ty := 20) (type_name := 8)
          (child_category := 8) (child := 0) (child_frames := composed_frames); try reflexivity.
        -- exact Hassociation.
        -- split; [|split; reflexivity]. constructor.
           ++ constructor; try reflexivity; try assumption.
              split; [split; exact I|]. constructor; [|constructor]. split; [lia|].
              exists (7, composed_name_node), composed_name_row. repeat split; reflexivity.
           ++ exact Harena.
           ++ apply each_added_row_has_a_fresh_grammar_operator_pair.
           ++ constructor. intros domain arity body Hequal. discriminate.
        -- eapply Recursive.source_leaf. eapply Leaf.variable_leaf.
           exact (the_original_name_retains_its_producer_and_field_in_the_extended_signature boolean schema observation added Harena).
      * injection Hfield as <-. discriminate Hsource.
      * destruct position; discriminate.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * injection Hfield as <-. discriminate Hsource.
      * eapply unary_binder_argument with (original := 12) (binder := 300) (body_name := 301) (ty := 30)
          (metadata := composed_binder_metadata) (domain_type := 20) (body_type := 10) (domain_name := 8) (result_name := 7)
          (descriptor := B.fixture_descriptor 0) (actions := [R.CategoryField 1 R.Required]) (schemas := [Q.SchemaChild 8])
          (body_tag := 0) (schema := O.scope_schema 8 7 1 (Some 1)) (prefix_fields := [C.ChildRef 0])
          (raw_domain := 8) (arity := 1) (body := 1) (domain_sort := 20) (body_sort := 10) (extended := composed_extended).
        -- constructor; try reflexivity. left. reflexivity.
        -- exact Hassociation.
        -- reflexivity.
        -- exact (the_original_scope_retains_its_complete_source_occurrence boolean schema observation added Harena).
        -- apply the_original_boolean_enters_the_extended_recursive_source_closure.
           change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
      * destruct position; discriminate.
    + destruct argument; discriminate.
Qed.

Definition UnkeyedKind kind := kind = K.AdmissionList \/ kind = K.AdmissionBag \/ kind = K.AdmissionSet.
Definition collection_child reference : ChildObservation :=
  (if Nat.eqb reference 1 then F.Atom 61 else F.Node 99 native_fixture_values, 10).

Lemma the_repeated_collection_roster_selects_only_actual_child_roots :
  Forall (fun reference => reference = 1 \/ reference = 2) [2;1;2].
Proof. repeat (apply Forall_cons; [auto|]). constructor. Qed.

Definition ObservedCollectionField boolean kind references observations :=
  FixtureFieldAt boolean (extended_signature (Q.SchemaCollection kind None 7))
    (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind references))
    tt composed_frames [] 3 0 (8, added_node (collection_field kind references)) 8
    (added_row (Q.SchemaCollection kind None 7)) (added_projection (collection_observation kind))
    (Q.SchemaCollection kind None 7) (collection_field kind references)
    (G.TypedCollection (Q.collection_code kind) (map C.CollectionValue references)) composed_frames
    observations.
Definition CompleteCollectionField boolean kind references :=
  ObservedCollectionField boolean kind references (map collection_child references).

Theorem each_collection_field_joins_its_actual_native_and_recursive_children : forall boolean kind references,
  UnkeyedKind kind -> Forall (fun reference => reference = 1 \/ reference = 2) references ->
  CompleteCollectionField boolean kind references.
Proof.
  intros boolean kind references Hkind Hreferences.
  pose proof (every_unkeyed_collection_retains_its_actual_source_field boolean kind references Hreferences) as Hcarrier.
  pose proof Hcarrier as [_ Harena _ _].
  assert (Hnative : FixtureChildAt boolean (extended_signature (Q.SchemaCollection kind None 7))
    (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind references))
    tt composed_frames 1 (F.Atom 61) 10).
  { apply the_existing_native_join_enters_the_extended_source_context.
    change (NoDup [30; 20]). repeat constructor; cbn; intuition discriminate. }
  assert (Hconstructor : FixtureChildAt boolean (extended_signature (Q.SchemaCollection kind None 7))
    (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind references))
    tt composed_frames 2 (F.Node 99 native_fixture_values) 10).
  { eapply recursive_child.
    exact (the_original_constructor_retains_its_actual_name_and_scoped_native_body boolean
      (Q.SchemaCollection kind None 7) (collection_observation kind) (added_sources (collection_field kind references)) Harena). }
  constructor.
  - exact Hcarrier.
  - destruct Hkind as [Hkind | [Hkind | Hkind]]; subst kind; eexists; constructor.
  - unfold collection_field. rewrite value_collection_references_retain_the_exact_ordered_roster.
    fold (collection_field kind references).
    clear Hcarrier Harena. generalize dependent (added_sources (collection_field kind references)).
    induction Hreferences as [|reference references Hreference Hreferences IH]; intros added Hnative Hconstructor.
    + constructor.
    + constructor; [destruct Hreference; subst; assumption|now apply IH].
Qed.

Example empty_and_repeated_collections_retain_complete_source_evidence : forall boolean kind,
  UnkeyedKind kind -> CompleteCollectionField boolean kind [] /\ CompleteCollectionField boolean kind [2;1;2].
Proof.
  intros boolean kind Hkind. split; apply each_collection_field_joins_its_actual_native_and_recursive_children; try assumption.
  - constructor.
  - exact the_repeated_collection_roster_selects_only_actual_child_roots.
Qed.

Example the_complete_repeated_list_keeps_order_and_the_bag_keeps_multiplicity : forall boolean,
  CompleteCollectionField boolean K.AdmissionList [2;1;2] /\
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionList None 7)
    (collection_field K.AdmissionList [2;1;2]) (collection_field K.AdmissionList [2;1;2]) /\
  CompleteCollectionField boolean K.AdmissionBag [2;1;2] /\
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionBag None 7)
    (collection_field K.AdmissionBag [2;1;2]) (collection_field K.AdmissionBag [1;2;2]).
Proof.
  intros boolean. split.
  - apply each_collection_field_joins_its_actual_native_and_recursive_children;
      [now left|exact the_repeated_collection_roster_selects_only_actual_child_roots].
  - split; [constructor|]. split.
    + apply each_collection_field_joins_its_actual_native_and_recursive_children;
        [right; now left|exact the_repeated_collection_roster_selects_only_actual_child_roots].
    + change (UnkeyedNormalForm (Q.SchemaCollection K.AdmissionBag None 7)
        (collection_field K.AdmissionBag [2;1;2]) (collection_field K.AdmissionBag (Canonical.canonical_bag [2;1;2]))).
      constructor.
Qed.

Example the_complete_repeated_set_keeps_exact_distinct_reference_membership : forall boolean,
  CompleteCollectionField boolean K.AdmissionSet [2;1;2] /\
  UnkeyedNormalForm (Q.SchemaCollection K.AdmissionSet None 7)
    (collection_field K.AdmissionSet [2;1;2]) (collection_field K.AdmissionSet [1;2]).
Proof.
  intros boolean. split.
  - apply each_collection_field_joins_its_actual_native_and_recursive_children;
      [right; now right|exact the_repeated_collection_roster_selects_only_actual_child_roots].
  - change (UnkeyedNormalForm (Q.SchemaCollection K.AdmissionSet None 7)
      (collection_field K.AdmissionSet [2;1;2]) (collection_field K.AdmissionSet (Canonical.canonical_set [2;1;2]))).
    constructor.
Qed.

Example a_real_missing_source_root_cannot_supply_a_child : forall boolean kind frames value result,
  ~ FixtureChildAt boolean (extended_signature (Q.SchemaCollection kind None 7))
    (extended_context (Q.SchemaCollection kind None 7) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind [2;1;2])) tt frames 4 value result.
Proof.
  intros boolean kind frames value result Hchild. unfold FixtureChildAt in Hchild.
  apply every_selected_child_retains_its_actual_source_root in Hchild.
  destruct Hchild as [node Hnode]. discriminate Hnode.
Qed.

Example the_actual_name_child_cannot_discard_its_required_frame : forall boolean schema observation added,
  ~ FixtureChildAt boolean (extended_signature schema) (extended_context schema observation)
    (native_fixture_nodes boolean ++ added) tt [] 0 (F.Bound (F.binding 20 20)) 20.
Proof.
  intros boolean schema observation added Hchild. unfold FixtureChildAt in Hchild.
  apply actual_recursive_and_native_children_derive_registered_typing in Hchild.
  unfold RegisteredChild in Hchild. cbn in Hchild. inversion Hchild; subst. contradiction.
Qed.

Example a_complete_collection_cannot_drop_the_last_repeated_child : forall boolean kind,
  ~ ObservedCollectionField boolean kind [2;1;2] (map collection_child [2;1]).
Proof.
  intros boolean kind Hchildren. unfold ObservedCollectionField, FixtureFieldAt in Hchildren.
  apply complete_field_children_retain_the_exact_carrier_count_and_types in Hchildren.
  destruct Hchildren as [_ [Hlength _]]. discriminate Hlength.
Qed.

Example an_actual_function_child_keeps_its_semantic_result_distinct_from_its_canonical_category :
  FixtureChildAt false composed_signature composed_context composed_nodes tt composed_frames 3
    (F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10))) 30 /\
  composed_category_sort tt (C.core_category (C.node_op composed_hol_node)) = Some 10 /\
  ~ Forall (fun observation : ChildObservation => snd observation = 10)
      [(F.Bind [F.binding 10 20] (F.Bound (F.binding 30 10)), 30)].
Proof.
  split.
  - eapply recursive_child. exact Recursive.the_genuine_hol_source_enters_the_same_recursive_closure.
  - split; [reflexivity|]. intros Hresults. inversion Hresults. discriminate.
Qed.

Example a_real_repeated_collection_has_complete_support_only_with_complete_child_observations : forall boolean kind,
  UnkeyedKind kind -> CompleteCollectionField boolean kind [2;1;2] /\
  child_support (fun _ => Some []) (map collection_child [2;1;2]) = Some [20;20] /\
  child_support (fun _ => None) (map collection_child [2;1;2]) = None.
Proof.
  intros boolean kind Hkind. split.
  - apply each_collection_field_joins_its_actual_native_and_recursive_children;
      [exact Hkind|exact the_repeated_collection_roster_selects_only_actual_child_roots].
  - split; reflexivity.
Qed.

Example the_repeated_source_set_has_complete_selected_agreement :
  let original := map (fun reference => (reference, collection_child reference)) [2;1;2] in
  let selected := map (fun reference => (reference, collection_child reference)) [1;2] in
  SelectedAgreement original /\ CanonicalSetSelection original selected /\
  child_support (fun _ => Some []) (map snd original) = Some [20;20] /\
  child_support (fun _ => Some []) (map snd selected) = Some [20].
Proof.
  cbn zeta. split.
  - apply a_complete_observation_function_supplies_selected_agreement.
  - split; [|split; reflexivity]. split; [|reflexivity].
    intros pair [Hpair | [Hpair | Hfalse]]; [subst pair; cbn; auto|subst pair; cbn; auto|contradiction].
Qed.

Example a_native_process_root_cannot_satisfy_a_name_collection_field : forall boolean kind,
  ~ Admission.FieldReferencesTyped (extended_context (Q.SchemaCollection kind None 8) (collection_observation kind))
      (native_fixture_nodes boolean ++ added_sources (collection_field kind [1])) 3
      (Q.SchemaCollection kind None 8) (collection_field kind [1]).
Proof.
  intros boolean kind Hreferences.
  change (Forall2 (Admission.TypedReference
    (extended_context (Q.SchemaCollection kind None 8) (collection_observation kind))
    (native_fixture_nodes boolean ++ added_sources (collection_field kind [1])) 3) [8] [1]) in Hreferences.
  inversion Hreferences as [|category reference categories references Htarget Hrest]; subst.
  destruct Htarget as [_ [target [row [Hnode [Hrow [Hidentity [Hheader Hcategory]]]]]]].
  cbn in Hnode. injection Hnode as <-. cbn in Hrow. injection Hrow as <-. discriminate Hcategory.
Qed.

End Fixture.

End RewriteUnkeyedFieldCorrespondence.
