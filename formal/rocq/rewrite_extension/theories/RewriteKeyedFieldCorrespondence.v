From Stdlib Require Import Strings.Ascii List Bool PeanoNat Lia Sorting.Permutation Strings.String ZArith NArith.
From IntegratedRewrite Require Import RewriteUnkeyedFieldCorrespondence RewriteProductFieldCorrespondence.
Import ListNotations.
Module Unkeyed := RewriteUnkeyedFieldCorrespondence.RewriteUnkeyedFieldCorrespondence.
Module Product := RewriteUnkeyedFieldCorrespondence.Product.
Module Factors := RewriteProductFieldCorrespondence.RewriteProductFieldCorrespondence.
Module Fields := RewriteUnkeyedFieldCorrespondence.Fields.
Module Q := RewriteUnkeyedFieldCorrespondence.Q.
Module C := RewriteUnkeyedFieldCorrespondence.C.
Module K := RewriteUnkeyedFieldCorrespondence.K.
Module G := RewriteUnkeyedFieldCorrespondence.G.
Module O := RewriteUnkeyedFieldCorrespondence.O.
Module F := RewriteUnkeyedFieldCorrespondence.F.
Module T := RewriteUnkeyedFieldCorrespondence.T.
Module D := RewriteUnkeyedFieldCorrespondence.D.
Module View := RewriteUnkeyedFieldCorrespondence.View.
Module Typing := RewriteUnkeyedFieldCorrespondence.Typing.
Module Construct := RewriteUnkeyedFieldCorrespondence.Construct.
Module Admission := RewriteUnkeyedFieldCorrespondence.Admission.
Module Canonical := RewriteUnkeyedFieldCorrespondence.Canonical.
Module Roots := RewriteUnkeyedFieldCorrespondence.Roots.
Module EG := RewriteProductOccurrence.EG.

Module B := RewriteUnkeyedFieldCorrespondence.B.
Module E := RewriteUnkeyedFieldCorrespondence.E.
Module S := RewriteUnkeyedFieldCorrespondence.S.
Module NativeBase := RewriteUnkeyedFieldCorrespondence.NativeBase.
Module Args := RewriteUnkeyedFieldCorrespondence.Args.
Module H := RewriteUnkeyedFieldCorrespondence.H.
Module R := RewriteUnkeyedFieldCorrespondence.R.
Module Params := RewriteUnkeyedFieldCorrespondence.Params.
Module Types := RewriteUnkeyedFieldCorrespondence.Types.
Module Bytes := RewriteUnkeyedFieldCorrespondence.Bytes.
Module Atom := RewriteUnkeyedFieldCorrespondence.Atom.

Module Native := RewriteUnkeyedFieldCorrespondence.Native.

Module Recursive := RewriteUnkeyedFieldCorrespondence.Recursive.

Module Bridge := RewriteUnkeyedFieldCorrespondence.Bridge.

Module RewriteKeyedFieldCorrespondence.

Definition pair_references (entries : list (nat * nat)) := List.concat (map (fun entry => [fst entry; snd entry]) entries).
Definition collection_pairs entries := map (fun entry => C.CollectionKeyValue (fst entry) (snd entry)) entries.
Definition pathmap_pairs entries := map (fun entry => C.PathMapKeyValue (fst entry) (snd entry)) entries.
Definition collection_field kind entries := C.CollectionRefs (Q.collection_code kind) (collection_pairs entries).
Definition map_field entries := C.PathMapRefs C.PathMapMapMode (pathmap_pairs entries).
Definition set_field keys := C.PathMapRefs C.PathMapSetMode (map C.PathMapKey keys).
Definition neutral_field := C.PathMapRefs C.PathMapNeutralEmpty [].

Inductive KeyedField : Q.SchemaView -> C.Field -> Prop :=
| keyed_collection : forall kind key value entries,
    (kind = K.AdmissionMap \/ kind = K.AdmissionPathMap) ->
    KeyedField (Q.SchemaCollection kind (Some key) value) (collection_field kind entries)
| keyed_neutral : forall key value, KeyedField (Q.SchemaPathMap key value) neutral_field
| keyed_set : forall key value keys, KeyedField (Q.SchemaPathMap key value) (set_field keys)
| keyed_map : forall key value entries, KeyedField (Q.SchemaPathMap key value) (map_field entries).

Theorem keyed_fields_retain_their_incoming_frame_kind : forall schema field,
  KeyedField schema field -> Fields.NonScope field.
Proof. intros schema field Hfield. destruct Hfield; intros domain arity body; discriminate. Qed.

Theorem keyed_collection_references_retain_ordered_pair_boundaries : forall kind entries,
  C.field_refs (collection_field kind entries) = pair_references entries.
Proof. intros kind entries. unfold collection_field, collection_pairs, pair_references. cbn [C.field_refs]. induction entries as [|[key value] entries IH]; cbn in *; congruence. Qed.

Theorem pathmap_map_references_retain_ordered_pair_boundaries : forall entries,
  C.field_refs (map_field entries) = pair_references entries.
Proof. intros entries. unfold map_field, pathmap_pairs, pair_references. cbn [C.field_refs]. induction entries as [|[key value] entries IH]; cbn in *; congruence. Qed.

Theorem pathmap_set_references_retain_every_key_position : forall keys,
  C.field_refs (set_field keys) = keys.
Proof. intros keys. unfold set_field. cbn [C.field_refs]. induction keys; cbn in *; congruence. Qed.

Theorem each_pair_retains_its_even_key_and_odd_value_occurrences : forall entries index key value,
  nth_error entries index = Some (key, value) ->
  nth_error (pair_references entries) (2 * index) = Some key /\
  nth_error (pair_references entries) (2 * index + 1) = Some value.
Proof.
  intros entries. induction entries as [|[first second] entries IH]; intros [|index] key value Hentry; try discriminate.
  - cbn in Hentry. injection Hentry as <- <-. split; reflexivity.
  - change (nth_error entries index = Some (key, value)) in Hentry.
    replace (2 * S index) with (S (S (2 * index))) by lia.
    replace (2 * S index + 1) with (S (S (2 * index + 1))) by lia.
    change (nth_error (pair_references entries) (2 * index) = Some key /\
      nth_error (pair_references entries) (2 * index + 1) = Some value).
    now apply IH.
Qed.

Theorem each_pair_category_keeps_its_even_key_and_odd_value_roles : forall count index (key value : nat),
  index < count ->
  nth_error (List.concat (repeat [key; value] count)) (2 * index) = Some key /\
  nth_error (List.concat (repeat [key; value] count)) (2 * index + 1) = Some value.
Proof.
  intros count. induction count as [|count IH]; intros [|index] key value Hindex; try lia.
  - split; reflexivity.
  - replace (2 * S index) with (S (S (2 * index))) by lia.
    replace (2 * S index + 1) with (S (S (2 * index + 1))) by lia.
    change (nth_error (List.concat (repeat [key; value] count)) (2 * index) = Some key /\
      nth_error (List.concat (repeat [key; value] count)) (2 * index + 1) = Some value).
    apply IH. lia.
Qed.

Theorem keyed_collection_categories_preserve_every_pair_role : forall kind key value entries,
  Admission.reference_categories (Q.SchemaCollection kind (Some key) value) (collection_field kind entries) =
    List.concat (repeat [key; value] (List.length entries)).
Proof. intros. cbn [Admission.reference_categories collection_field]. unfold collection_pairs. now rewrite length_map. Qed.

Theorem explicit_pathmap_categories_remain_mode_directed : forall key value keys entries,
  Admission.reference_categories (Q.SchemaPathMap key value) neutral_field = [] /\
  Admission.reference_categories (Q.SchemaPathMap key value) (set_field keys) = repeat key (List.length keys) /\
  Admission.reference_categories (Q.SchemaPathMap key value) (map_field entries) = List.concat (repeat [key; value] (List.length entries)).
Proof. intros. unfold neutral_field, set_field, map_field, pathmap_pairs. cbn [Admission.reference_categories]. rewrite !length_map. auto. Qed.

Inductive KeyedNormalForm : C.Field -> C.Field -> Prop :=
| normalize_keyed_collection : forall kind entries,
    (kind = K.AdmissionMap \/ kind = K.AdmissionPathMap) -> NoDup (map fst entries) ->
    KeyedNormalForm (collection_field kind entries) (collection_field kind (Canonical.canonical_map entries))
| normalize_neutral : KeyedNormalForm neutral_field neutral_field
| normalize_set : forall keys,
    NoDup keys -> KeyedNormalForm (set_field keys) (set_field (Canonical.canonical_bag keys))
| normalize_map : forall entries,
    NoDup (map fst entries) -> KeyedNormalForm (map_field entries) (map_field (Canonical.canonical_map entries)).

Definition MappedKeyedNormalForm resolve original mapped normalized :=
  Roots.FieldReferencesMapped resolve original mapped /\ KeyedNormalForm mapped normalized.

Theorem canonical_keyed_entries_retain_all_pairs_and_unique_keys : forall entries,
  NoDup (map fst entries) ->
  Permutation entries (Canonical.canonical_map entries) /\ NoDup (map fst (Canonical.canonical_map entries)).
Proof. intros. split; [apply Canonical.canonical_map_preserves_entries|now apply Canonical.canonical_map_preserves_unique_keys]. Qed.

Theorem pathmap_set_sorting_preserves_counts_and_rejects_duplicates : forall keys,
  NoDup keys -> Permutation keys (Canonical.canonical_bag keys) /\ NoDup (Canonical.canonical_bag keys).
Proof.
  intros keys Hunique. pose proof (Canonical.canonical_bag_preserves_multiplicity keys) as Hperm.
  split; [exact Hperm|eapply Permutation_NoDup; eassumption].
Qed.

Theorem repeated_identical_pairs_fail_key_uniqueness : forall (key value : nat) prefix middle suffix,
  ~ NoDup (map fst (prefix ++ (key, value) :: middle ++ (key, value) :: suffix)).
Proof.
  intros key value prefix middle suffix Hunique.
  rewrite map_app in Hunique. apply NoDup_app_remove_l in Hunique.
  cbn in Hunique. inversion Hunique as [|? ? Hfresh _]; subst.
  apply Hfresh. rewrite map_app. apply in_or_app. right. now left.
Qed.

Definition PairObservation := (Unkeyed.ChildObservation * Unkeyed.ChildObservation)%type.
Definition CanonicalEntry := ((nat * nat) * PairObservation)%type.
Definition CanonicalPairSelection (original selected : list CanonicalEntry) :=
  NoDup (map (fun entry => fst (fst entry)) original) /\ Permutation original selected /\
  map fst selected = Canonical.canonical_map (map fst original).
Definition CanonicalKeySelection (original selected : list (nat * Unkeyed.ChildObservation)) :=
  NoDup (map fst original) /\ Unkeyed.CanonicalBagSelection original selected.

Theorem canonical_pair_order_can_retain_every_complete_entry : forall original,
  NoDup (map (fun entry : CanonicalEntry => fst (fst entry)) original) ->
  exists selected, CanonicalPairSelection original selected.
Proof.
  intros original Hunique.
  pose proof (Canonical.canonical_map_preserves_entries (map fst original)) as Horder.
  apply Permutation_sym in Horder.
  destruct (@Permutation_map_inv CanonicalEntry (nat * nat) fst _ _ Horder) as [selected [Hkeys Hperm]].
  exists selected. split; [exact Hunique|]. split; [exact Hperm|now symmetry].
Qed.

Theorem canonical_key_order_can_retain_every_complete_key : forall original,
  NoDup (map (@fst nat Unkeyed.ChildObservation) original) ->
  exists selected, CanonicalKeySelection original selected.
Proof.
  intros original Hunique. destruct (Unkeyed.canonical_bag_order_transports_every_complete_selected_occurrence original)
    as [selected Hselection]. exists selected. split; assumption.
Qed.

Theorem canonical_pair_selection_preserves_every_observation_and_count : forall original selected pair decide,
  CanonicalPairSelection original selected ->
  Permutation (map snd original) (map snd selected) /\ count_occ decide original pair = count_occ decide selected pair.
Proof. intros original selected pair decide [_ [Hperm _]]. split; [now apply Permutation_map|now apply Permutation_count_occ]. Qed.

Theorem canonical_key_selection_never_uses_set_deduplication : forall original selected pair decide,
  CanonicalKeySelection original selected -> count_occ decide original pair = count_occ decide selected pair.
Proof. intros original selected pair decide [_ Hselection]. eapply Unkeyed.canonical_bag_selection_preserves_full_pair_multiplicity; exact Hselection. Qed.

Definition pair_observations (entries : list PairObservation) := List.concat (map (fun entry => [fst entry; snd entry]) entries).

Lemma pair_observation_membership_is_exactly_either_retained_role : forall entries observation,
  In observation (pair_observations entries) <-> exists entry, In entry entries /\ (observation = fst entry \/ observation = snd entry).
Proof.
  intros entries observation. unfold pair_observations. rewrite in_concat. split.
  - intros [roles [Hin Hrole]]. apply in_map_iff in Hin. destruct Hin as [entry [<- Hin]].
    exists entry. split; [exact Hin|]. cbn in Hrole. intuition congruence.
  - intros [entry [Hin Hrole]]. exists [fst entry; snd entry]. split; [apply in_map_iff; exists entry; auto|]. cbn. intuition congruence.
Qed.

Theorem complete_pair_permutation_preserves_all_child_support : forall observe original selected,
  Permutation original selected ->
  ((exists names, Unkeyed.child_support observe (pair_observations original) = Some names) <->
   (exists names, Unkeyed.child_support observe (pair_observations selected) = Some names)).
Proof.
  intros observe original selected Hperm. apply Unkeyed.equal_selected_value_membership_preserves_support_completeness.
  intros observation. rewrite !pair_observation_membership_is_exactly_either_retained_role.
  split; intros [entry [Hin Hrole]]; exists entry; split; try exact Hrole.
  - eapply Permutation_in; [exact Hperm|exact Hin].
  - eapply Permutation_in; [apply Permutation_sym; exact Hperm|exact Hin].
Qed.

Theorem complete_pair_permutation_preserves_exact_dependency_membership : forall observe original selected before after,
  Permutation original selected ->
  Unkeyed.child_support observe (pair_observations original) = Some before ->
  Unkeyed.child_support observe (pair_observations selected) = Some after ->
  forall name, In name before <-> In name after.
Proof.
  intros observe original selected before after Hperm Hbefore Hafter.
  eapply Unkeyed.equal_selected_value_membership_preserves_complete_support_membership; [|exact Hbefore|exact Hafter].
  intros observation. rewrite !pair_observation_membership_is_exactly_either_retained_role.
  split; intros [entry [Hin Hrole]]; exists entry; split; try exact Hrole.
  - eapply Permutation_in; [exact Hperm|exact Hin].
  - eapply Permutation_in; [apply Permutation_sym; exact Hperm|exact Hin].
Qed.

Theorem selected_product_support_retains_both_key_and_value_roles : forall observe operator key value,
  T.dependencies observe (F.Node operator [fst key;fst value]) = Unkeyed.child_support observe (pair_observations [(key,value)]).
Proof. reflexivity. Qed.

Theorem unknown_key_or_value_support_keeps_the_complete_pair_roster_unknown : forall observe entries entry observation,
  In entry entries -> (observation = fst entry \/ observation = snd entry) ->
  T.dependencies observe (fst observation) = None ->
  Unkeyed.child_support observe (pair_observations entries) = None.
Proof.
  intros observe entries entry observation Hin Hrole Hunknown.
  eapply Unkeyed.one_unknown_child_keeps_the_complete_field_support_unknown; [|exact Hunknown].
  apply pair_observation_membership_is_exactly_either_retained_role. exists entry. auto.
Qed.

Theorem explicit_empty_pathmap_modes_keep_distinct_complete_codecs : forall codecs,
  G.encode_typed_field codecs G.LayoutPathMap G.TypedPathMapEmpty <>
    G.encode_typed_field codecs G.LayoutPathMap (G.TypedPathMapSet []) /\
  G.encode_typed_field codecs G.LayoutPathMap G.TypedPathMapEmpty <>
    G.encode_typed_field codecs G.LayoutPathMap (G.TypedPathMapMap []) /\
  G.encode_typed_field codecs G.LayoutPathMap (G.TypedPathMapSet []) <>
    G.encode_typed_field codecs G.LayoutPathMap (G.TypedPathMapMap []).
Proof. intros. repeat split; discriminate. Qed.

Theorem mode_resolution_keeps_the_selected_explicit_evidence : forall declared observed mode,
  K.resolve_runtime_pathmap_mode declared observed = K.RuntimeModeResolved mode ->
  declared = Some mode \/ observed = Some mode.
Proof. exact K.resolved_pathmap_mode_has_explicit_evidence. Qed.

Section ExactNormalization.
Context {Key : Type}.
Variable key_before : Key -> Key -> Prop.
Variable graph : EG.EGraph.
Variable graph_head : EG.Symbol -> option Bytes.OperatorObservation.
Variable observed_root_sort : nat -> option nat.
Variable exact_key : nat -> option Key.

Record ExactPairKeyAt sorts pair_sort key_sort value_sort
    (input : nat * Unkeyed.ChildObservation) (selected : @Unkeyed.KernelOccurrence Key) : Prop := {
  exact_pair_descriptor : D.lookup pair_sort sorts = Some (D.Product [key_sort; value_sort]);
  exact_pair_class : Unkeyed.kernel_class selected = EG.find (EG.uf graph) (fst input);
  exact_pair_children : exists symbol key_class value_class,
    EG.nodes graph (Unkeyed.kernel_class selected) = [(symbol, [key_class; value_class])] /\
    graph_head symbol = Some (Product.product_head pair_sort) /\
    Bytes.U32Fits pair_sort /\
    observed_root_sort key_class = Some key_sort /\ observed_root_sort value_class = Some value_sort /\
    exact_key key_class = Some (Unkeyed.kernel_key selected);
  exact_pair_observation : snd selected = snd input
}.

Definition ExactPairKeyRoster sorts pair_sort key_sort value_sort :=
  Forall2 (ExactPairKeyAt sorts pair_sort key_sort value_sort).
Definition UniqueKeySelection (original selected : list (@Unkeyed.KernelOccurrence Key)) :=
  Unkeyed.KernelBagSelection key_before original selected /\ NoDup (map (@Unkeyed.kernel_key Key) selected).

Theorem exact_pair_key_acquisition_preserves_all_ordered_pair_observations :
  forall sorts pair_sort key_sort value_sort original keyed,
  ExactPairKeyRoster sorts pair_sort key_sort value_sort original keyed ->
  map snd keyed = map snd original /\ List.length keyed = List.length original.
Proof.
  intros sorts pair_sort key_sort value_sort original keyed Hroster.
  induction Hroster; cbn; [auto|]. destruct H as [_ _ _ Hvalue]. destruct IHHroster. split; congruence.
Qed.

Theorem exact_pair_key_acquisition_uses_the_first_child_key : forall sorts pair_sort key_sort value_sort input selected,
  ExactPairKeyAt sorts pair_sort key_sort value_sort input selected ->
  exists symbol key_class value_class,
    EG.nodes graph (EG.find (EG.uf graph) (fst input)) = [(symbol, [key_class; value_class])] /\
    exact_key key_class = Some (Unkeyed.kernel_key selected) /\
    observed_root_sort key_class = Some key_sort /\ observed_root_sort value_class = Some value_sort.
Proof.
  intros sorts pair_sort key_sort value_sort input selected [_ Hclass [symbol [key_class [value_class
    [Hnodes [Hhead [Hfits [Hkey [Hvalue Hexact]]]]]]]] Hobs].
  exists symbol, key_class, value_class. rewrite <- Hclass. auto.
Qed.

Theorem multiple_stored_heads_refuse_exact_pair_key_acquisition :
  forall sorts pair_sort key_sort value_sort input selected first second rest,
  EG.nodes graph (EG.find (EG.uf graph) (fst input)) = first :: second :: rest ->
  ~ ExactPairKeyAt sorts pair_sort key_sort value_sort input selected.
Proof.
  intros sorts pair_sort key_sort value_sort input selected first second rest Hnodes
    [_ Hclass [symbol [key_class [value_class [Hsingle _]]]] _].
  pose proof (f_equal (EG.nodes graph) Hclass) as Hsame.
  pose proof (eq_trans (eq_sym Hsingle) (eq_trans Hsame Hnodes)) as Hbad.
  discriminate Hbad.
Qed.

Theorem unique_key_normalization_preserves_complete_observations_and_support : forall observe original selected,
  UniqueKeySelection original selected ->
  Permutation (map snd original) (map snd selected) /\
  ((exists names, Unkeyed.child_support observe (map snd original) = Some names) <->
   (exists names, Unkeyed.child_support observe (map snd selected) = Some names)).
Proof.
  intros observe original selected [Hselection Hunique]. split.
  - apply Permutation_map. exact (proj1 Hselection).
  - eapply Unkeyed.kernel_bag_normalization_preserves_complete_support. exact Hselection.
Qed.

Theorem repeated_exact_keys_refuse_every_complete_selection : forall original selected,
  ~ NoDup (map (@Unkeyed.kernel_key Key) original) -> ~ UniqueKeySelection original selected.
Proof.
  intros original selected Hduplicate [[Hperm Hsorted] Hunique]. apply Hduplicate.
  eapply Permutation_NoDup; [apply Permutation_map; apply Permutation_sym; exact Hperm|exact Hunique].
Qed.

Theorem every_normalized_pair_observation_comes_from_the_complete_input :
  forall sorts pair_sort key_sort value_sort original keyed selected,
  ExactPairKeyRoster sorts pair_sort key_sort value_sort original keyed ->
  UniqueKeySelection keyed selected -> Permutation (map snd original) (map snd selected).
Proof.
  intros sorts pair_sort key_sort value_sort original keyed selected Hroster [[Hperm _] _].
  destruct (exact_pair_key_acquisition_preserves_all_ordered_pair_observations _ _ _ _ _ _ Hroster) as [Hvalues _].
  rewrite <- Hvalues. now apply Permutation_map.
Qed.

End ExactNormalization.

Definition runtime_mode mode := match mode with
  | C.PathMapNeutralEmpty => K.RuntimePathMapNeutral
  | C.PathMapSetMode => K.RuntimePathMapSet
  | C.PathMapMapMode => K.RuntimePathMapMap end.

Theorem canonical_mode_transport_preserves_all_three_modes : forall first second,
  runtime_mode first = runtime_mode second -> first = second.
Proof. intros [] [] Hequal; try reflexivity; discriminate. Qed.

Definition mode_code mode := match mode with
  | K.RuntimePathMapNeutral => 0 | K.RuntimePathMapSet => 1 | K.RuntimePathMapMap => 2 end.
Definition mode_head sort mode : Bytes.OperatorObservation :=
  (4294967295%N, [list_ascii_of_string "mettail-theory-pathmap-mode/1";
    RewriteProjectionBytes.M.little_bytes 4 (N.of_nat sort); [ascii_of_nat (mode_code mode)]]).
Definition MarkerAt graph graph_head sort mode root := exists symbol,
  EG.nodes graph (EG.find (EG.uf graph) root) = [(symbol, [])] /\
  graph_head symbol = Some (mode_head sort mode) /\ Bytes.U32Fits sort.

Theorem physical_mode_heads_retain_the_exact_mode : forall sort first second,
  mode_head sort first = mode_head sort second -> first = second.
Proof. intros sort [] [] Hequal; try reflexivity; discriminate. Qed.

Theorem one_marker_class_cannot_carry_two_modes : forall graph graph_head sort first second root,
  MarkerAt graph graph_head sort first root -> MarkerAt graph graph_head sort second root -> first = second.
Proof.
  intros graph graph_head sort first second root [symbol [Hnodes [Hhead Hfits]]] [other [Hother [Hotherhead Hotherfits]]].
  assert (symbol = other) by congruence. subst other.
  apply (physical_mode_heads_retain_the_exact_mode sort). congruence.
Qed.

Theorem nonempty_nodes_cannot_act_as_mode_markers : forall graph graph_head sort mode root symbol child children,
  EG.nodes graph (EG.find (EG.uf graph) root) = [(symbol, child :: children)] ->
  ~ MarkerAt graph graph_head sort mode root.
Proof. intros graph graph_head sort mode root symbol child children Hnodes [other [Hmarker _]]. congruence. Qed.

Definition OptionalMarkerAt graph graph_head sort observed root :=
  match observed, root with
  | None, None => True
  | Some mode, Some marker => MarkerAt graph graph_head sort mode marker
  | _, _ => False
  end.

Record CompletedModeAt graph graph_head sort declared observed original_marker mode marker payload output : Prop := {
  completed_mode_observed : OptionalMarkerAt graph graph_head sort observed original_marker;
  completed_mode_resolution : K.resolve_runtime_pathmap_mode declared observed = K.RuntimeModeResolved mode;
  completed_mode_marker : MarkerAt graph graph_head sort mode marker;
  completed_mode_output : output = EG.find (EG.uf graph) marker :: payload;
  completed_mode_payload : Forall (fun entry => forall other, ~ MarkerAt graph graph_head sort other entry) payload
}.

Theorem completed_modes_keep_one_actual_marker_before_the_complete_payload :
  forall graph graph_head sort declared observed original_marker mode marker payload output,
  CompletedModeAt graph graph_head sort declared observed original_marker mode marker payload output ->
  (declared = Some mode \/ observed = Some mode) /\
  MarkerAt graph graph_head sort mode marker /\ output = EG.find (EG.uf graph) marker :: payload /\
  Forall (fun entry => forall other, ~ MarkerAt graph graph_head sort other entry) payload.
Proof.
  intros graph graph_head sort declared observed original_marker mode marker payload output
    [Hobserved Hresolved Hmarker Houtput Hpayload].
  split; [now apply K.resolved_pathmap_mode_has_explicit_evidence in Hresolved|]. auto.
Qed.

Theorem absent_mode_evidence_refuses_even_an_empty_completed_payload : forall graph graph_head sort original_marker mode marker output,
  ~ CompletedModeAt graph graph_head sort None None original_marker mode marker [] output.
Proof. intros graph graph_head sort original_marker mode marker output [_ Hresolution]. discriminate. Qed.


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

Definition ChildAt := @Unkeyed.ChildAt Source Category Variant Entry Grammar Bindings Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  signature context nodes codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields
  entry_prefix_fields source_field_action source_field_schema all_fields_invertible installed_bindings
  installed_signature installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema source_boolean
  reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor installed_fingerprint
  reflected_fingerprint value_context carrier_view State authored initial implicit_callback variable_callback native_callback
  hol_callback raw_pair plain_field sequence_field raw_result declared_domains admitted_domain
  limits maximum_depth ambient ambient_lookup ambient_carriers
  NativeHandle native_type_handle collection_kind native_ast compact_terminal atom_schemas
  source_string source_integer utf8 payload_limit.

Definition RegisteredChild source frames (observation : Unkeyed.ChildObservation) :=
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient)
    (fst observation) (snd observation).

Definition SourceFieldCarrier source := @Fields.FieldCarrierAt Grammar Bindings (context source) (nodes source) (codecs source)
  (category_sort source) (View.context_sorts (value_context source)) limits.

Definition SourceFieldOccurrence source := @Fields.FieldOccurrenceAt Grammar Bindings (context source) (nodes source) (codecs source)
  (category_sort source) (View.context_sorts (value_context source)) limits.

Record FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations : Prop := {
  field_children_carrier : SourceFieldCarrier source frames ambient binder_roster parent position canonical_source
    row_index row projection schema field typed extended;
  field_children_keyed : KeyedField schema field;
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
    schema field typed extended observations [Hcarrier Hkeyed Hchildren].
  split.
  - destruct Hcarrier as [Hselected]. eapply Fields.a_selected_typed_field_recovers_the_complete_original_field. exact Hselected.
  - split; [symmetry; now apply Forall2_length in Hchildren|].
    induction Hchildren as [|reference [value expected] references observations Hchild Htail IH].
    + constructor.
    + constructor; [eapply Unkeyed.actual_recursive_and_native_children_derive_registered_typing; exact Hchild|exact IH].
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
    schema field typed extended observations index observation [Hcarrier Hkeyed Hchildren] Hobservation.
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

Theorem keyed_field_children_keep_the_incoming_frames :
  forall source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations -> extended = frames.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended observations [Hcarrier Hkeyed Hchildren].
  destruct Hcarrier as [_ _ _ Hframes]. eapply Fields.ordinary_fields_keep_the_incoming_lexical_frames; [|exact Hframes].
  eapply keyed_fields_retain_their_incoming_frame_kind. exact Hkeyed.
Qed.


Variable child_adopted : Source -> S.SourceOwner -> list O.Frame -> nat -> nat -> S.Value -> F.Value -> nat -> Prop.

Definition EntryChildren (entry : CanonicalEntry) :=
  [(fst (fst entry), fst (snd entry)); (snd (fst entry), snd (snd entry))].
Definition EntryValues (entry : CanonicalEntry) := [fst (fst (snd entry)); fst (snd (snd entry))].
Definition EntrySorts (entry : CanonicalEntry) := [snd (fst (snd entry)); snd (snd (snd entry))].
Definition EntryChildrenAt source frames (entry : CanonicalEntry) :=
  Forall (fun child => ChildAt source frames (fst child) (fst (snd child)) (snd (snd child))) (EntryChildren entry).

Record PairAt source frames owner graph graph_head (entry : CanonicalEntry) output symbol operator
    key_class value_class key_argument value_argument pair_sort : Prop := {
  pair_children : EntryChildrenAt source frames entry;
  pair_registry : View.CheckedRegistry (value_context source);
  pair_symbol : Product.SymbolView (value_context source) owner graph_head symbol operator;
  pair_operator : View.context_operators (value_context source) operator = Some (Construct.ProductOperator pair_sort);
  pair_descriptor : D.product_view (View.context_sorts (value_context source)) pair_sort 2 = Some (EntrySorts entry);
  pair_member : Product.NodeMember graph output symbol [key_class; value_class];
  pair_key_adopted : child_adopted source owner frames (fst (fst entry)) key_class key_argument
    (fst (fst (snd entry))) (snd (fst (snd entry)));
  pair_value_adopted : child_adopted source owner frames (snd (fst entry)) value_class value_argument
    (fst (snd (snd entry))) (snd (snd (snd entry)))
}.

Theorem actual_entry_children_derive_both_ordered_factor_types : forall source frames entry,
  EntryChildrenAt source frames entry ->
  Forall2 (T.RegisteredTyped (View.context_sorts (value_context source))
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope frames ambient)) (EntryValues entry) (EntrySorts entry).
Proof.
  intros source frames [[key value] [[key_value key_sort] [value_value value_sort]]] Hchildren.
  inversion Hchildren as [|? ? Hkey Htail]; subst.
  inversion Htail as [|? ? Hvalue Hempty]; subst.
  unfold EntryValues, EntrySorts. cbn. constructor.
  - eapply Unkeyed.actual_recursive_and_native_children_derive_registered_typing; exact Hkey.
  - constructor; [|constructor].
    eapply Unkeyed.actual_recursive_and_native_children_derive_registered_typing; exact Hvalue.
Qed.

Theorem selected_binary_products_derive_their_type_from_actual_children :
  forall source frames owner graph graph_head entry output symbol operator key_class value_class key_argument value_argument pair_sort,
  PairAt source frames owner graph graph_head entry output symbol operator key_class value_class key_argument value_argument pair_sort ->
  NoDup (map F.binder_identity (O.lexical_scope frames ambient)) ->
  T.RegisteredTyped (View.context_sorts (value_context source))
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope frames ambient) (F.Node operator (EntryValues entry)) pair_sort.
Proof.
  intros source frames owner graph graph_head entry output symbol operator key_class value_class key_argument value_argument pair_sort
    [Hchildren Hregistry Hsymbol Hoperator Hdescriptor Hmember Hkey Hvalue] Hscope.
  eapply Typing.registered_products_reuse_the_existing_node_typing_rule;
    [exact Hregistry|exact Hscope|exact Hoperator|exact Hdescriptor|].
  now apply actual_entry_children_derive_both_ordered_factor_types.
Qed.

Theorem selected_binary_products_retain_the_actual_owner_full_head_and_two_positions :
  forall source frames owner graph graph_head entry output symbol operator key_class value_class key_argument value_argument pair_sort,
  PairAt source frames owner graph graph_head entry output symbol operator key_class value_class key_argument value_argument pair_sort ->
  owner = View.context_owner (value_context source) /\ graph_head symbol = Some (Product.product_head pair_sort) /\
  exists stored, In (symbol, stored) (EG.nodes graph (EG.find (EG.uf graph) output)) /\
    List.length stored = 2 /\ EG.args_equiv (EG.uf graph) stored [key_class; value_class].
Proof.
  intros source frames owner graph graph_head entry output symbol operator key_class value_class key_argument value_argument pair_sort
    [Hchildren Hregistry Hsymbol Hoperator Hdescriptor Hmember Hkey Hvalue].
  destruct (Product.an_exact_product_symbol_retains_owner_sort_and_full_head _ _ _ _ _ _ Hsymbol Hoperator)
    as [Howner [Hhead Hfits]].
  split; [exact Howner|]. split; [exact Hhead|].
  exact (Product.node_membership_retains_an_actual_head_and_exact_arity _ _ _ _ Hmember).
Qed.

Theorem complete_pair_children_are_exactly_the_flat_field_observations : forall source frames entries,
  Forall2 (fun reference observation => ChildAt source frames reference (fst observation) (snd observation))
    (pair_references (map fst entries)) (pair_observations (map snd entries)) ->
  Forall (EntryChildrenAt source frames) entries.
Proof.
  intros source frames entries. induction entries as [|[[key value] [[key_value key_sort] [value_value value_sort]]] entries IH];
    intros Hchildren; [constructor|].
  cbn in Hchildren. inversion Hchildren as [|? ? ? ? Hkey Htail]; subst.
  inversion Htail as [|? ? ? ? Hvalue Hrest]; subst.
  constructor.
  - unfold EntryChildrenAt, EntryChildren. cbn. constructor; [exact Hkey|]. constructor; [exact Hvalue|constructor].
  - now apply IH.
Qed.

Theorem canonical_pair_selection_preserves_actual_key_and_value_children : forall source frames original selected,
  Forall2 (fun reference observation => ChildAt source frames reference (fst observation) (snd observation))
    (pair_references (map fst original)) (pair_observations (map snd original)) ->
  CanonicalPairSelection original selected -> Forall (EntryChildrenAt source frames) selected.
Proof.
  intros source frames original selected Hchildren [_ [Hperm _]].
  pose proof (complete_pair_children_are_exactly_the_flat_field_observations _ _ _ Hchildren) as Hall.
  eapply Permutation_Forall; eassumption.
Qed.

Theorem keyed_field_observations_supply_the_complete_selected_pair_children :
  forall source frames binder_roster parent position canonical_source row_index row projection schema field typed extended
    original selected,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    schema field typed extended (pair_observations (map snd original)) ->
  C.field_refs field = pair_references (map fst original) ->
  CanonicalPairSelection original selected -> Forall (EntryChildrenAt source extended) selected.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection schema field typed extended
    original selected [_ _ Hchildren] Hreferences Hselected.
  rewrite Hreferences in Hchildren.
  eapply canonical_pair_selection_preserves_actual_key_and_value_children; eassumption.
Qed.

Theorem a_missing_key_or_value_observation_refuses_the_complete_field :
  forall source frames binder_roster parent position canonical_source row_index row projection schema field typed extended observations,
  List.length observations <> List.length (C.field_refs field) ->
  ~ FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection schema field typed extended observations.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection schema field typed extended observations Hwrong Hfield.
  apply Hwrong. exact (proj1 (proj2 (complete_field_children_retain_the_exact_carrier_count_and_types
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfield))).
Qed.

Definition SelectedPairAt source frames owner graph graph_head pair_sort entry (physical : nat * Unkeyed.ChildObservation) :=
  exists symbol operator key_class value_class key_argument value_argument,
    PairAt source frames owner graph graph_head entry (fst physical) symbol operator
      key_class value_class key_argument value_argument pair_sort /\
    snd physical = (F.Node operator (EntryValues entry), pair_sort).

Theorem every_selected_pair_uses_both_actual_child_types : forall source frames owner graph graph_head pair_sort entries physical,
  Forall2 (SelectedPairAt source frames owner graph graph_head pair_sort) entries physical ->
  NoDup (map F.binder_identity (O.lexical_scope frames ambient)) ->
  Forall (RegisteredChild source frames) (map snd physical) /\
  Forall (fun observation => snd observation = pair_sort) (map snd physical).
Proof.
  intros source frames owner graph graph_head pair_sort entries physical Hselected Hscope.
  induction Hselected as [|entry physical entries physicals Hpair Hrest IH]; cbn; [split; constructor|].
  destruct Hpair as [symbol [operator [key_class [value_class [key_argument [value_argument [Hpair Hvalue]]]]]]].
  destruct IH as [Htypes Hsorts]. rewrite Hvalue. split; constructor; try assumption; [|reflexivity].
  eapply selected_binary_products_derive_their_type_from_actual_children; eassumption.
Qed.

Theorem complete_canonical_and_runtime_pair_selection_retains_all_source_children_and_types :
  forall (Key : Type) (key_before : Key -> Key -> Prop) graph graph_head observed_root_sort exact_key
    source frames binder_roster parent position canonical_source row_index row projection schema field typed extended
    original selected owner pair_sort key_sort value_sort physical keyed normalized,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection schema field typed extended
    (pair_observations (map snd original)) ->
  C.field_refs field = pair_references (map fst original) ->
  CanonicalPairSelection original selected ->
  Forall2 (SelectedPairAt source extended owner graph graph_head pair_sort) selected physical ->
  ExactPairKeyRoster graph graph_head observed_root_sort exact_key (View.context_sorts (value_context source))
    pair_sort key_sort value_sort physical keyed ->
  UniqueKeySelection key_before keyed normalized ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\ extended = frames /\
  Forall (EntryChildrenAt source extended) selected /\
  Forall (RegisteredChild source extended) (map snd normalized) /\
  Forall (fun observation => snd observation = pair_sort) (map snd normalized) /\
  List.length normalized = List.length original.
Proof.
  intros Key key_before graph graph_head observed_root_sort exact_key source frames binder_roster parent position canonical_source
    row_index row projection schema field typed extended original selected owner pair_sort key_sort value_sort physical keyed normalized
    Hfield Hreferences Hcanonical Hphysical Hkeys Hnormalized Hscope.
  pose proof (every_selected_pair_uses_both_actual_child_types _ _ _ _ _ _ _ _ Hphysical Hscope) as [Htypes Hsorts].
  assert (Hvalues : Permutation (map snd physical) (map snd normalized)).
  { eapply every_normalized_pair_observation_comes_from_the_complete_input; eassumption. }
  split; [exact (proj1 (complete_field_children_retain_the_exact_carrier_count_and_types
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfield))|].
  split; [eapply keyed_field_children_keep_the_incoming_frames; exact Hfield|].
  split; [eapply keyed_field_observations_supply_the_complete_selected_pair_children; eassumption|].
  split; [eapply Permutation_Forall; eassumption|].
  split; [eapply Permutation_Forall; eassumption|].
  apply Permutation_length in Hvalues. rewrite !length_map in Hvalues.
  apply Forall2_length in Hphysical. destruct Hcanonical as [_ [Hperm _]]. apply Permutation_length in Hperm.
  exact (eq_sym (eq_trans Hperm (eq_trans Hphysical Hvalues))).
Qed.

Variable collection_argument_observed : Source -> S.SourceOwner -> list O.Frame -> nat -> S.Value -> F.Value -> nat -> Prop.
Definition CollectionHandoff source owner frames arguments (selected : list (nat * Unkeyed.ChildObservation)) :=
  Forall2 (fun argument pair => collection_argument_observed source owner frames (fst pair) argument
    (fst (snd pair)) (snd (snd pair))) arguments selected.

Inductive KeyedModeArguments key pair : D.CollectionKind -> option K.RuntimePathMapMode -> list nat -> Prop :=
| ordinary_map_arguments : forall arguments, Forall (eq pair) arguments -> KeyedModeArguments key pair D.MapKind None arguments
| neutral_arguments : KeyedModeArguments key pair D.PathMapKind (Some K.RuntimePathMapNeutral) []
| set_arguments : forall arguments, Forall (eq key) arguments ->
    KeyedModeArguments key pair D.PathMapKind (Some K.RuntimePathMapSet) arguments
| map_arguments : forall arguments, Forall (eq pair) arguments ->
    KeyedModeArguments key pair D.PathMapKind (Some K.RuntimePathMapMap) arguments.

Record KeyedCollectionHeadAt source graph graph_head owner frames supplied selected construction_sorts authored_arena authored_root shape
    operator arguments result key value pair declared declared_mode resolved_mode : Prop := {
  keyed_head_owner : owner = View.context_owner (value_context source);
  keyed_head_supplied : supplied = K.LogicApplication operator arguments;
  keyed_head_source : Construct.SourceApply construction_sorts authored_arena authored_root shape;
  keyed_head_enum : Construct.apply_operator shape = Construct.CollectionOperator result pair (Typing.runtime_collection_kind declared);
  keyed_head_authored_mode : option_map runtime_mode (Construct.apply_mode shape) = declared_mode;
  keyed_head_sort : nth_error construction_sorts result = Some (Construct.CollectionSort (Typing.runtime_collection_kind declared) (Some key) pair);
  keyed_head_descriptor : D.lookup result (View.context_sorts (value_context source)) = Some (D.Collection declared (Some key) pair);
  keyed_head_pair_descriptor : D.lookup pair (View.context_sorts (value_context source)) = Some (D.Product [key; value]);
  keyed_head_operator : View.context_operators (value_context source) operator = Some (Construct.apply_operator shape);
  keyed_head_arguments : CollectionHandoff source owner frames arguments selected;
  keyed_head_mode_evidence : match declared with
    | D.MapKind => declared_mode = None /\ resolved_mode = None
    | D.PathMapKind => exists observed original_marker mode marker output,
        resolved_mode = Some mode /\
        CompletedModeAt graph graph_head result declared_mode observed original_marker mode marker (map fst selected) output
    | _ => False
    end;
  keyed_head_payload : KeyedModeArguments key pair declared resolved_mode (map (fun entry => snd (snd entry)) selected)
}.

Theorem supplied_keyed_collection_heads_derive_the_exact_mode_directed_operator_contract :
  forall source graph graph_head owner frames supplied selected construction_sorts authored_arena authored_root shape operator arguments
    result key value pair declared declared_mode resolved_mode,
  KeyedCollectionHeadAt source graph graph_head owner frames supplied selected construction_sorts authored_arena authored_root shape operator arguments
    result key value pair declared declared_mode resolved_mode ->
  Typing.OperatorNodeContract (value_context source) operator (map (fun entry => snd (snd entry)) selected) result.
Proof.
  intros source graph graph_head owner frames supplied selected construction_sorts authored_arena authored_root shape operator arguments
    result key value pair declared declared_mode resolved_mode
    [Howner Hsupplied Hsource Henum Hmode Hsort Hdescriptor Hpair Hoperator Harguments Hmode_evidence Hpayload].
  rewrite Henum in Hoperator.
  eapply Typing.operator_collection with (mode := resolved_mode); [exact Hoperator|].
  constructor. exists declared, (Some key). split; [exact Hdescriptor|]. split; [reflexivity|].
  destruct Hpayload; cbn [Typing.KeyRequirement Typing.PathMapArguments K.runtime_pathmap_child_contract].
  all: split; [exists value; exact Hpair|auto].
Qed.

Theorem actual_payload_types_and_supplied_keyed_heads_derive_registered_collection_typing :
  forall source graph graph_head owner frames supplied selected construction_sorts authored_arena authored_root shape operator arguments
    result key value pair declared declared_mode resolved_mode,
  KeyedCollectionHeadAt source graph graph_head owner frames supplied selected construction_sorts authored_arena authored_root shape operator arguments
    result key value pair declared declared_mode resolved_mode ->
  Forall (RegisteredChild source frames) (map snd selected) ->
  NoDup (map F.binder_identity (O.lexical_scope frames ambient)) ->
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope frames ambient)
    (F.Node operator (map (fun entry => fst (snd entry)) selected)) result.
Proof.
  intros source graph graph_head owner frames supplied selected construction_sorts authored_arena authored_root shape operator arguments
    result key value pair declared declared_mode resolved_mode Hhead Hchildren Hscope.
  assert (Htyped : Forall2 (T.RegisteredTyped (View.context_sorts (value_context source))
    (Typing.OperatorNodeContract (value_context source)) (View.literal_sorts (value_context source))
    (O.lexical_scope frames ambient)) (map (fun entry => fst (snd entry)) selected) (map (fun entry => snd (snd entry)) selected)).
  { clear Hhead. induction selected as [|[class [child_value child_sort]] selected IH]; cbn in *.
    - constructor.
    - inversion Hchildren; subst. constructor; [assumption|now apply IH]. }
  eapply T.RegisteredNode; [exact Hscope| | | |exact Htyped].
  - exists (D.Collection declared (Some key) pair). destruct Hhead; assumption.
  - eapply Typing.registered_child_typing_supplies_every_registered_factor_sort. exact Htyped.
  - eapply supplied_keyed_collection_heads_derive_the_exact_mode_directed_operator_contract. exact Hhead.
Qed.

Definition RuntimePayload {Key : Type} (selected : list (@Unkeyed.KernelOccurrence Key)) :=
  map (fun entry => (Unkeyed.kernel_class entry, snd entry)) selected.

Inductive MapFieldSelection : Q.SchemaView -> C.Field -> D.CollectionKind -> option K.RuntimePathMapMode -> list (nat * nat) -> Prop :=
| selected_ordinary_map : forall key value entries,
    MapFieldSelection (Q.SchemaCollection K.AdmissionMap (Some key) value) (collection_field K.AdmissionMap entries) D.MapKind None entries
| selected_legacy_pathmap : forall key value entries,
    MapFieldSelection (Q.SchemaCollection K.AdmissionPathMap (Some key) value) (collection_field K.AdmissionPathMap entries)
      D.PathMapKind (Some K.RuntimePathMapMap) entries
| selected_explicit_pathmap : forall key value entries,
    MapFieldSelection (Q.SchemaPathMap key value) (map_field entries) D.PathMapKind (Some K.RuntimePathMapMap) entries.

Theorem map_field_selection_retains_the_complete_ordered_pair_references : forall schema field declared mode entries,
  MapFieldSelection schema field declared mode entries -> C.field_refs field = pair_references entries.
Proof.
  intros schema field declared mode entries Hfield. destruct Hfield;
    [apply keyed_collection_references_retain_ordered_pair_boundaries
    |apply keyed_collection_references_retain_ordered_pair_boundaries
    |apply pathmap_map_references_retain_ordered_pair_boundaries].
Qed.

Theorem complete_map_fields_derive_supplied_collection_types_after_both_normalizations :
  forall (Key : Type) (key_before : Key -> Key -> Prop) graph graph_head observed_root_sort exact_key
    source frames binder_roster parent position canonical_source row_index row projection schema field typed extended
    original selected owner pair_sort key_sort value_sort physical keyed normalized supplied construction_sorts authored_arena
    authored_root shape operator arguments result declared declared_mode resolved_mode,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection schema field typed extended
    (pair_observations (map snd original)) ->
  MapFieldSelection schema field declared resolved_mode (map fst original) ->
  CanonicalPairSelection original selected ->
  Forall2 (SelectedPairAt source extended owner graph graph_head pair_sort) selected physical ->
  ExactPairKeyRoster graph graph_head observed_root_sort exact_key (View.context_sorts (value_context source))
    pair_sort key_sort value_sort physical keyed ->
  UniqueKeySelection key_before keyed normalized ->
  KeyedCollectionHeadAt source graph graph_head owner extended supplied (RuntimePayload normalized) construction_sorts authored_arena
    authored_root shape operator arguments result key_sort value_sort pair_sort declared declared_mode resolved_mode ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\
  MapFieldSelection schema field declared resolved_mode (map fst original) /\
  List.length normalized = List.length original /\
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient)
    (F.Node operator (map (fun entry => fst (snd entry)) (RuntimePayload normalized))) result.
Proof.
  intros Key key_before graph graph_head observed_root_sort exact_key source frames binder_roster parent position canonical_source
    row_index row projection schema field typed extended original selected owner pair_sort key_sort value_sort physical keyed normalized
    supplied construction_sorts authored_arena authored_root shape operator arguments result declared declared_mode resolved_mode
    Hfield Hshape Hcanonical Hphysical Hkeys Hnormalized Hhead Hscope.
  assert (Hreferences : C.field_refs field = pair_references (map fst original)).
  { eapply map_field_selection_retains_the_complete_ordered_pair_references. exact Hshape. }
  assert (Hcomplete : G.encode_typed_field (codecs source) (Q.erase_schema schema) typed = Some field /\ extended = frames /\
    Forall (EntryChildrenAt source extended) selected /\ Forall (RegisteredChild source extended) (map snd normalized) /\
    Forall (fun observation => snd observation = pair_sort) (map snd normalized) /\
    List.length normalized = List.length original).
  { eapply complete_canonical_and_runtime_pair_selection_retains_all_source_children_and_types; eassumption. }
  destruct Hcomplete as [Hcodec [Hframes [Hchildren [Htypes [Hsorts Hlength]]]]].
  split; [exact Hcodec|]. split; [exact Hshape|]. split; [exact Hlength|].
  eapply actual_payload_types_and_supplied_keyed_heads_derive_registered_collection_typing;
    [exact Hhead| |exact Hscope].
  unfold RuntimePayload. rewrite map_map. exact Htypes.
Qed.

Definition SelectedKeyAt source frames owner graph (observed_root_sort : nat -> option nat) (key_sort : nat) (entry physical : nat * Unkeyed.ChildObservation) :=
  snd physical = snd entry /\ observed_root_sort (EG.find (EG.uf graph) (fst physical)) = Some key_sort /\
  exists argument, child_adopted source owner frames (fst entry) (fst physical) argument (fst (snd entry)) (snd (snd entry)).

Theorem selected_key_adoption_preserves_every_ordered_child_observation :
  forall source frames owner graph observed_root_sort key_sort entries physical,
  Forall2 (SelectedKeyAt source frames owner graph observed_root_sort key_sort) entries physical ->
  map snd physical = map snd entries.
Proof.
  intros source frames owner graph observed_root_sort key_sort entries physical Hkeys.
  induction Hkeys; cbn; [reflexivity|]. destruct H as [Hvalue _]. now rewrite Hvalue, IHHkeys.
Qed.

Theorem complete_pathmap_set_fields_derive_supplied_collection_types_without_dropping_keys :
  forall (Key : Type) (key_before : Key -> Key -> Prop) graph graph_head observed_root_sort exact_key
    source frames binder_roster parent position canonical_source row_index row projection key_category value_category typed extended
    original selected owner pair_sort key_sort value_sort physical keyed normalized supplied construction_sorts authored_arena
    authored_root shape operator arguments result declared_mode,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    (Q.SchemaPathMap key_category value_category) (set_field (map fst original)) typed extended (map snd original) ->
  CanonicalKeySelection original selected ->
  Forall2 (SelectedKeyAt source extended owner graph observed_root_sort key_sort) selected physical ->
  Unkeyed.ExactKeyRoster (EG.find (EG.uf graph)) exact_key physical keyed ->
  UniqueKeySelection key_before keyed normalized ->
  KeyedCollectionHeadAt source graph graph_head owner extended supplied (RuntimePayload normalized) construction_sorts authored_arena
    authored_root shape operator arguments result key_sort value_sort pair_sort D.PathMapKind declared_mode (Some K.RuntimePathMapSet) ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  G.encode_typed_field (codecs source) G.LayoutPathMap typed = Some (set_field (map fst original)) /\
  List.length normalized = List.length original /\
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient)
    (F.Node operator (map (fun entry => fst (snd entry)) (RuntimePayload normalized))) result.
Proof.
  intros Key key_before graph graph_head observed_root_sort exact_key source frames binder_roster parent position canonical_source row_index
    row projection key_category value_category typed extended original selected owner pair_sort key_sort value_sort physical keyed normalized
    supplied construction_sorts authored_arena authored_root shape operator arguments result declared_mode
    Hfield [_ [Hcanonical Horder]] Hadoption Hkeys [[Hnormalized Hsorted] Hunique] Hhead Hscope.
  destruct (complete_field_children_retain_the_exact_carrier_count_and_types
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfield) as [Hcodec [_ Htypes]].
  pose proof (selected_key_adoption_preserves_every_ordered_child_observation _ _ _ _ _ _ _ _ Hadoption) as Hadopted.
  pose proof (Unkeyed.exact_key_acquisition_preserves_every_ordered_child_observation _ _ _ _ Hkeys) as [Hexact _].
  assert (Hobservations : Permutation (map snd original) (map snd normalized)).
  { assert (Hfirst : Permutation (map snd original) (map snd selected)) by now apply Permutation_map.
    assert (Hlast : Permutation (map snd keyed) (map snd normalized)) by now apply Permutation_map.
    eapply Permutation_trans; [exact Hfirst|].
    exact (eq_ind _ (fun observations => Permutation observations (map snd normalized)) Hlast _ (eq_trans Hexact Hadopted)). }
  split; [exact Hcodec|]. split.
  - apply Permutation_length in Hobservations. rewrite !length_map in Hobservations. now symmetry.
  - eapply actual_payload_types_and_supplied_keyed_heads_derive_registered_collection_typing; [exact Hhead| |exact Hscope].
    unfold RuntimePayload. rewrite map_map. eapply Permutation_Forall; eassumption.
Qed.

Theorem neutral_pathmap_fields_derive_supplied_collection_types_with_explicit_empty_mode :
  forall source frames binder_roster parent position canonical_source row_index row projection key_category value_category typed extended
    graph graph_head owner supplied construction_sorts authored_arena authored_root shape operator arguments result key_sort value_sort pair_sort declared_mode,
  FieldChildrenAt source frames binder_roster parent position canonical_source row_index row projection
    (Q.SchemaPathMap key_category value_category) neutral_field typed extended [] ->
  KeyedCollectionHeadAt source graph graph_head owner extended supplied [] construction_sorts authored_arena authored_root shape operator arguments
    result key_sort value_sort pair_sort D.PathMapKind declared_mode (Some K.RuntimePathMapNeutral) ->
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)) ->
  G.encode_typed_field (codecs source) G.LayoutPathMap typed = Some neutral_field /\
  T.RegisteredTyped (View.context_sorts (value_context source)) (Typing.OperatorNodeContract (value_context source))
    (View.literal_sorts (value_context source)) (O.lexical_scope extended ambient) (F.Node operator []) result.
Proof.
  intros source frames binder_roster parent position canonical_source row_index row projection key_category value_category typed extended
    graph graph_head owner supplied construction_sorts authored_arena authored_root shape operator arguments result key_sort value_sort pair_sort declared_mode
    Hfield Hhead Hscope. split.
  - exact (proj1 (complete_field_children_retain_the_exact_carrier_count_and_types _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfield)).
  - eapply actual_payload_types_and_supplied_keyed_heads_derive_registered_collection_typing with (selected := []);
      [exact Hhead|constructor|exact Hscope].
Qed.

End Source.


Section Fixture.
Import Args NativeBase.
Definition FixtureKeyedAt boolean source_signature source_context source_nodes := @FieldChildrenAt unit nat nat nat unit unit (nat * bool)%type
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

Definition pair_projection kind := Q.field_observation
  (RewriteSourceBoundTyping.P.ProjectInlinePairCollection (Q.collection_code kind) (Q.abstract_template (92%N, []))) [(92%N, [])] false.
Definition pathmap_projection := Q.field_observation
  (RewriteSourceBoundTyping.P.ProjectInlinePathMap (Q.abstract_template (90%N, [])) (Q.abstract_template (91%N, []))
    (Q.abstract_template (92%N, [])) (Q.abstract_template (93%N, [])))
  [(90%N, []); (91%N, []); (92%N, []); (93%N, [])] false.
Definition FixtureFieldClaim boolean schema observation field typed observations :=
  FixtureKeyedAt boolean (Unkeyed.extended_signature schema) (Unkeyed.extended_context schema observation)
    (native_fixture_nodes boolean ++ Unkeyed.added_sources field) tt composed_frames [] 3 0
    (8, Unkeyed.added_node field) 8 (Unkeyed.added_row schema) (Unkeyed.added_projection observation)
    schema field typed composed_frames observations.

Theorem keyed_fixture_rows_use_the_existing_checked_projections : forall key value,
  Q.FieldCompatible 0 1 (Q.SchemaCollection K.AdmissionMap (Some key) value) (pair_projection K.AdmissionMap) /\
  Q.FieldCompatible 0 1 (Q.SchemaCollection K.AdmissionPathMap (Some key) value) (pair_projection K.AdmissionPathMap) /\
  Q.FieldCompatible 0 1 (Q.SchemaPathMap key value) pathmap_projection.
Proof.
  intros key value.
  assert (Hpair : forall kind, Q.pair_collection_kind kind ->
    Q.FieldCompatible 0 1 (Q.SchemaCollection kind (Some key) value) (pair_projection kind)).
  { intros kind Hkind. unfold Q.FieldCompatible, pair_projection. split.
    - constructor; [|constructor]. split; [vm_compute; reflexivity|constructor].
    - split; [reflexivity|]. split; [cbn; auto|exact I]. }
  split; [apply Hpair; now left|]. split; [apply Hpair; now right|].
  unfold Q.FieldCompatible, pathmap_projection. split.
  - constructor; [split; [vm_compute; reflexivity|constructor]|].
    constructor; [split; [vm_compute; reflexivity|constructor]|].
    constructor; [split; [vm_compute; reflexivity|constructor]|].
    constructor; [split; [vm_compute; reflexivity|constructor]|constructor].
  - split; [reflexivity|]. split; [repeat split; reflexivity|].
    cbn. repeat constructor; cbn; intuition discriminate.
Qed.

Theorem a_heterogeneous_map_joins_the_actual_name_and_native_source_children : forall boolean,
  FixtureFieldClaim boolean (Q.SchemaCollection K.AdmissionMap (Some 8) 7) (pair_projection K.AdmissionMap)
    (collection_field K.AdmissionMap [(0,1)]) (G.TypedCollection (Q.collection_code K.AdmissionMap) [C.CollectionKeyValue 0 1])
    [(F.Bound (F.binding 20 20),20); (F.Atom 61,10)].
Proof.
  intros boolean. unfold FixtureFieldClaim. constructor.
  - apply Unkeyed.a_checked_added_field_has_its_exact_source_carrier.
    + exact (proj1 (keyed_fixture_rows_use_the_existing_checked_projections 8 7)).
    + repeat split; try reflexivity; constructor; [exact I|constructor].
    + change (Forall2 (Admission.TypedReference
        (Unkeyed.extended_context (Q.SchemaCollection K.AdmissionMap (Some 8) 7) (pair_projection K.AdmissionMap))
        (native_fixture_nodes boolean ++ Unkeyed.added_sources (collection_field K.AdmissionMap [(0,1)])) 3) [8;7] [0;1]).
      constructor.
      * split; [lia|]. exists (7, composed_name_node), composed_name_row. repeat split; reflexivity.
      * constructor; [|constructor]. split; [lia|]. exists (2, native_fixture_node boolean), (B.fixture_row 3).
        repeat split; reflexivity.
    + reflexivity.
    + intros domain arity body. discriminate.
  - constructor. now left.
  - change (Forall2 (fun reference observation =>
        Unkeyed.FixtureChildAt boolean (Unkeyed.extended_signature (Q.SchemaCollection K.AdmissionMap (Some 8) 7))
        (Unkeyed.extended_context (Q.SchemaCollection K.AdmissionMap (Some 8) 7) (pair_projection K.AdmissionMap))
        (native_fixture_nodes boolean ++ Unkeyed.added_sources (collection_field K.AdmissionMap [(0,1)]))
        tt composed_frames reference (fst observation) (snd observation))
      [0;1] [(F.Bound (F.binding 20 20),20); (F.Atom 61,10)]).
    constructor.
    + apply Unkeyed.the_extended_name_enters_the_same_actual_child_relation.
      apply Unkeyed.the_added_parent_preserves_backward_source_order. repeat constructor; lia.
    + constructor; [|constructor]. apply Unkeyed.the_existing_native_join_enters_the_extended_source_context.
      repeat constructor; cbn; intuition discriminate.
Qed.

Example repeated_identical_pairs_cannot_pass_canonical_key_uniqueness :
  ~ NoDup (map fst [(0,1);(0,1)]).
Proof. intros H. inversion H as [|? ? Hfresh _]. apply Hfresh. now left. Qed.

Example repeated_keys_with_distinct_values_cannot_pass_canonical_key_uniqueness :
  ~ NoDup (map fst [(0,1);(0,2)]).
Proof. intros H. inversion H as [|? ? Hfresh _]. apply Hfresh. now left. Qed.

Example distinct_keys_preserve_a_repeated_value_under_sorting :
  Canonical.canonical_map [(2,1);(0,1)] = [(0,1);(2,1)] /\ NoDup (map fst [(2,1);(0,1)]).
Proof. split; [reflexivity|]. repeat constructor; cbn; intuition discriminate. Qed.

Example a_pathmap_set_rejects_a_repeated_key_instead_of_deduplicating :
  ~ NoDup [0;0] /\ Canonical.canonical_bag [0;0] = [0;0].
Proof. split; [intros H; inversion H as [|? ? Hfresh _]; apply Hfresh; now left|reflexivity]. Qed.

Example unknown_key_support_survives_the_complete_pair_roster :
  Unkeyed.child_support (fun _ => None) (pair_observations [((F.Atom 61,10), (F.Bound (F.binding 20 20),20))]) = None.
Proof. reflexivity. Qed.

Theorem an_empty_keyed_carrier_reuses_the_complete_source_field_join : forall boolean schema observation field typed,
  KeyedField schema field -> C.field_refs field = [] ->
  Q.FieldCompatible 0 1 schema observation -> Admission.StructuralFieldAdmission schema field ->
  G.decode_typed_field native_fixture_codecs (Q.erase_schema schema) field = Some typed ->
  FixtureFieldClaim boolean schema observation field typed [].
Proof.
  intros boolean schema observation field typed Hkeyed Hempty Hprojection Hadmission Hdecode.
  unfold FixtureFieldClaim. constructor.
  - apply Unkeyed.a_checked_added_field_has_its_exact_source_carrier; try assumption.
    + unfold Admission.FieldReferencesTyped. rewrite Hempty.
      destruct Hkeyed.
      * rewrite keyed_collection_references_retain_ordered_pair_boundaries in Hempty.
        destruct entries as [|[k v] rest]; [constructor|discriminate].
      * constructor.
      * rewrite pathmap_set_references_retain_every_key_position in Hempty. subst keys. constructor.
      * rewrite pathmap_map_references_retain_ordered_pair_boundaries in Hempty.
        destruct entries as [|[k v] rest]; [constructor|discriminate].
    + now apply keyed_fields_retain_their_incoming_frame_kind in Hkeyed.
  - exact Hkeyed.
  - rewrite Hempty. constructor.
Qed.

Example empty_map_and_all_three_empty_pathmap_modes_have_actual_source_carriers : forall boolean,
  FixtureFieldClaim boolean (Q.SchemaCollection K.AdmissionMap (Some 8) 7) (pair_projection K.AdmissionMap)
    (collection_field K.AdmissionMap []) (G.TypedCollection (Q.collection_code K.AdmissionMap) []) [] /\
  FixtureFieldClaim boolean (Q.SchemaPathMap 8 7) pathmap_projection neutral_field G.TypedPathMapEmpty [] /\
  FixtureFieldClaim boolean (Q.SchemaPathMap 8 7) pathmap_projection (set_field []) (G.TypedPathMapSet []) [] /\
  FixtureFieldClaim boolean (Q.SchemaPathMap 8 7) pathmap_projection (map_field []) (G.TypedPathMapMap []) [].
Proof.
  intros boolean.
  assert (Hmap := proj1 (keyed_fixture_rows_use_the_existing_checked_projections 8 7)).
  assert (Hpath := proj2 (proj2 (keyed_fixture_rows_use_the_existing_checked_projections 8 7))).
  split.
  - eapply an_empty_keyed_carrier_reuses_the_complete_source_field_join;
      [constructor; now left|reflexivity|exact Hmap|repeat split; constructor|reflexivity].
  - split.
    + eapply an_empty_keyed_carrier_reuses_the_complete_source_field_join;
        [constructor|reflexivity|exact Hpath|repeat split; constructor|reflexivity].
    + split; eapply an_empty_keyed_carrier_reuses_the_complete_source_field_join;
        [constructor|reflexivity|exact Hpath|repeat split; constructor|reflexivity
        |constructor|reflexivity|exact Hpath|repeat split; constructor|reflexivity].
Qed.

Example nonempty_neutral_and_mixed_pathmap_entries_fail_source_admission :
  ~ Admission.StructuralFieldAdmission (Q.SchemaPathMap 8 7) (C.PathMapRefs C.PathMapNeutralEmpty [C.PathMapKey 0]) /\
  ~ Admission.StructuralFieldAdmission (Q.SchemaPathMap 8 7) (C.PathMapRefs C.PathMapSetMode [C.PathMapKeyValue 0 1]) /\
  ~ Admission.StructuralFieldAdmission (Q.SchemaPathMap 8 7) (C.PathMapRefs C.PathMapMapMode [C.PathMapKey 0]).
Proof.
  split; [intros [Hshape _]; discriminate|]. split; intros [Hshape _]; inversion Hshape; contradiction.
Qed.

Example binary_descriptors_keep_key_and_value_sorts_in_order :
  D.product_view [(33,D.Product [20;10])] 33 2 = Some [20;10] /\
  D.product_view [(33,D.Product [20;10])] 33 2 <> Some [10;20] /\
  D.product_view [(33,D.Product [10])] 33 2 = None /\
  D.product_view [(33,D.Product [10;10;10])] 33 2 = None.
Proof. repeat split; discriminate || reflexivity. Qed.

Example unknown_value_support_survives_the_complete_pair_roster :
  Unkeyed.child_support (fun _ => None) (pair_observations [((F.Bound (F.binding 20 20),20), (F.Atom 61,10))]) = None.
Proof. reflexivity. Qed.

Example explicit_conflicting_modes_cannot_be_overwritten :
  K.resolve_runtime_pathmap_mode (Some K.RuntimePathMapSet) (Some K.RuntimePathMapMap) = K.RuntimeModeRejected /\
  K.resolve_runtime_pathmap_mode (Some K.RuntimePathMapNeutral) (Some K.RuntimePathMapSet) = K.RuntimeModeRejected.
Proof. split; reflexivity. Qed.

Definition binary_sorts := Product.product_fixture_sorts ++ [(33,D.Product [10;10])].
Definition binary_operators operator := if Nat.eqb operator 65 then Some (Construct.ProductOperator 33)
  else Product.product_fixture_operators operator.
Definition binary_context := View.Build_SourceContext NativeBase.native_fixture_owner binary_sorts
  [(99,([20;30],10))] binary_operators (NativeBase.NativeAdmission NativeBase.native_fixture_carrier).
Definition binary_heads symbol := if Nat.eqb symbol 165 then Some (Product.product_head 33)
  else Product.product_fixture_heads symbol.
Definition binary_graph := EG.mkEGraph Product.identity_union_find (fun class =>
  if Nat.eqb class 5 then [(165,[0;1])] else EG.nodes Product.product_fixture_graph class).

Lemma binary_registry_is_checked : View.CheckedRegistry binary_context.
Proof. split; cbn; repeat constructor; cbn; intuition discriminate. Qed.

Theorem the_binary_fixture_retains_both_actual_native_source_views : forall (value : bool) environment,
  View.SourceValueView binary_context NativeBase.native_fixture_owner environment
    (K.LogicApplication (if value then 61 else 62) []) (F.Atom (if value then 61 else 62)) 10.
Proof.
  intros value environment.
  assert (Hsource : Product.TargetBooleanAt value binary_context tt 0 3 2 0 3 3 (B.fixture_row 3) (RewriteSourceBoundTyping.RewriteSourceBoundTyping.fixture_projection 3)
    1 (2,NativeBase.native_fixture_node value) 0 (NativeBase.boolean_index value) value
    (RewriteNativeLiteralTyping.N.encode_boolean value) NativeBase.native_fixture_owner (if value then 61 else 62) 10).
  { apply Product.existing_boolean_observations_transfer_to_an_exact_target_context;
      [reflexivity|exact binary_registry_is_checked|reflexivity|reflexivity|destruct value; reflexivity]. }
  apply NativeBase.the_source_boolean_derives_its_owner_bound_literal_view with (environment := environment) in Hsource. exact Hsource.
Qed.

Lemma binary_boolean_symbols_are_actual : forall (value : bool),
  Product.SymbolView binary_context NativeBase.native_fixture_owner binary_heads (if value then 161 else 162) (if value then 61 else 62).
Proof.
  intros value. split; [reflexivity|].
  exists (Construct.LiteralOperator 10 (S.BooleanLiteral value)), (Product.boolean_head 10 value).
  split; [destruct value; reflexivity|]. split; [destruct value; reflexivity|]. split.
  - constructor. vm_compute. reflexivity.
  - apply Product.fixture_boolean_heads_fit_the_existing_encoding.
Qed.

Lemma binary_boolean_occurrences_are_actual : forall (value : bool),
  Product.Occurrence binary_graph (Product.SymbolView binary_context NativeBase.native_fixture_owner binary_heads)
    (if value then 0 else 1) (K.LogicApplication (if value then 61 else 62) []).
Proof.
  intros value. eapply Product.occurrence_application with (symbol := if value then 161 else 162) (children := []).
  - apply binary_boolean_symbols_are_actual.
  - apply Product.an_exact_stored_node_supplies_membership. destruct value; now left.
  - constructor.
Qed.

Theorem the_binary_product_has_two_actual_native_factors_in_order : forall environment,
  Product.ProductAt binary_context NativeBase.native_fixture_owner binary_graph binary_heads environment
    5 165 65 [0;1] [K.LogicApplication 61 []; K.LogicApplication 62 []] [F.Atom 61;F.Atom 62] 33 [10;10].
Proof.
  intros environment. constructor.
  - exact binary_registry_is_checked.
  - split; [reflexivity|]. exists (Construct.ProductOperator 33), (Product.product_head 33).
    split; [reflexivity|]. split; [reflexivity|]. split.
    + constructor. vm_compute. reflexivity.
    + apply Product.fixture_product_heads_fit_the_existing_encoding.
  - reflexivity.
  - reflexivity.
  - apply Product.an_exact_stored_node_supplies_membership. now left.
  - constructor; [exact (binary_boolean_occurrences_are_actual true)|].
    constructor; [exact (binary_boolean_occurrences_are_actual false)|constructor].
  - constructor; [exact (proj2 (proj2 (the_binary_fixture_retains_both_actual_native_source_views true environment)))|].
    constructor; [exact (proj2 (proj2 (the_binary_fixture_retains_both_actual_native_source_views false environment)))|constructor].
Qed.

Example the_binary_pair_key_comes_from_its_first_actual_child :
  ExactPairKeyAt binary_graph binary_heads (fun _ => Some 10) (fun class => Some class) binary_sorts
    33 10 10 (5,(F.Node 65 [F.Atom 61;F.Atom 62],33)) ((0,5),(F.Node 65 [F.Atom 61;F.Atom 62],33)).
Proof.
  constructor; try reflexivity. exists 165,0,1.
  split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute;reflexivity|]. auto.
Qed.

End Fixture.

End RewriteKeyedFieldCorrespondence.
