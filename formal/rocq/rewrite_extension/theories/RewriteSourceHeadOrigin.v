From Stdlib Require Import List PeanoNat NArith Lia Arith.Compare_dec Sorting.Permutation Sorting.Sorted.
From IntegratedRewrite Require Import RewriteProjectionArena RewriteProductOccurrence RewriteProjectionResources RewriteProjectionPublication.
Import ListNotations.
Module Arena := RewriteProjectionArena.RewriteProjectionArena.
Module Material := RewriteProjectionArena.M.
Module E := RewriteProjectionArena.E.
Module Q := RewriteProjectionArena.Q.
Module B := RewriteProjectionArena.B.
Module P := RewriteProjectionArena.P.
Module C := RewriteProjectionArena.C.
Module Member := RewriteProductOccurrence.RewriteProductOccurrence.
Module EG := RewriteProductOccurrence.EG.
Module K := RewriteProductOccurrence.K.
Module U := RewriteProjectionResources.RewriteProjectionResources.
Module V := RewriteProjectionPublication.RewriteProjectionPublication.

Module RewriteSourceHeadOrigin.

Definition source_class (roots classes : list nat) source :=
  match nth_error roots source with
  | Some machine => nth_error classes machine
  | None => None
  end.

Theorem source_class_retains_both_exact_lookup_coordinates : forall roots classes source class,
  source_class roots classes source = Some class <->
  exists machine, nth_error roots source = Some machine /\ nth_error classes machine = Some class.
Proof.
  intros roots classes source class. unfold source_class.
  destruct (nth_error roots source) as [machine|] eqn:Hroot.
  - split; [intros Hclass; exists machine; auto|].
    intros [selected [Hselected Hclass]]. injection Hselected as <-. exact Hclass.
  - split; [discriminate|]. intros [selected [Hselected _]]. discriminate.
Qed.

Theorem remapped_children_retain_each_source_occurrence : forall remap before after,
  K.ChildrenRemapped remap before after -> forall index source,
  nth_error before index = Some source ->
  exists target, nth_error after index = Some target /\ remap source = Some target.
Proof.
  intros remap before after Hmapped. induction Hmapped; intros [|index] selected Hselected;
    cbn in Hselected; try discriminate.
  - injection Hselected as <-. exists target. split; [reflexivity|assumption].
  - exact (IHHmapped index selected Hselected).
Qed.

Theorem source_roots_and_class_lookups_compose_without_losing_occurrences :
  forall roots classes requested machine_roots returned,
  K.ChildrenRemapped (nth_error roots) requested machine_roots ->
  K.ChildrenRemapped (nth_error classes) machine_roots returned ->
  K.ChildrenRemapped (source_class roots classes) requested returned.
Proof.
  intros roots classes requested machine_roots returned Hroots.
  revert returned. induction Hroots; intros returned Hclasses; inversion Hclasses; subst.
  - constructor.
  - constructor.
    + unfold source_class. rewrite H. assumption.
    + eapply IHHroots; eassumption.
Qed.

Theorem missing_source_or_machine_roots_cannot_supply_a_class : forall roots classes source machine,
  (nth_error roots source = None \/
    (nth_error roots source = Some machine /\ nth_error classes machine = None)) ->
  source_class roots classes source = None.
Proof. intros roots classes source machine [Hmissing|[Hsource Hmissing]]; unfold source_class; now rewrite Hmissing || rewrite Hsource, Hmissing. Qed.

Section ChildOrder.
Context {Key : Type}.
Variable compare_key : Key -> Key -> comparison.

Definition pair_order (left right : Key * nat) :=
  compare_key (fst left) (fst right) = Lt \/
  (compare_key (fst left) (fst right) = Eq /\ snd left <= snd right).

Inductive ChildrenPrepared (exact_key : nat -> Key) : bool -> list nat -> list nat -> Prop :=
| ordered_children : forall children,
    ChildrenPrepared exact_key false children children
| canonical_children : forall before keyed,
    Permutation (map (fun class => (exact_key class, class)) before) keyed ->
    StronglySorted pair_order keyed ->
    ChildrenPrepared exact_key true before (map snd keyed).

Theorem ordered_children_retain_the_exact_vector : forall exact_key before after,
  ChildrenPrepared exact_key false before after -> after = before.
Proof. intros. inversion H; reflexivity. Qed.

Theorem prepared_children_preserve_the_complete_occurrence_multiset : forall exact_key order before after,
  ChildrenPrepared exact_key order before after -> Permutation before after.
Proof.
  intros exact_key order before after Hprepared. inversion Hprepared; subst.
  - apply Permutation_refl.
  - apply (Permutation_map snd) in H. rewrite map_map in H.
    change (Permutation (map (fun class : nat => class) before) (map snd keyed)) in H.
    now rewrite map_id in H.
Qed.

Theorem prepared_children_keep_every_duplicate_occurrence : forall exact_key order before after class,
  ChildrenPrepared exact_key order before after ->
  count_occ Nat.eq_dec before class = count_occ Nat.eq_dec after class.
Proof.
  intros. apply Permutation_count_occ. eapply prepared_children_preserve_the_complete_occurrence_multiset; eauto.
Qed.

Theorem prepared_children_preserve_exact_arity : forall exact_key order before after,
  ChildrenPrepared exact_key order before after -> length before = length after.
Proof.
  intros. apply Permutation_length. eapply prepared_children_preserve_the_complete_occurrence_multiset; eauto.
Qed.

Theorem canonical_children_retain_complete_key_and_class_pairs : forall exact_key before after,
  ChildrenPrepared exact_key true before after -> exists keyed,
  Permutation (map (fun class => (exact_key class, class)) before) keyed /\
  StronglySorted pair_order keyed /\ after = map snd keyed.
Proof. intros. inversion H; subst. eauto. Qed.

End ChildOrder.

Theorem each_canonical_source_selects_its_materialized_main_node :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    sources emitted roots chunks concrete index source,
  Arena.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error sources index = Some source ->
  exists chunk root declaration projection tokens segments main observation,
    nth_error chunks index = Some chunk /\ nth_error roots index = Some root /\
    nth_error emitted root = Some main /\ nth_error concrete root = Some observation /\
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Q.HeaderMatches declaration (C.node_op (snd source)) /\
    E.MainPayloadOrigin (Q.signature_payload_schema declaration)
      (C.core_payload (C.node_op (snd source))) tokens segments /\
    E.NodeMaterializes (Q.machine_main projection) tokens segments main observation.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete index source Harena Hsource.
  pose proof Harena as [_ [Hlength [_ [_ Hat]]]].
  assert (Hbound : index < length chunks).
  { rewrite Hlength. apply nth_error_Some. rewrite Hsource. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hbound) as [chunk Hchunk].
  destruct (Hat _ _ Hchunk) as [actual [root [Hactual [Hroot Hmaterial]]]].
  assert (actual = source) by congruence. subst actual.
  destruct (Material.the_selected_main_schema_and_payload_occupy_the_exact_root
    _ _ _ _ _ _ _ _ _ Hmaterial)
    as [declaration [projection [tokens [segments [main [observation
      [Hrow [Hpayload [Hnode [Hmain Hobservation]]]]]]]]]].
  pose proof (Material.selected_node_main_root_is_fresh_and_last
    _ _ _ _ _ _ _ _ _ Hmaterial) as [Hfresh _].
  pose proof (Arena.source_and_local_offsets_select_the_same_arena_node_and_observation
    _ _ _ _ _ _ _ _ _ _ _ _ _ Harena Hchunk Hmain Hobservation) as [Hemitted Hconcrete].
  replace (length (Arena.chunk_nodes (firstn index chunks)) +
    (root - length (Arena.chunk_nodes (firstn index chunks)))) with root in Hemitted, Hconcrete by lia.
  destruct Hmaterial as [actual_declaration actual_projection mapped auxiliaries children blocks actual_tokens actual_segments actual_main actual_observation
    Hactual_row Hheader Hmapped Hfields Hactual_payload Hcompile Hactual_node Hsuffix Hblock Hroot_offset].
  destruct (Q.selected_rows_are_determined_by_their_context_and_index
    _ _ _ _ _ _ _ _ Hrow Hactual_row) as [Hdeclaration Hprojection].
  subst actual_declaration actual_projection.
  exists chunk, root, declaration, projection, tokens, segments, main, observation.
  split; [exact Hchunk|]. split; [exact Hroot|].
  split; [exact Hemitted|]. split; [exact Hconcrete|].
  split; [exact Hrow|]. split; [exact Hheader|]. split; [exact Hpayload|exact Hnode].
Qed.

Definition MembershipPreserved before after := forall output symbol children,
  Member.NodeMember before output symbol children -> Member.NodeMember after output symbol children.

Inductive Insertion (before : EG.EGraph) (physical_count limit : nat)
    (symbol : EG.Symbol) (children : list EG.ClassId)
    (memo : EG.Symbol -> list EG.ClassId -> option EG.ClassId) :
    EG.EGraph -> nat -> option EG.ClassId -> Prop :=
| insertion_reused : forall memo_class,
    memo symbol (Member.representatives before children) = Some memo_class ->
    Member.NodeMember before (EG.find (EG.uf before) memo_class) symbol children ->
    Insertion before physical_count limit symbol children memo before physical_count
      (Some (EG.find (EG.uf before) memo_class))
| insertion_fresh : forall after output,
    memo symbol (Member.representatives before children) = None ->
    physical_count < limit ->
    Member.NodeMember after output symbol children ->
    MembershipPreserved before after ->
    Insertion before physical_count limit symbol children memo after (S physical_count) (Some output)
| insertion_refused :
    memo symbol (Member.representatives before children) = None ->
    limit <= physical_count ->
    Insertion before physical_count limit symbol children memo before physical_count None.

Theorem successful_insertion_retains_the_actual_head_membership :
  forall before count limit symbol children memo after count_after output,
  Insertion before count limit symbol children memo after count_after (Some output) ->
  Member.NodeMember after output symbol children.
Proof. intros. inversion H; subst; assumption. Qed.

Theorem successful_insertion_preserves_every_prior_membership :
  forall before count limit symbol children memo after count_after output,
  Insertion before count limit symbol children memo after count_after (Some output) ->
  MembershipPreserved before after.
Proof. intros. inversion H; subst; [unfold MembershipPreserved; auto|assumption]. Qed.

Theorem successful_insertion_changes_physical_count_by_at_most_one :
  forall before count limit symbol children memo after count_after output,
  Insertion before count limit symbol children memo after count_after (Some output) ->
  count_after = count \/ count_after = S count.
Proof. intros. inversion H; subst; auto. Qed.

Theorem an_existing_node_succeeds_at_the_configured_capacity :
  forall graph count symbol children memo memo_class,
  memo symbol (Member.representatives graph children) = Some memo_class ->
  Member.NodeMember graph (EG.find (EG.uf graph) memo_class) symbol children ->
  Insertion graph count count symbol children memo graph count
    (Some (EG.find (EG.uf graph) memo_class)).
Proof. intros. apply insertion_reused; assumption. Qed.

Theorem a_fresh_node_is_refused_at_the_same_capacity :
  forall graph count symbol children memo,
  memo symbol (Member.representatives graph children) = None ->
  Insertion graph count count symbol children memo graph count None.
Proof. intros. apply insertion_refused; [assumption|lia]. Qed.

Theorem refused_insertion_has_no_returned_class_or_membership_mutation :
  forall before count limit symbol children memo after count_after,
  Insertion before count limit symbol children memo after count_after None ->
  after = before /\ count_after = count /\
  memo symbol (Member.representatives before children) = None /\ limit <= count.
Proof. intros. inversion H; subst. auto. Qed.

Inductive AllocationSite := InitialLabels | UniqueLabels | LabelBytes (index : nat)
  | NodeClasses | Children (position : nat) | KeyedChildren (position : nat)
  | OrderedChildren (position : nat) | PayloadSlots (position : nat)
  | PayloadBytes (position segment : nat) | FinalRoots.

Definition Allocator := AllocationSite -> nat -> option nat.
Definition AllocatorRefines (allocate : Allocator) :=
  (forall site, allocate site 0 <> None) /\
  (forall site requested capacity, allocate site requested = Some capacity -> requested <= capacity).
Definition Reserved (allocate : Allocator) site requested :=
  exists capacity, allocate site requested = Some capacity /\ requested <= capacity.
Definition Reservations (allocate : Allocator) := Forall (fun request => Reserved allocate (fst request) (snd request)).

Theorem zero_reservations_cannot_report_an_allocation_failure : forall allocate site,
  AllocatorRefines allocate -> Reserved allocate site 0.
Proof.
  intros allocate site [Hzero Hbound]. destruct (allocate site 0) as [capacity|] eqn:Hcall.
  - exists capacity. split; [exact Hcall|lia].
  - exfalso. apply (Hzero site). exact Hcall.
Qed.

Definition ordering_requests position (canonical : bool) (arity : nat) :=
  if canonical then [(KeyedChildren position, arity); (OrderedChildren position, arity)] else [].
Definition copying_requests position (segments : list B.Bytes) :=
  (PayloadSlots position, length segments) ::
    map (fun indexed => (PayloadBytes position (fst indexed), length (snd indexed)))
      (combine (seq 0 (length segments)) segments).

Definition NodeCounters limits position observation payload_before children_before payload_after children_after :=
  B.U32Fits position /\
  U.charge_segments true limits (fun _ _ => true) 0 payload_before (U.observation_segments observation) =
    U.PayloadCharged payload_after /\
  U.checked_add (U.word_ceiling limits) children_before (U.observation_child_count observation) = Some children_after /\
  children_after <= U.projected_child_limit limits.

Theorem successful_node_counters_retain_raw_source_totals :
  forall limits position observation payload_before children_before payload_after children_after,
  NodeCounters limits position observation payload_before children_before payload_after children_after ->
  payload_after = payload_before + U.observation_payload_bytes observation /\
  children_after = children_before + U.observation_child_count observation.
Proof.
  intros limits position observation payload_before children_before payload_after children_after
    [Hindex [Hpayload [Hchildren Hlimit]]].
  split.
  - apply U.successful_segment_charges_preserve_the_exact_raw_total in Hpayload. exact Hpayload.
  - apply U.a_successful_checked_sum_is_exact_and_representable in Hchildren. tauto.
Qed.

Inductive CounterStop limits position observation payload_before children_before :
    U.ProjectionFailure -> nat -> nat -> Prop :=
| stop_index_conversion :
    ~ B.U32Fits position ->
    CounterStop limits position observation payload_before children_before
      U.ProjectedIndexLimit payload_before children_before
| stop_payload_charge : forall error payload_after,
    B.U32Fits position ->
    U.charge_segments true limits (fun _ _ => true) 0 payload_before (U.observation_segments observation) =
      U.PayloadRefused error payload_after ->
    CounterStop limits position observation payload_before children_before error payload_after children_before
| stop_child_overflow : forall payload_after,
    B.U32Fits position ->
    U.charge_segments true limits (fun _ _ => true) 0 payload_before (U.observation_segments observation) =
      U.PayloadCharged payload_after ->
    U.checked_add (U.word_ceiling limits) children_before (U.observation_child_count observation) = None ->
    CounterStop limits position observation payload_before children_before U.WordOverflow payload_after children_before
| stop_child_limit : forall payload_after children_after,
    B.U32Fits position ->
    U.charge_segments true limits (fun _ _ => true) 0 payload_before (U.observation_segments observation) =
      U.PayloadCharged payload_after ->
    U.checked_add (U.word_ceiling limits) children_before (U.observation_child_count observation) = Some children_after ->
    U.projected_child_limit limits < children_after ->
    CounterStop limits position observation payload_before children_before U.ProjectedChildLimit payload_after children_after.

Theorem a_stopped_scalar_check_cannot_also_return_successful_counters :
  forall limits position observation payload children error reached_payload reached_children,
  CounterStop limits position observation payload children error reached_payload reached_children ->
  forall final_payload final_children,
  ~ NodeCounters limits position observation payload children final_payload final_children.
Proof.
  intros limits position observation payload children error reached_payload reached_children Hstop
    final_payload final_children [Hindex [Hpayload [Hchildren Hlimit]]].
  inversion Hstop; subst; try contradiction; try congruence.
  assert (final_children = reached_children) by congruence. lia.
Qed.

Definition FirstMissing (remap : nat -> option nat) requested resolved missing :=
  exists prefix later,
    requested = prefix ++ missing :: later /\
    K.ChildrenRemapped remap prefix resolved /\ remap missing = None.

Theorem a_first_missing_reference_excludes_a_complete_remap : forall remap requested resolved missing,
  FirstMissing remap requested resolved missing -> forall returned, ~ K.ChildrenRemapped remap requested returned.
Proof.
  intros remap requested resolved missing (prefix & later & Hrequested & Hprefix & Hmissing) returned Hcomplete.
  assert (Hlookup : nth_error requested (length prefix) = Some missing).
  { rewrite Hrequested, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  destruct (remapped_children_retain_each_source_occurrence _ _ _ Hcomplete _ _ Hlookup)
    as [value [_ Hvalue]]. congruence.
Qed.

Definition ReservationStop allocate requests attempted site amount :=
  exists prefix later,
    requests = prefix ++ (site, amount) :: later /\
    Reservations allocate prefix /\ allocate site amount = None /\
    attempted = prefix ++ [(site, amount)].

Theorem a_reservation_stop_excludes_success_of_the_complete_request_roster :
  forall allocate requests attempted site amount,
  ReservationStop allocate requests attempted site amount -> ~ Reservations allocate requests.
Proof.
  intros allocate requests attempted site amount (prefix & later & Hrequests & Hprior & Hfailure & Hattempted) Hall.
  unfold Reservations in Hall. apply Forall_forall with (x := (site, amount)) in Hall.
  - destruct Hall as [capacity [Hcall _]]. cbn in Hcall. congruence.
  - rewrite Hrequests. apply in_or_app. right. now left.
Qed.

Theorem an_allocation_stop_never_reports_a_failed_zero_request :
  forall allocate requests attempted site amount,
  AllocatorRefines allocate -> ReservationStop allocate requests attempted site amount -> 0 < amount.
Proof.
  intros allocate requests attempted site [|amount] [Hzero Hbound]
    (prefix & later & Hrequests & Hprior & Hfailure & Hattempted); [|lia].
  exfalso. exact (Hzero site Hfailure).
Qed.

Theorem an_exact_next_lookup_extends_the_same_roster_prefix :
  forall (X : Type) (values : list X) position value,
  nth_error values position = Some value ->
  firstn (S position) values = firstn position values ++ [value].
Proof.
  intros X values. induction values as [|head values IH]; intros [|position] value Hlookup;
    cbn in Hlookup; try discriminate.
  - injection Hlookup as <-. reflexivity.
  - change (head :: firstn (S position) values = head :: (firstn position values ++ [value])).
    f_equal. exact (IH position value Hlookup).
Qed.

Theorem exact_node_totals_preserve_arena_concatenation : forall before after,
  U.arena_payload_bytes (before ++ after) = U.arena_payload_bytes before + U.arena_payload_bytes after /\
  U.arena_child_count (before ++ after) = U.arena_child_count before + U.arena_child_count after.
Proof.
  induction before as [|node before IH]; intros after.
  - split; reflexivity.
  - destruct (IH after) as [Hpayload Hchildren].
    change (U.observation_payload_bytes node + U.arena_payload_bytes (before ++ after) =
      U.observation_payload_bytes node + U.arena_payload_bytes before + U.arena_payload_bytes after /\
      U.observation_child_count node + U.arena_child_count (before ++ after) =
      U.observation_child_count node + U.arena_child_count before + U.arena_child_count after).
    rewrite Hpayload, Hchildren. split; lia.
Qed.

Definition MachineLabel := (N * B.Bytes)%type.

Definition MachineLabelAt {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks position node observation label :=
  exists source_index source chunk offset root role input tokens,
    nth_error sources source_index = Some source /\
    nth_error chunks source_index = Some chunk /\ nth_error roots source_index = Some root /\
    position = length (Arena.chunk_nodes (firstn source_index chunks)) + offset /\
    nth_error (fst chunk) offset = Some node /\ nth_error (snd chunk) offset = Some observation /\
    Arena.SelectedOutputOrigin context source (firstn source_index roots)
      (length (Arena.chunk_nodes (firstn source_index chunks))) offset role node observation /\
    V.SelectedPayloadChoice context source role (V.push_template input) tokens (V.push_segments input) /\
    V.LabelledPayloadChoice context labels source role (V.push_template input) tokens (V.push_segments input) label /\
    E.NodeMaterializes (V.push_template input) tokens (V.push_segments input) node observation /\
    V.push_label_length input = length label /\ V.LabelFits label /\
    (role = None <-> position = root).

Theorem the_existing_annotation_supplies_the_same_actual_machine_label :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks position node observation input,
  V.AnnotationAt context labels sources roots chunks position node observation input ->
  exists label, MachineLabelAt context labels sources roots chunks position node observation label /\
    V.push_label_length input = length label.
Proof.
  intros Grammar Bindings context labels sources roots chunks position node observation input
    (source_index & source & chunk & offset & root & role & tokens & label &
      Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Horigin & Hchoice & Hlabel & Hmaterial & Hlength & Hfits & Hmain).
  exists label. split; [|exact Hlength].
  exists source_index, source, chunk, offset, root, role, input, tokens.
  split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|].
  split; [exact Hposition|]. split; [exact Hnode|]. split; [exact Hobservation|].
  split; [exact Horigin|]. split; [exact Hchoice|]. split; [exact Hlabel|].
  split; [exact Hmaterial|]. split; [exact Hlength|]. split; assumption.
Qed.

Definition MachineLabelsFromSource {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks emitted concrete (machine_labels : list MachineLabel) :=
  length machine_labels = length concrete /\
  forall position observation,
    nth_error concrete position = Some observation ->
    exists node label,
      nth_error emitted position = Some node /\
      nth_error machine_labels position = Some (fst (fst (fst observation)), label) /\
      MachineLabelAt context labels sources roots chunks position node observation label.

Definition LabelTable (raw table : list MachineLabel) :=
  (forall discriminant left right,
    In (discriminant, left) raw -> In (discriminant, right) raw -> left = right) /\
  StronglySorted (fun left right => (fst left < fst right)%N) table /\
  NoDup (map fst table) /\ (forall pair, In pair table <-> In pair raw).

Definition label_copy_requests (table : list MachineLabel) :=
  map (fun indexed => (LabelBytes (fst indexed), length (snd (snd indexed))))
    (combine (seq 0 (length table)) table).

Definition ValidatedLabels allocate raw table :=
  Reserved allocate InitialLabels (length raw) /\ LabelTable raw table /\
  Reserved allocate UniqueLabels (length raw) /\ Reservations allocate (label_copy_requests table).

Definition FreshGraph (graph : EG.EGraph) :=
  (forall class, EG.find (EG.uf graph) class = class) /\
  (forall class, EG.nodes graph class = []).

Definition InitializationObserved limits allocate (concrete : list E.NodeObservation) raw table graph :=
  length concrete <= U.projected_node_limit limits /\
  Forall2 (fun observation labelled => fst (fst (fst observation)) = fst labelled) concrete raw /\
  ValidatedLabels allocate raw table /\ FreshGraph graph /\
  Reserved allocate NodeClasses (length concrete).

Theorem initialization_retains_the_complete_label_roster_and_class_reservation :
  forall limits allocate concrete raw table graph,
  InitializationObserved limits allocate concrete raw table graph ->
  length raw = length concrete /\ LabelTable raw table /\
  Reserved allocate NodeClasses (length concrete) /\ FreshGraph graph.
Proof.
  intros limits allocate concrete raw table graph [Hlimit [Hroster [[Hinitial [Htable Hlater]] [Hfresh Hclasses]]]].
  apply Forall2_length in Hroster. split; [symmetry; exact Hroster|].
  split; [exact Htable|]. split; assumption.
Qed.

Theorem validated_labels_cannot_change_or_omit_a_source_label :
  forall allocate raw table pair,
  ValidatedLabels allocate raw table -> In pair raw -> In pair table.
Proof. intros allocate raw table pair [_ [[_ [_ [_ Htable]]] _]] Hpair. now apply Htable. Qed.

Theorem conflicting_labels_preclude_a_successful_label_table :
  forall raw table discriminant left right,
  In (discriminant, left) raw -> In (discriminant, right) raw -> left <> right -> ~ LabelTable raw table.
Proof. intros raw table discriminant left right Hleft Hright Hneq [Hunique _]. apply Hneq. eapply Hunique; eauto. Qed.

Definition LabelConflict (left right : MachineLabel) :=
  fst left = fst right /\ snd left <> snd right.

Definition SortedLabelObservation raw sorted :=
  Permutation raw sorted /\
  StronglySorted (fun left right : MachineLabel => (fst left <= fst right)%N) sorted.

Definition FirstLabelConflict sorted left right := exists prefix later,
  combine sorted (tl sorted) = prefix ++ (left, right) :: later /\
  Forall (fun pair => ~ LabelConflict (fst pair) (snd pair)) prefix /\
  LabelConflict left right.

Theorem a_first_conflicting_pair_retains_both_original_labels : forall raw sorted left right,
  SortedLabelObservation raw sorted -> FirstLabelConflict sorted left right ->
  In left raw /\ In right raw /\ LabelConflict left right.
Proof.
  intros raw sorted left right [Hpermutation Hsorted] (prefix & later & Hpairs & Hprior & Hconflict).
  assert (Hin : In (left, right) (combine sorted (tl sorted))).
  { rewrite Hpairs. apply in_or_app. right. now left. }
  split.
  - eapply Permutation_in; [apply Permutation_sym; exact Hpermutation|].
    eapply in_combine_l; exact Hin.
  - split; [|exact Hconflict].
    eapply Permutation_in; [apply Permutation_sym; exact Hpermutation|].
    apply in_combine_r in Hin. destruct sorted; [contradiction|]. right. exact Hin.
Qed.

Inductive InitialFailure := InitialNodeLimit | InitialLabelConflict (discriminant : N)
  | InitialAllocation (site : AllocationSite).

Inductive InitialStopped limits allocate (concrete : list E.NodeObservation)
    (raw table : list MachineLabel) : InitialFailure -> list (AllocationSite * nat) -> Prop :=
| initial_stopped_node_limit :
    U.projected_node_limit limits < length concrete ->
    InitialStopped limits allocate concrete raw table InitialNodeLimit []
| initial_stopped_label_reservation :
    length concrete <= U.projected_node_limit limits ->
    allocate InitialLabels (length concrete) = None ->
    InitialStopped limits allocate concrete raw table (InitialAllocation InitialLabels)
      [(InitialLabels, length concrete)]
| initial_stopped_label_conflict : forall sorted left right,
    length concrete <= U.projected_node_limit limits ->
    Forall2 (fun observation labelled => fst (fst (fst observation)) = fst labelled) concrete raw ->
    Reserved allocate InitialLabels (length concrete) ->
    SortedLabelObservation raw sorted -> FirstLabelConflict sorted left right ->
    InitialStopped limits allocate concrete raw table (InitialLabelConflict (fst left))
      [(InitialLabels, length concrete)]
| initial_stopped_unique_reservation :
    length concrete <= U.projected_node_limit limits ->
    Forall2 (fun observation labelled => fst (fst (fst observation)) = fst labelled) concrete raw ->
    Reserved allocate InitialLabels (length concrete) -> LabelTable raw table ->
    allocate UniqueLabels (length raw) = None ->
    InitialStopped limits allocate concrete raw table (InitialAllocation UniqueLabels)
      [(InitialLabels, length concrete); (UniqueLabels, length raw)]
| initial_stopped_label_copy : forall attempted site amount,
    length concrete <= U.projected_node_limit limits ->
    Forall2 (fun observation labelled => fst (fst (fst observation)) = fst labelled) concrete raw ->
    Reserved allocate InitialLabels (length concrete) -> LabelTable raw table ->
    Reserved allocate UniqueLabels (length raw) ->
    ReservationStop allocate (label_copy_requests table) attempted site amount ->
    InitialStopped limits allocate concrete raw table (InitialAllocation site)
      ([(InitialLabels, length concrete); (UniqueLabels, length raw)] ++ attempted)
| initial_stopped_class_reservation : forall graph,
    length concrete <= U.projected_node_limit limits ->
    Forall2 (fun observation labelled => fst (fst (fst observation)) = fst labelled) concrete raw ->
    ValidatedLabels allocate raw table -> FreshGraph graph ->
    allocate NodeClasses (length concrete) = None ->
    InitialStopped limits allocate concrete raw table (InitialAllocation NodeClasses)
      ([(InitialLabels, length concrete); (UniqueLabels, length raw)] ++
        label_copy_requests table ++ [(NodeClasses, length concrete)]).

Theorem initialization_refusal_excludes_success_of_the_same_source_call :
  forall limits allocate concrete raw table failure attempted,
  InitialStopped limits allocate concrete raw table failure attempted ->
  forall graph, ~ InitializationObserved limits allocate concrete raw table graph.
Proof.
  intros limits allocate concrete raw table failure attempted Hstop graph
    [Hlimit [Hroster [[Hinitial [Htable [Hunique Hcopies]]] [Hfresh Hclasses]]]].
  pose proof (Forall2_length Hroster) as Hlength.
  inversion Hstop; subst.
  - lia.
  - destruct Hinitial as [capacity [Hcall _]].
    pose proof (f_equal (allocate InitialLabels) Hlength) as Hsizes.
    change (allocate InitialLabels (length concrete) = allocate InitialLabels (length raw)) in Hsizes.
    rewrite H0, Hcall in Hsizes. discriminate.
  - match goal with
    Hsort : SortedLabelObservation _ _, Hconflict : FirstLabelConflict _ _ _ |- _ =>
      destruct (a_first_conflicting_pair_retains_both_original_labels _ _ _ _ Hsort Hconflict)
        as [Hleft [Hright [Hdisc Hdifferent]]]
    end.
    destruct left as [ld ll], right as [rd rl]. cbn in Hdisc, Hdifferent. subst rd.
    exact (conflicting_labels_preclude_a_successful_label_table raw table ld ll rl Hleft Hright Hdifferent Htable).
  - destruct Hunique as [capacity [Hcall _]]. congruence.
  - eapply a_reservation_stop_excludes_success_of_the_complete_request_roster; eauto.
  - destruct Hclasses as [capacity [Hcall _]]. congruence.
Qed.

Theorem an_initial_node_limit_reaches_no_reservation : forall limits allocate concrete raw table attempted,
  InitialStopped limits allocate concrete raw table InitialNodeLimit attempted -> attempted = [].
Proof. intros. inversion H; reflexivity. Qed.

Theorem a_label_conflict_reaches_only_the_initial_roster_reservation :
  forall limits allocate concrete raw table discriminant attempted,
  InitialStopped limits allocate concrete raw table (InitialLabelConflict discriminant) attempted ->
  attempted = [(InitialLabels, length concrete)].
Proof. intros. inversion H; reflexivity. Qed.

Definition successful_allocator : Allocator := fun _ requested => Some requested.

Theorem successful_allocator_refines_the_existing_reservation_interface : AllocatorRefines successful_allocator.
Proof. split; [intros; discriminate|]. intros site requested capacity Hcall. injection Hcall as <-. lia. Qed.

Theorem every_exact_request_succeeds_with_the_successful_allocator : forall site amount,
  Reserved successful_allocator site amount.
Proof. intros. exists amount. split; [reflexivity|lia]. Qed.

Theorem every_request_roster_succeeds_with_the_successful_allocator : forall requests,
  Reservations successful_allocator requests.
Proof. intros. apply Forall_forall. intros. apply every_exact_request_succeeds_with_the_successful_allocator. Qed.

Definition empty_graph := EG.mkEGraph Member.identity_union_find (fun _ => []).

Theorem the_empty_graph_is_fresh : FreshGraph empty_graph.
Proof. split; reflexivity. Qed.

Example empty_initialization_preserves_all_three_zero_reservations : forall limits,
  InitializationObserved limits successful_allocator [] [] [] empty_graph.
Proof.
  intros. split; [cbn; lia|]. split; [constructor|]. split.
  - split; [apply every_exact_request_succeeds_with_the_successful_allocator|]. split.
    + repeat split; try constructor; intros; contradiction.
    + split; [apply every_exact_request_succeeds_with_the_successful_allocator|
        apply every_request_roster_succeeds_with_the_successful_allocator].
  - split; [exact the_empty_graph_is_fresh|apply every_exact_request_succeeds_with_the_successful_allocator].
Qed.

Definition RetainedInvocation {Owner Grammar Bindings}
    (source_owner retained_owner : Owner)
    (source_context retained_context : Q.ProjectionContext Grammar Bindings) :=
  source_owner = retained_owner /\ source_context = retained_context.

Section Loader.
Context {Key : Type}.
Variable compare_key : Key -> Key -> comparison.
Variable canonical_class_key : EG.EGraph -> EG.ClassId -> Key.
Variable graph_head : EG.Symbol -> option B.OperatorObservation.
Variable memo_lookup : EG.EGraph -> EG.Symbol -> list EG.ClassId -> option EG.ClassId.
Variable limits : U.ProjectionLimits.
Variable max_nodes : nat.
Variable allocate : Allocator.
Variable concrete : list E.NodeObservation.
Variable machine_labels operator_labels : list MachineLabel.

Inductive NodeLoaded position before classes payload_before children_before count
    after payload_after children_after count_after output : Prop :=
| node_loaded : forall observation,
    nth_error concrete position = Some observation ->
    position = length classes ->
    NodeCounters limits position observation payload_before children_before payload_after children_after ->
    Reserved allocate (Children position) (U.observation_child_count observation) ->
    forall mapped, K.ChildrenRemapped (nth_error classes) (U.observation_children observation) mapped ->
    forall prepared,
    Reservations allocate (ordering_requests position (snd observation) (length mapped)) ->
    ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped prepared ->
    Reservations allocate (copying_requests position (U.observation_segments observation)) ->
    forall symbol, graph_head symbol = Some (fst (fst observation)) ->
    Insertion before count max_nodes symbol prepared (memo_lookup before) after count_after (Some output) ->
    NodeLoaded position before classes payload_before children_before count
      after payload_after children_after count_after output.

Inductive NodeFailure := CounterFailure (error : U.ProjectionFailure)
  | AllocationFailure (site : AllocationSite) | MissingChild (target : nat) | FreshNodeBudget.

Inductive NodeStopped position before classes payload_before children_before count observation :
    NodeFailure -> nat -> nat -> list (AllocationSite * nat) -> Prop :=
| node_stopped_counters : forall error payload_after children_after,
    CounterStop limits position observation payload_before children_before error payload_after children_after ->
    NodeStopped position before classes payload_before children_before count observation
      (CounterFailure error) payload_after children_after []
| node_stopped_child_reservation : forall payload_after children_after,
    NodeCounters limits position observation payload_before children_before payload_after children_after ->
    allocate (Children position) (U.observation_child_count observation) = None ->
    NodeStopped position before classes payload_before children_before count observation
      (AllocationFailure (Children position)) payload_after children_after
      [(Children position, U.observation_child_count observation)]
| node_stopped_child_lookup : forall payload_after children_after mapped missing,
    NodeCounters limits position observation payload_before children_before payload_after children_after ->
    Reserved allocate (Children position) (U.observation_child_count observation) ->
    FirstMissing (nth_error classes) (U.observation_children observation) mapped missing ->
    NodeStopped position before classes payload_before children_before count observation
      (MissingChild missing) payload_after children_after
      [(Children position, U.observation_child_count observation)]
| node_stopped_ordering : forall payload_after children_after mapped attempted site amount,
    NodeCounters limits position observation payload_before children_before payload_after children_after ->
    Reserved allocate (Children position) (U.observation_child_count observation) ->
    K.ChildrenRemapped (nth_error classes) (U.observation_children observation) mapped ->
    ReservationStop allocate (ordering_requests position (snd observation) (length mapped)) attempted site amount ->
    NodeStopped position before classes payload_before children_before count observation
      (AllocationFailure site) payload_after children_after
      ((Children position, U.observation_child_count observation) :: attempted)
| node_stopped_copying : forall payload_after children_after mapped prepared attempted site amount,
    NodeCounters limits position observation payload_before children_before payload_after children_after ->
    Reserved allocate (Children position) (U.observation_child_count observation) ->
    K.ChildrenRemapped (nth_error classes) (U.observation_children observation) mapped ->
    Reservations allocate (ordering_requests position (snd observation) (length mapped)) ->
    ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped prepared ->
    ReservationStop allocate (copying_requests position (U.observation_segments observation)) attempted site amount ->
    NodeStopped position before classes payload_before children_before count observation
      (AllocationFailure site) payload_after children_after
      ((Children position, U.observation_child_count observation) ::
        ordering_requests position (snd observation) (length mapped) ++ attempted)
| node_stopped_insertion : forall payload_after children_after mapped prepared symbol,
    NodeCounters limits position observation payload_before children_before payload_after children_after ->
    Reserved allocate (Children position) (U.observation_child_count observation) ->
    K.ChildrenRemapped (nth_error classes) (U.observation_children observation) mapped ->
    Reservations allocate (ordering_requests position (snd observation) (length mapped)) ->
    ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped prepared ->
    Reservations allocate (copying_requests position (U.observation_segments observation)) ->
    graph_head symbol = Some (fst (fst observation)) ->
    Insertion before count max_nodes symbol prepared (memo_lookup before) before count None ->
    NodeStopped position before classes payload_before children_before count observation
      FreshNodeBudget payload_after children_after
      ((Children position, U.observation_child_count observation) ::
        ordering_requests position (snd observation) (length mapped) ++
        copying_requests position (U.observation_segments observation)).

Theorem missing_child_refusal_follows_its_reservation_and_reaches_no_copy_calls :
  forall position before classes payload children count observation missing reached_payload reached_children attempted,
  NodeStopped position before classes payload children count observation
    (MissingChild missing) reached_payload reached_children attempted ->
  Reserved allocate (Children position) (U.observation_child_count observation) /\
  attempted = [(Children position, U.observation_child_count observation)] /\
  exists mapped, FirstMissing (nth_error classes) (U.observation_children observation) mapped missing.
Proof. intros. inversion H; subst. split; [assumption|]. split; [reflexivity|]. eauto. Qed.

Theorem scalar_refusal_reaches_no_loader_reservations :
  forall position before classes payload children count observation error reached_payload reached_children attempted,
  NodeStopped position before classes payload children count observation
    (CounterFailure error) reached_payload reached_children attempted -> attempted = [].
Proof. intros. inversion H; reflexivity. Qed.

Definition LoadedAt (graph : EG.EGraph) all_classes position output :=
  exists observation before prior_classes suffix mapped prepared symbol,
    nth_error concrete position = Some observation /\ length prior_classes = position /\
    all_classes = prior_classes ++ suffix /\
    K.ChildrenRemapped (nth_error prior_classes) (U.observation_children observation) mapped /\
    ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped prepared /\
    graph_head symbol = Some (fst (fst observation)) /\ Member.NodeMember graph output symbol prepared.

Theorem a_loaded_node_supplies_exact_membership_and_lookup_origin :
  forall position before classes payload_before children_before count after payload_after children_after count_after output,
  NodeLoaded position before classes payload_before children_before count
    after payload_after children_after count_after output ->
  LoadedAt after (classes ++ [output]) position output.
Proof.
  intros position before classes payload_before children_before count after payload_after children_after count_after output Hload.
  destruct Hload as [observation Hlookup Hlength Hcounters Hreserve mapped Hmapped prepared Horder_alloc Horder Hcopy symbol Hhead Hinsert].
  exists observation, before, classes, [output], mapped, prepared, symbol.
  split; [exact Hlookup|]. split; [symmetry; exact Hlength|]. split; [reflexivity|]. split; [exact Hmapped|].
  split; [exact Horder|]. split; [exact Hhead|].
  eapply successful_insertion_retains_the_actual_head_membership; exact Hinsert.
Qed.

Theorem a_loaded_node_preserves_all_earlier_source_memberships :
  forall position before classes payload_before children_before count after payload_after children_after count_after output,
  NodeLoaded position before classes payload_before children_before count
    after payload_after children_after count_after output ->
  forall earlier earlier_class, LoadedAt before classes earlier earlier_class ->
  LoadedAt after (classes ++ [output]) earlier earlier_class.
Proof.
  intros position before classes payload_before children_before count after payload_after children_after count_after output Hload
    earlier earlier_class (observation & prior & prior_classes & suffix & mapped & prepared & symbol & Hlookup & Hlength & Hprefix & Hmapped & Horder & Hhead & Hmember).
  destruct Hload as [obs Hl Hlen Hcounter Hres mp Hmp pr Ho Ho' Hcopy sy Hsy Hinsert].
  exists observation, prior, prior_classes, (suffix ++ [output]), mapped, prepared, symbol.
  split; [exact Hlookup|]. split; [exact Hlength|].
  split; [rewrite Hprefix; symmetry; apply app_assoc|]. split; [exact Hmapped|].
  split; [exact Horder|]. split; [exact Hhead|].
  eapply successful_insertion_preserves_every_prior_membership; [exact Hinsert|exact Hmember].
Qed.

Inductive LoadedPrefix : nat -> EG.EGraph -> list EG.ClassId -> nat -> nat -> nat -> Prop :=
| loaded_prefix_initial : forall graph,
    InitializationObserved limits allocate concrete machine_labels operator_labels graph ->
    LoadedPrefix 0 graph [] 0 0 0
| loaded_prefix_step : forall position before classes payload children count after payload_after children_after count_after output,
    LoadedPrefix position before classes payload children count ->
    NodeLoaded position before classes payload children count after payload_after children_after count_after output ->
    LoadedPrefix (S position) after (classes ++ [output]) payload_after children_after count_after.

Theorem loaded_prefix_has_one_returned_class_per_completed_position :
  forall position graph classes payload children count,
  LoadedPrefix position graph classes payload children count -> length classes = position.
Proof.
  intros position graph classes payload children count Hprefix. induction Hprefix.
  - reflexivity.
  - rewrite length_app. cbn. lia.
Qed.

Theorem loaded_prefix_retains_every_completed_source_membership :
  forall position graph classes payload children count,
  LoadedPrefix position graph classes payload children count ->
  forall index output, nth_error classes index = Some output -> LoadedAt graph classes index output.
Proof.
  intros position graph classes payload children count Hprefix. induction Hprefix;
    intros index selected Hselected.
  - destruct index; discriminate.
  - destruct (lt_dec index (length classes)) as [Hprior|Hlast].
    + rewrite nth_error_app1 in Hselected by exact Hprior.
      eapply a_loaded_node_preserves_all_earlier_source_memberships; [exact H|].
      apply IHHprefix. exact Hselected.
    + rewrite nth_error_app2 in Hselected by lia.
      destruct (index - length classes) as [|later] eqn:Hoffset;
        [|destruct later; discriminate].
      cbn in Hselected. injection Hselected as <-.
      pose proof (loaded_prefix_has_one_returned_class_per_completed_position _ _ _ _ _ _ Hprefix) as Hlength.
      replace index with position by lia.
      eapply a_loaded_node_supplies_exact_membership_and_lookup_origin. exact H.
Qed.

Theorem loaded_prefix_does_not_exceed_the_machine_roster :
  forall position graph classes payload children count,
  LoadedPrefix position graph classes payload children count -> position <= length concrete.
Proof.
  intros position graph classes payload children count Hprefix. induction Hprefix; [lia|].
  destruct H as [observation Hlookup].
  assert (position < length concrete) by (apply nth_error_Some; rewrite Hlookup; discriminate). lia.
Qed.

Theorem every_successful_class_append_fits_the_initial_reservation :
  forall position before classes payload children count after payload_after children_after count_after output,
  LoadedPrefix position before classes payload children count ->
  NodeLoaded position before classes payload children count after payload_after children_after count_after output ->
  length (classes ++ [output]) <= length concrete.
Proof.
  intros. pose proof (loaded_prefix_has_one_returned_class_per_completed_position _ _ _ _ _ _ H) as Hlength.
  destruct H0 as [observation Hlookup].
  assert (position < length concrete) by (apply nth_error_Some; rewrite Hlookup; discriminate).
  rewrite length_app. cbn. lia.
Qed.

Theorem physical_node_count_can_never_exceed_processed_machine_count :
  forall position graph classes payload children count,
  LoadedPrefix position graph classes payload children count -> count <= position.
Proof.
  intros position graph classes payload children count Hprefix. induction Hprefix; [lia|].
  destruct H as [obs Hl Hlen Hcounter Hres mp Hmp pr Ho Ho' Hcopy sy Hsy Hinsert].
  apply successful_insertion_changes_physical_count_by_at_most_one in Hinsert. lia.
Qed.

Theorem loader_counters_equal_the_exact_processed_source_prefix :
  forall position graph classes payload children count,
  LoadedPrefix position graph classes payload children count ->
  payload = U.arena_payload_bytes (firstn position concrete) /\
  children = U.arena_child_count (firstn position concrete).
Proof.
  intros position graph classes payload children count Hprefix. induction Hprefix.
  - split; reflexivity.
  - destruct H as [observation Hlookup Hlength Hcounter Hreserve mapped Hmapped prepared Horder_alloc Horder Hcopy symbol Hhead Hinsert].
    destruct (successful_node_counters_retain_raw_source_totals _ _ _ _ _ _ _ Hcounter) as [Hpayload Hchildren].
    rewrite (an_exact_next_lookup_extends_the_same_roster_prefix _ _ _ _ Hlookup).
    destruct (exact_node_totals_preserve_arena_concatenation (firstn position concrete) [observation]) as [Hsum_payload Hsum_children].
    rewrite Hsum_payload, Hsum_children.
    cbn [U.arena_payload_bytes U.arena_child_count fold_right].
    destruct IHHprefix. split; lia.
Qed.

Definition RootsReturned classes requested returned :=
  Reserved allocate FinalRoots (length requested) /\
  K.ChildrenRemapped (nth_error classes) requested returned.

Inductive RootFailure := RootAllocation | MissingRoot (machine : nat).
Inductive RootsStopped classes requested : RootFailure -> list (AllocationSite * nat) -> Prop :=
| roots_stopped_reservation :
    allocate FinalRoots (length requested) = None ->
    RootsStopped classes requested RootAllocation [(FinalRoots, length requested)]
| roots_stopped_lookup : forall mapped missing,
    Reserved allocate FinalRoots (length requested) ->
    FirstMissing (nth_error classes) requested mapped missing ->
    RootsStopped classes requested (MissingRoot missing) [(FinalRoots, length requested)].

Theorem a_final_root_stop_cannot_also_return_a_completed_root_roster :
  forall classes requested error attempted,
  RootsStopped classes requested error attempted -> forall returned, ~ RootsReturned classes requested returned.
Proof.
  intros classes requested error attempted Hstop returned [Hreserved Hmapped].
  inversion Hstop; subst.
  - destruct Hreserved as [capacity [Hcall _]]. congruence.
  - eapply a_first_missing_reference_excludes_a_complete_remap; eauto.
Qed.

Theorem final_root_lookup_refusal_follows_the_complete_root_reservation :
  forall classes requested missing attempted,
  RootsStopped classes requested (MissingRoot missing) attempted ->
  Reserved allocate FinalRoots (length requested) /\ attempted = [(FinalRoots, length requested)].
Proof. intros. inversion H; subst. auto. Qed.

Definition StoppedAfterPrefix position graph classes payload children count observation error reached_payload reached_children attempted :=
  LoadedPrefix position graph classes payload children count /\
  nth_error concrete position = Some observation /\
  NodeStopped position graph classes payload children count observation error reached_payload reached_children attempted.

Theorem a_first_node_stop_retains_all_completed_memberships :
  forall position graph classes payload children count observation error reached_payload reached_children attempted,
  StoppedAfterPrefix position graph classes payload children count observation error reached_payload reached_children attempted ->
  length classes = position /\
  forall index output, nth_error classes index = Some output -> LoadedAt graph classes index output.
Proof.
  intros position graph classes payload children count observation error reached_payload reached_children attempted [Hprefix Hstop].
  split.
  - eapply loaded_prefix_has_one_returned_class_per_completed_position; exact Hprefix.
  - eapply loaded_prefix_retains_every_completed_source_membership; exact Hprefix.
Qed.

Theorem completed_root_lookup_preserves_every_requested_occurrence :
  forall classes requested returned,
  RootsReturned classes requested returned -> forall index machine,
  nth_error requested index = Some machine ->
  exists output, nth_error returned index = Some output /\ nth_error classes machine = Some output.
Proof.
  intros classes requested returned [_ Hmapped] index machine Hmachine.
  eapply remapped_children_retain_each_source_occurrence; eauto.
Qed.

Theorem completed_loading_supplies_each_machine_nodes_exact_head :
  forall graph classes payload children count position observation,
  LoadedPrefix (length concrete) graph classes payload children count ->
  nth_error concrete position = Some observation ->
  exists output before mapped prepared symbol,
    nth_error classes position = Some output /\
    K.ChildrenRemapped (nth_error (firstn position classes)) (U.observation_children observation) mapped /\
    ChildrenPrepared compare_key (canonical_class_key before) (snd observation) mapped prepared /\
    graph_head symbol = Some (fst (fst observation)) /\ Member.NodeMember graph output symbol prepared.
Proof.
  intros graph classes payload children count position observation Hprefix Hobservation.
  pose proof (loaded_prefix_has_one_returned_class_per_completed_position _ _ _ _ _ _ Hprefix) as Hlength.
  assert (Hbound : position < length classes).
  { rewrite Hlength. apply nth_error_Some. rewrite Hobservation. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hbound) as [output Houtput].
  destruct (loaded_prefix_retains_every_completed_source_membership _ _ _ _ _ _ Hprefix _ _ Houtput)
    as (actual & before & prior_classes & suffix & mapped & prepared & symbol & Hactual & Hprior & Hclasses & Hmapped & Horder & Hhead & Hmember).
  assert (actual = observation) by congruence. subst actual.
  exists output, before, mapped, prepared, symbol.
  split; [exact Houtput|]. split.
  - rewrite Hclasses, firstn_app, <- Hprior, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. exact Hmapped.
  -
  split; [exact Horder|]. split; assumption.
Qed.

Definition SourceHeadAt {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    sources roots chunks emitted graph classes index source output :=
  exists root main observation,
    nth_error sources index = Some source /\
    nth_error roots index = Some root /\ source_class roots classes index = Some output /\
    nth_error emitted root = Some main /\ nth_error concrete root = Some observation /\
    Arena.SelectedOutputOrigin context source (firstn index roots)
      (length (Arena.chunk_nodes (firstn index chunks)))
      (root - length (Arena.chunk_nodes (firstn index chunks))) None main observation /\
    LoadedAt graph classes root output.

Theorem a_complete_loader_links_each_canonical_source_to_its_exact_main_head :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    sources roots chunks emitted graph classes payload children count index source,
  Arena.ArenaMaterialization context sources emitted roots chunks concrete ->
  LoadedPrefix (length concrete) graph classes payload children count ->
  nth_error sources index = Some source ->
  exists output, SourceHeadAt context sources roots chunks emitted graph classes index source output.
Proof.
  intros Grammar Bindings context sources roots chunks emitted graph classes payload children count index source Harena Hprefix Hsource.
  destruct (each_canonical_source_selects_its_materialized_main_node
    _ _ _ _ _ _ _ _ _ _ Harena Hsource)
    as (chunk & root & declaration & projection & tokens & segments & main & observation &
      Hchunk & Hroot & Hemitted & Hconcrete & Hrow & Hheader & Hpayload & Hnode).
  destruct (completed_loading_supplies_each_machine_nodes_exact_head
    _ _ _ _ _ _ _ Hprefix Hconcrete)
    as (output & before & mapped & prepared & symbol & Houtput & Hmapped & Horder & Hhead & Hmember).
  exists output, root, main, observation.
  split; [exact Hsource|].
  split; [exact Hroot|]. split; [unfold source_class; now rewrite Hroot|].
  split; [exact Hemitted|]. split; [exact Hconcrete|]. split.
  - exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
    exists tokens, segments. split; assumption.
  - eapply loaded_prefix_retains_every_completed_source_membership; eauto.
Qed.

Definition SourceLoadObserved {Owner Grammar Bindings} (source_owner retained_owner : Owner)
    (source_context retained_context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks emitted requested machine_requested returned
    graph classes payload children count :=
  RetainedInvocation source_owner retained_owner source_context retained_context /\
  Arena.ArenaMaterialization source_context sources emitted roots chunks concrete /\
  MachineLabelsFromSource source_context labels sources roots chunks emitted concrete machine_labels /\
  LoadedPrefix (length concrete) graph classes payload children count /\
  K.ChildrenRemapped (nth_error roots) requested machine_requested /\
  RootsReturned classes machine_requested returned.

Theorem a_complete_source_call_retains_owner_context_labels_and_ordered_roots :
  forall Owner Grammar Bindings (source_owner retained_owner : Owner)
    (source_context retained_context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks emitted requested machine_requested returned graph classes payload children count,
  SourceLoadObserved source_owner retained_owner source_context retained_context
    labels sources roots chunks emitted requested machine_requested returned graph classes payload children count ->
  source_owner = retained_owner /\ source_context = retained_context /\
  MachineLabelsFromSource source_context labels sources roots chunks emitted concrete machine_labels /\
  K.ChildrenRemapped (source_class roots classes) requested returned.
Proof.
  intros Owner Grammar Bindings source_owner retained_owner source_context retained_context labels sources roots chunks emitted
    requested machine_requested returned graph classes payload children count
    [[Howner Hcontext] [Harena [Hlabels [Hprefix [Hrequested [Hreserve Hreturned]]]]]].
  split; [exact Howner|]. split; [exact Hcontext|]. split; [exact Hlabels|].
  eapply source_roots_and_class_lookups_compose_without_losing_occurrences; eauto.
Qed.

Theorem a_complete_source_call_derives_every_selected_main_head :
  forall Owner Grammar Bindings (source_owner retained_owner : Owner)
    (source_context retained_context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks emitted requested machine_requested returned graph classes payload children count index source,
  SourceLoadObserved source_owner retained_owner source_context retained_context
    labels sources roots chunks emitted requested machine_requested returned graph classes payload children count ->
  nth_error sources index = Some source ->
  exists output, SourceHeadAt source_context sources roots chunks emitted graph classes index source output.
Proof.
  intros Owner Grammar Bindings source_owner retained_owner source_context retained_context labels sources roots chunks emitted
    requested machine_requested returned graph classes payload children count index source
    [Hinvocation [Harena [Hlabels [Hprefix Hroots]]]] Hsource.
  eapply a_complete_loader_links_each_canonical_source_to_its_exact_main_head; eauto.
Qed.

End Loader.

Theorem retained_invocations_do_not_infer_owner_identity_from_equal_head_bytes :
  forall Owner Grammar Bindings (source_owner retained_owner : Owner)
    (source_context retained_context : Q.ProjectionContext Grammar Bindings),
  source_owner <> retained_owner -> ~ RetainedInvocation source_owner retained_owner source_context retained_context.
Proof. intros Owner Grammar Bindings source_owner retained_owner source_context retained_context Hneq [Hequal _]. contradiction. Qed.

Theorem retained_invocations_do_not_exchange_projection_contexts :
  forall Owner Grammar Bindings (source_owner retained_owner : Owner)
    (source_context retained_context : Q.ProjectionContext Grammar Bindings),
  source_context <> retained_context -> ~ RetainedInvocation source_owner retained_owner source_context retained_context.
Proof. intros Owner Grammar Bindings source_owner retained_owner source_context retained_context Hneq [_ Hequal]. contradiction. Qed.

Theorem a_changed_full_head_cannot_describe_the_selected_physical_symbol :
  forall (graph_head : EG.Symbol -> option B.OperatorObservation) symbol emitted other,
  graph_head symbol = Some emitted -> emitted <> other -> graph_head symbol <> Some other.
Proof. intros. congruence. Qed.

Example repeated_source_roots_preserve_all_three_requested_occurrences :
  K.ChildrenRemapped (source_class [1;3] [0;1;2;3]) [1;0;1] [3;1;3].
Proof. repeat constructor. Qed.

Example shared_machine_classes_preserve_distinct_source_root_positions :
  source_class [1;3] [0;1;0;1] 0 = Some 1 /\
  source_class [1;3] [0;1;0;1] 1 = Some 1 /\
  K.ChildrenRemapped (source_class [1;3] [0;1;0;1]) [1;0;1] [1;1;1].
Proof. split; [reflexivity|]. split; [reflexivity|repeat constructor]. Qed.

Example exact_key_ties_use_class_order_without_dropping_duplicates :
  ChildrenPrepared Nat.compare (fun _ => 0) true [3;0;3] [0;3;3].
Proof.
  apply canonical_children with (keyed := [(0,0);(0,3);(0,3)]).
  - apply perm_swap.
  - repeat match goal with
    | |- StronglySorted _ _ => constructor
    | |- Forall _ _ => constructor
    end.
    all: unfold pair_order; cbn; right; split; [reflexivity|lia].
Qed.

Example ordered_children_keep_the_same_unsorted_duplicate_vector :
  ChildrenPrepared Nat.compare (fun _ => 0) false [3;0;3] [3;0;3].
Proof. constructor. Qed.

Definition late_segment_observation : E.NodeObservation :=
  ((9%N, [[Ascii.ascii_of_nat 0]; [Ascii.ascii_of_nat 0; Ascii.ascii_of_nat 1; Ascii.ascii_of_nat 2]]), [], false).

Example a_late_segment_refusal_retains_the_first_segments_private_charge : forall word_max,
  64 <= word_max ->
  CounterStop (U.projection_limits word_max 0 4 4 2 2 64) 0 late_segment_observation 7 0
    U.SegmentByteLimit 8 0.
Proof.
  intros word_max Hword. apply stop_payload_charge.
  - unfold B.U32Fits, B.WordFits. vm_compute. reflexivity.
  - cbn [late_segment_observation U.observation_segments fst snd U.charge_segments List.length].
    rewrite U.payload_charging_succeeds_at_both_exact_bounds by (cbn; lia).
    reflexivity.
Qed.

Definition second_variable_observations :=
  [U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false;
   U.push_observation (Q.machine_main Q.example_variable_projection) [] [2] false].
Definition repeated_variable_observations := V.variable_observations ++ second_variable_observations.

Definition repeated_variable_labels : list MachineLabel :=
  [(100%N, [Ascii.ascii_of_nat 118]); (0%N, [Ascii.ascii_of_nat 86]);
   (100%N, [Ascii.ascii_of_nat 118]); (0%N, [Ascii.ascii_of_nat 86])].

Definition repeated_variable_label_table : list MachineLabel :=
  [(0%N, [Ascii.ascii_of_nat 86]); (100%N, [Ascii.ascii_of_nat 118])].

Definition direct_fixture_limits word := U.projection_limits word 0 4 2 2 9 18.

Definition direct_fixture_graph count := EG.mkEGraph Member.identity_union_find (fun class =>
  match count, class with
  | S _, 0 => [(1, [])]
  | S (S _), 1 => [(2, [0])]
  | _, _ => []
  end).

Definition direct_fixture_head symbol : option B.OperatorObservation :=
  match symbol with
  | 1 => Some (fst (fst (U.push_observation Q.example_variable_template
      [B.variable_bytes (C.BoundVariable 0 1)] [] false)))
  | 2 => Some (fst (fst (U.push_observation (Q.machine_main Q.example_variable_projection) [] [0] false)))
  | _ => None
  end.

Definition direct_fixture_memo graph symbol children : option EG.ClassId :=
  match symbol, children with
  | 1, [] => match EG.nodes graph 0 with [(1, [])] => Some 0 | _ => None end
  | 2, [0] => match EG.nodes graph 1 with [(2, [0])] => Some 1 | _ => None end
  | _, _ => None
  end.

Theorem repeated_variable_labels_have_the_exact_unique_table :
  LabelTable repeated_variable_labels repeated_variable_label_table.
Proof.
  split.
  - intros discriminant left right Hleft Hright.
    cbn in Hleft, Hright. intuition congruence.
  - split.
    + repeat constructor.
    + split.
      * repeat constructor; cbn; intuition discriminate.
      * intros pair. cbn. tauto.
Qed.

Theorem the_direct_fixture_graph_zero_is_fresh : FreshGraph (direct_fixture_graph 0).
Proof. split; reflexivity. Qed.

Theorem extending_the_direct_fixture_retains_every_stored_membership : forall before after,
  before <= after -> MembershipPreserved (direct_fixture_graph before) (direct_fixture_graph after).
Proof.
  intros before after Horder output symbol children [stored [Hmember Hrepresentatives]].
  exists stored. split; [|exact Hrepresentatives].
  destruct before as [|[|before]], after as [|[|after]]; try lia;
    destruct output as [|[|output]]; cbn in Hmember |- *; auto; contradiction.
Qed.

Theorem the_direct_fixture_retains_its_exact_variable_node : forall count,
  1 <= count -> Member.NodeMember (direct_fixture_graph count) 0 1 [].
Proof.
  intros [|[|count]] Hcount; try lia;
    apply Member.an_exact_stored_node_supplies_membership; now left.
Qed.

Theorem the_direct_fixture_retains_its_exact_main_node : forall count,
  2 <= count -> Member.NodeMember (direct_fixture_graph count) 1 2 [0].
Proof.
  intros [|[|count]] Hcount; try lia.
  apply Member.an_exact_stored_node_supplies_membership. now left.
Qed.

Theorem the_repeated_variable_direct_loader_has_complete_initialization : forall word,
  InitializationObserved (direct_fixture_limits word) successful_allocator
    repeated_variable_observations repeated_variable_labels repeated_variable_label_table (direct_fixture_graph 0).
Proof.
  intros word. split; [cbn; lia|]. split; [repeat constructor|]. split.
  - split; [apply every_exact_request_succeeds_with_the_successful_allocator|].
    split; [exact repeated_variable_labels_have_the_exact_unique_table|].
    split; [apply every_exact_request_succeeds_with_the_successful_allocator|
      apply every_request_roster_succeeds_with_the_successful_allocator].
  - split; [exact the_direct_fixture_graph_zero_is_fresh|
      apply every_exact_request_succeeds_with_the_successful_allocator].
Qed.

Theorem bounded_observation_totals_supply_the_direct_fixture_counters :
  forall word position observation payload children,
  B.U32Fits position ->
  Forall (fun segment => length segment <= 9) (U.observation_segments observation) ->
  64 <= word -> payload + U.observation_payload_bytes observation <= 18 ->
  children + U.observation_child_count observation <= 2 ->
  NodeCounters (direct_fixture_limits word) position observation payload children
    (payload + U.observation_payload_bytes observation) (children + U.observation_child_count observation).
Proof.
  intros word position observation payload children Hindex Hsegments Hword Hpayload Hchildren.
  split; [exact Hindex|]. split.
  - apply U.segment_charging_succeeds_with_finite_sums_and_successful_copies.
    + exact Hsegments.
    + cbn [direct_fixture_limits U.word_ceiling]. unfold U.observation_payload_bytes in Hpayload. lia.
    + exact Hpayload.
    + intros. reflexivity.
  - split; [apply U.a_representable_sum_passes_the_existing_overflow_check|];
      cbn [direct_fixture_limits U.word_ceiling U.projected_child_limit]; lia.
Qed.

Section DirectFixture.
Variable word : nat.
Hypothesis Hword : 64 <= word.

Definition FixtureNodeLoaded := NodeLoaded Nat.compare (fun _ class => class) direct_fixture_head
  direct_fixture_memo (direct_fixture_limits word) 2 successful_allocator repeated_variable_observations.
Definition FixturePrefix := LoadedPrefix Nat.compare (fun _ class => class) direct_fixture_head
  direct_fixture_memo (direct_fixture_limits word) 2 successful_allocator repeated_variable_observations
  repeated_variable_labels repeated_variable_label_table.

Theorem the_first_direct_fixture_node_inserts_the_variable :
  FixtureNodeLoaded 0 (direct_fixture_graph 0) [] 0 0 0 (direct_fixture_graph 1) 9 0 1 0.
Proof.
  eapply node_loaded with
    (observation := U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false)
    (mapped := []) (prepared := []) (symbol := 1).
  - reflexivity.
  - reflexivity.
  - apply bounded_observation_totals_supply_the_direct_fixture_counters; try exact Hword.
    + unfold B.U32Fits, B.WordFits. vm_compute. reflexivity.
    + repeat constructor.
    + vm_compute. lia.
    + cbn. lia.
  - apply every_exact_request_succeeds_with_the_successful_allocator.
  - constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - reflexivity.
  - apply insertion_fresh.
    + reflexivity.
    + lia.
    + apply the_direct_fixture_retains_its_exact_variable_node. lia.
    + apply extending_the_direct_fixture_retains_every_stored_membership. lia.
Qed.

Theorem the_second_direct_fixture_node_inserts_the_main :
  FixtureNodeLoaded 1 (direct_fixture_graph 1) [0] 9 0 1 (direct_fixture_graph 2) 9 1 2 1.
Proof.
  eapply node_loaded with
    (observation := U.push_observation (Q.machine_main Q.example_variable_projection) [] [0] false)
    (mapped := [0]) (prepared := [0]) (symbol := 2).
  - reflexivity.
  - reflexivity.
  - apply bounded_observation_totals_supply_the_direct_fixture_counters; try exact Hword.
    + unfold B.U32Fits, B.WordFits. vm_compute. reflexivity.
    + repeat constructor.
    + cbn. lia.
    + cbn. lia.
  - apply every_exact_request_succeeds_with_the_successful_allocator.
  - repeat constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - reflexivity.
  - apply insertion_fresh.
    + reflexivity.
    + lia.
    + apply the_direct_fixture_retains_its_exact_main_node. lia.
    + apply extending_the_direct_fixture_retains_every_stored_membership. lia.
Qed.

Theorem the_third_direct_fixture_node_reuses_the_variable_at_capacity :
  FixtureNodeLoaded 2 (direct_fixture_graph 2) [0;1] 9 1 2 (direct_fixture_graph 2) 18 1 2 0.
Proof.
  eapply node_loaded with
    (observation := U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false)
    (mapped := []) (prepared := []) (symbol := 1).
  - reflexivity.
  - reflexivity.
  - apply bounded_observation_totals_supply_the_direct_fixture_counters; try exact Hword.
    + unfold B.U32Fits, B.WordFits. vm_compute. reflexivity.
    + repeat constructor.
    + vm_compute. lia.
    + cbn. lia.
  - apply every_exact_request_succeeds_with_the_successful_allocator.
  - constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - reflexivity.
  - apply an_existing_node_succeeds_at_the_configured_capacity with (memo_class := 0).
    + reflexivity.
    + apply the_direct_fixture_retains_its_exact_variable_node. lia.
Qed.

Theorem the_fourth_direct_fixture_node_reuses_the_main_at_capacity :
  FixtureNodeLoaded 3 (direct_fixture_graph 2) [0;1;0] 18 1 2 (direct_fixture_graph 2) 18 2 2 1.
Proof.
  eapply node_loaded with
    (observation := U.push_observation (Q.machine_main Q.example_variable_projection) [] [2] false)
    (mapped := [0]) (prepared := [0]) (symbol := 2).
  - reflexivity.
  - reflexivity.
  - apply bounded_observation_totals_supply_the_direct_fixture_counters; try exact Hword.
    + unfold B.U32Fits, B.WordFits. vm_compute. reflexivity.
    + repeat constructor.
    + cbn. lia.
    + cbn. lia.
  - apply every_exact_request_succeeds_with_the_successful_allocator.
  - repeat constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - constructor.
  - apply every_request_roster_succeeds_with_the_successful_allocator.
  - reflexivity.
  - apply an_existing_node_succeeds_at_the_configured_capacity with (memo_class := 1).
    + reflexivity.
    + apply the_direct_fixture_retains_its_exact_main_node. lia.
Qed.

Theorem the_complete_direct_loader_reuses_two_nodes_without_losing_four_machine_positions :
  FixturePrefix 4 (direct_fixture_graph 2) [0;1;0;1] 18 2 2.
Proof.
  change (FixturePrefix 4 (direct_fixture_graph 2) ([0;1;0] ++ [1]) 18 2 2).
  eapply loaded_prefix_step; [|exact the_fourth_direct_fixture_node_reuses_the_main_at_capacity].
  change (FixturePrefix 3 (direct_fixture_graph 2) ([0;1] ++ [0]) 18 1 2).
  eapply loaded_prefix_step; [|exact the_third_direct_fixture_node_reuses_the_variable_at_capacity].
  change (FixturePrefix 2 (direct_fixture_graph 2) ([0] ++ [1]) 9 1 2).
  eapply loaded_prefix_step; [|exact the_second_direct_fixture_node_inserts_the_main].
  change (FixturePrefix 1 (direct_fixture_graph 1) ([] ++ [0]) 9 0 1).
  eapply loaded_prefix_step; [|exact the_first_direct_fixture_node_inserts_the_variable].
  apply loaded_prefix_initial. apply the_repeated_variable_direct_loader_has_complete_initialization.
Qed.

Theorem the_complete_direct_loader_returns_every_requested_root_occurrence :
  FixturePrefix 4 (direct_fixture_graph 2) [0;1;0;1] 18 2 2 /\
  RootsReturned successful_allocator [0;1;0;1] [3;1;3] [1;1;1] /\
  K.ChildrenRemapped (source_class [1;3] [0;1;0;1]) [1;0;1] [1;1;1].
Proof.
  split; [exact the_complete_direct_loader_reuses_two_nodes_without_losing_four_machine_positions|].
  split.
  - split; [apply every_exact_request_succeeds_with_the_successful_allocator|repeat constructor].
  - repeat constructor.
Qed.

End DirectFixture.

Example the_second_direct_variable_chunk_has_its_exact_source_materialization :
  Material.SelectedNodeMaterialization Q.example_context (0, RewriteProjectionArena.R.example_variable_source) [1] 2
    Arena.repeated_variable_machine 3 second_variable_observations.
Proof.
  pose proof (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)) as Hrow.
  pose proof Hrow as (_ & _ & _ & _ & _ & _ & _ & _ & Hchecked).
  set (auxiliary := P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template)
    (P.encode_variable (C.BoundVariable 0 1)))).
  set (observed := U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false).
  assert (Hfits : E.FieldPayloadFits (Q.SchemaVariable 0) (C.VariableField (C.BoundVariable 0 1))).
  { unfold E.FieldPayloadFits, B.VariableFits, B.U32Fits, B.WordFits. split; vm_compute; reflexivity. }
  eapply Material.selected_node_materialization with
    (declaration := Q.example_variable_declaration) (projection := Q.example_variable_projection)
    (mapped_fields := [C.VariableField (C.BoundVariable 0 1)])
    (auxiliaries := [auxiliary]) (children := [2])
    (blocks := [(P.compiled_field [auxiliary] [2], [observed])]) (tokens := []) (segments := [])
    (main := P.machine_node (Q.abstract_template (Q.machine_main Q.example_variable_projection)) [2] false)
    (observation := U.push_observation (Q.machine_main Q.example_variable_projection) [] [2] false).
  - exact Hrow.
  - repeat split; reflexivity.
  - constructor; constructor.
  - apply V.one_checked_field_retains_its_explicit_materialization_block with
      (compiled := P.compiled_field [auxiliary] [2]); try exact Hchecked; try exact Hfits; try reflexivity.
    constructor; [|constructor]. exists Q.example_variable_template,
      (P.encode_variable (C.BoundVariable 0 1)), [B.variable_bytes (C.BoundVariable 0 1)].
    split.
    + split; [exact Hfits|]. exists 0. split; [constructor|reflexivity].
    + split; reflexivity.
  - constructor.
  - reflexivity.
  - split; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition direct_fixture_sources :=
  [(0, RewriteProjectionArena.R.example_variable_source); (0, RewriteProjectionArena.R.example_variable_source)].
Definition direct_fixture_emitted := Material.selected_variable_machine ++ Arena.repeated_variable_machine.
Definition direct_fixture_chunks : list Arena.SourceChunk :=
  [(Material.selected_variable_machine, V.variable_observations);
   (Arena.repeated_variable_machine, second_variable_observations)].

Theorem the_direct_fixture_reuses_the_existing_selected_source_arena :
  Arena.ArenaMaterialization Q.example_context direct_fixture_sources direct_fixture_emitted
    [1;3] direct_fixture_chunks repeated_variable_observations.
Proof.
  destruct Arena.repeated_operator_ids_retain_two_source_chunks_and_distinct_main_roots
    as (chunks & concrete & [Hprefix Hmaterial] & Hlength).
  split; [exact Hprefix|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros [|[|index]] chunk Hchunk; try (destruct index; discriminate).
  - cbn in Hchunk. injection Hchunk as <-. exists (0, RewriteProjectionArena.R.example_variable_source), 1.
    split; [reflexivity|]. split; [reflexivity|].
    exact V.the_existing_variable_source_has_the_explicit_observation_roster.
  - cbn in Hchunk. injection Hchunk as <-. exists (0, RewriteProjectionArena.R.example_variable_source), 3.
    split; [reflexivity|]. split; [reflexivity|].
    exact the_second_direct_variable_chunk_has_its_exact_source_materialization.
Qed.

Theorem the_selected_variable_row_retains_its_exact_template_label : forall role template tokens segments label,
  V.LabelledPayloadChoice Q.example_context V.variable_scope_labels
    (0, RewriteProjectionArena.R.example_variable_source) role template tokens segments label ->
  (fst template = 100%N /\ label = [Ascii.ascii_of_nat 118]) \/
  (fst template = 0%N /\ label = [Ascii.ascii_of_nat 86]).
Proof.
  intros role template tokens segments label (declaration & projection & row_labels & Hrow & Hlabels & Hchoice).
  cbn in Hlabels. injection Hlabels as <-.
  destruct role as [[field_index offset]|].
  - destruct Hchoice as (field & observation & slot & templates & Hfield & Hobservation & Hrole & Htemplates & Hlabel).
    destruct field_index as [|field_index]; [|destruct field_index; discriminate].
    cbn in Htemplates. injection Htemplates as <-.
    destruct slot as [|slot]; [|destruct slot; discriminate].
    cbn in Hlabel. injection Hlabel as <- <-. left. split; reflexivity.
  - cbn in Hchoice. injection Hchoice as <- <-. right. split; reflexivity.
Qed.

Theorem every_direct_fixture_source_label_retains_its_exact_discriminant :
  forall position node observation label,
  MachineLabelAt Q.example_context V.variable_scope_labels direct_fixture_sources [1;3]
    direct_fixture_chunks position node observation label ->
  (fst (fst (fst observation)) = 100%N /\ label = [Ascii.ascii_of_nat 118]) \/
  (fst (fst (fst observation)) = 0%N /\ label = [Ascii.ascii_of_nat 86]).
Proof.
  intros position node observation label
    (source_index & source & chunk & offset & root & role & input & tokens &
      Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Horigin & Hchoice & Hlabel & Hmaterial & Hlength & Hfits & Hmain).
  assert (Hactual : source = (0, RewriteProjectionArena.R.example_variable_source)).
  { apply nth_error_In in Hsource. cbn in Hsource. intuition congruence. }
  subst source.
  pose proof (E.materialization_retains_exact_fixed_and_dynamic_segments _ _ _ _ _ Hmaterial) as [Hdiscriminant Hsegments].
  rewrite Hdiscriminant. eapply the_selected_variable_row_retains_its_exact_template_label. exact Hlabel.
Qed.

Theorem the_direct_fixture_machine_labels_come_from_the_same_selected_sources :
  MachineLabelsFromSource Q.example_context V.variable_scope_labels direct_fixture_sources [1;3]
    direct_fixture_chunks direct_fixture_emitted repeated_variable_observations repeated_variable_labels.
Proof.
  split; [reflexivity|]. intros position observation Hlookup.
  assert (Hbound : position < length direct_fixture_emitted).
  { change (position < length repeated_variable_observations).
    apply nth_error_Some. intros Hmissing.
    discriminate (eq_trans (eq_sym Hlookup) Hmissing). }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hbound) as [node Hnode].
  destruct (V.every_existing_arena_position_has_a_source_labelled_resource_annotation
    _ _ _ _ _ _ _ _ _ _ _ the_direct_fixture_reuses_the_existing_selected_source_arena
    V.the_example_labels_retain_both_main_and_auxiliary_templates Hnode)
    as [actual [input [Hactual Hannotation]]].
  assert (actual = observation).
  { injection (eq_trans (eq_sym Hactual) Hlookup). auto. }
  subst actual.
  destruct (the_existing_annotation_supplies_the_same_actual_machine_label
    _ _ _ _ _ _ _ _ _ _ _ Hannotation) as [label [Hlabel Hlength]].
  exists node, label. split; [exact Hnode|]. split; [|exact Hlabel].
  pose proof (every_direct_fixture_source_label_retains_its_exact_discriminant _ _ _ _ Hlabel) as Htext.
  destruct position as [|[|[|[|position]]]]; cbn in Hlookup; try (destruct position; discriminate);
    injection Hlookup as <-; destruct Htext as [[Hdisc Htext]|[Hdisc Htext]];
    cbn in Hdisc; try discriminate; subst label; reflexivity.
Qed.

Theorem the_complete_direct_fixture_joins_source_labels_owner_and_returned_roots : forall word owner,
  64 <= word ->
  SourceLoadObserved Nat.compare (fun _ class => class) direct_fixture_head direct_fixture_memo
    (direct_fixture_limits word) 2 successful_allocator repeated_variable_observations
    repeated_variable_labels repeated_variable_label_table
    (owner : nat) owner Q.example_context Q.example_context V.variable_scope_labels
    direct_fixture_sources [1;3] direct_fixture_chunks direct_fixture_emitted
    [1;0;1] [3;1;3] [1;1;1] (direct_fixture_graph 2) [0;1;0;1] 18 2 2.
Proof.
  intros word owner Hword. split; [split; reflexivity|].
  split; [exact the_direct_fixture_reuses_the_existing_selected_source_arena|].
  split; [exact the_direct_fixture_machine_labels_come_from_the_same_selected_sources|].
  split; [apply the_complete_direct_loader_reuses_two_nodes_without_losing_four_machine_positions; exact Hword|].
  split; [repeat constructor|].
  split; [apply every_exact_request_succeeds_with_the_successful_allocator|repeat constructor].
Qed.

Definition allocation_site_eq_dec (left right : AllocationSite) : {left = right} + {left <> right}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition reject_nonempty_site denied : Allocator := fun site requested =>
  if allocation_site_eq_dec site denied then
    match requested with 0 => Some 0 | S _ => None end
  else Some requested.

Theorem a_single_site_refusal_preserves_zero_request_success : forall denied,
  AllocatorRefines (reject_nonempty_site denied).
Proof.
  intros denied. split.
  - intros site. unfold reject_nonempty_site. destruct (allocation_site_eq_dec site denied); discriminate.
  - intros site requested capacity Hcall. unfold reject_nonempty_site in Hcall.
    destruct (allocation_site_eq_dec site denied); [destruct requested|];
      try discriminate; injection Hcall as <-; lia.
Qed.

Theorem a_different_site_retains_its_exact_reservation : forall denied site requested,
  site <> denied -> Reserved (reject_nonempty_site denied) site requested.
Proof.
  intros denied site requested Hdifferent. exists requested. split; [|lia].
  unfold reject_nonempty_site. destruct (allocation_site_eq_dec site denied); [contradiction|reflexivity].
Qed.

Theorem the_repeated_variable_discriminant_roster_is_exact :
  Forall2 (fun observation labelled => fst (fst (fst observation)) = fst labelled)
    repeated_variable_observations repeated_variable_labels.
Proof. repeat constructor. Qed.

Example a_node_limit_refuses_before_any_initial_allocation : forall word,
  InitialStopped (U.projection_limits word 0 3 2 2 9 18) successful_allocator
    repeated_variable_observations repeated_variable_labels repeated_variable_label_table InitialNodeLimit [].
Proof. intros. constructor. cbn. lia. Qed.

Example an_initial_label_reservation_failure_reaches_no_later_site : forall word,
  InitialStopped (direct_fixture_limits word) (reject_nonempty_site InitialLabels)
    repeated_variable_observations repeated_variable_labels repeated_variable_label_table
    (InitialAllocation InitialLabels) [(InitialLabels,4)].
Proof. intros. apply initial_stopped_label_reservation; [cbn; lia|reflexivity]. Qed.

Example conflicting_labels_refuse_before_unique_label_storage : forall word,
  InitialStopped (direct_fixture_limits word) successful_allocator
    [U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false;
     U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false]
    [(100%N,[Ascii.ascii_of_nat 118]); (100%N,[Ascii.ascii_of_nat 119])] []
    (InitialLabelConflict 100%N) [(InitialLabels,2)].
Proof.
  intros word. eapply initial_stopped_label_conflict with
    (sorted := [(100%N,[Ascii.ascii_of_nat 118]); (100%N,[Ascii.ascii_of_nat 119])])
    (left := (100%N,[Ascii.ascii_of_nat 118])) (right := (100%N,[Ascii.ascii_of_nat 119])).
  - cbn. lia.
  - repeat constructor.
  - apply every_exact_request_succeeds_with_the_successful_allocator.
  - split; [apply Permutation_refl|]. repeat constructor; cbn; lia.
  - exists [], []. split; [reflexivity|]. split; [constructor|]. split; [reflexivity|discriminate].
Qed.

Example a_unique_label_reservation_failure_follows_conflict_validation : forall word,
  InitialStopped (direct_fixture_limits word) (reject_nonempty_site UniqueLabels)
    repeated_variable_observations repeated_variable_labels repeated_variable_label_table
    (InitialAllocation UniqueLabels) [(InitialLabels,4);(UniqueLabels,4)].
Proof.
  intros. apply initial_stopped_unique_reservation.
  - cbn. lia.
  - exact the_repeated_variable_discriminant_roster_is_exact.
  - apply a_different_site_retains_its_exact_reservation. discriminate.
  - exact repeated_variable_labels_have_the_exact_unique_table.
  - reflexivity.
Qed.

Example a_label_copy_failure_follows_both_container_reservations : forall word,
  InitialStopped (direct_fixture_limits word) (reject_nonempty_site (LabelBytes 1))
    repeated_variable_observations repeated_variable_labels repeated_variable_label_table
    (InitialAllocation (LabelBytes 1))
    [(InitialLabels,4);(UniqueLabels,4);(LabelBytes 0,1);(LabelBytes 1,1)].
Proof.
  intros. eapply initial_stopped_label_copy with (amount := 1).
  - cbn. lia.
  - exact the_repeated_variable_discriminant_roster_is_exact.
  - apply a_different_site_retains_its_exact_reservation. discriminate.
  - exact repeated_variable_labels_have_the_exact_unique_table.
  - apply a_different_site_retains_its_exact_reservation. discriminate.
  - exists [(LabelBytes 0,1)], []. split; [reflexivity|]. split.
    + constructor; [|constructor]. exists 1. split; [reflexivity|cbn; lia].
    + split; reflexivity.
Qed.

Example class_storage_failure_follows_complete_label_validation_and_copying : forall word,
  InitialStopped (direct_fixture_limits word) (reject_nonempty_site NodeClasses)
    repeated_variable_observations repeated_variable_labels repeated_variable_label_table
    (InitialAllocation NodeClasses)
    [(InitialLabels,4);(UniqueLabels,4);(LabelBytes 0,1);(LabelBytes 1,1);(NodeClasses,4)].
Proof.
  intros. apply initial_stopped_class_reservation with (graph := direct_fixture_graph 0).
  - cbn. lia.
  - exact the_repeated_variable_discriminant_roster_is_exact.
  - split; [apply a_different_site_retains_its_exact_reservation; discriminate|].
    split; [exact repeated_variable_labels_have_the_exact_unique_table|].
    split; [apply a_different_site_retains_its_exact_reservation; discriminate|].
    change (Reservations (reject_nonempty_site NodeClasses) [(LabelBytes 0,1);(LabelBytes 1,1)]).
    constructor; [apply a_different_site_retains_its_exact_reservation; discriminate|].
    constructor; [apply a_different_site_retains_its_exact_reservation; discriminate|constructor].
  - exact the_direct_fixture_graph_zero_is_fresh.
  - reflexivity.
Qed.

Definition aliased_fixture_find class := match class with 3 => 2 | _ => class end.
Lemma aliased_fixture_find_is_idempotent : forall class,
  aliased_fixture_find (aliased_fixture_find class) = aliased_fixture_find class.
Proof. intros [|[|[|[|class]]]]; reflexivity. Qed.
Definition aliased_multihead_graph := EG.mkEGraph
  (EG.mkUF aliased_fixture_find aliased_fixture_find_is_idempotent)
  (EG.nodes Member.multiple_head_graph).

Example equivalent_returned_classes_retain_both_exact_heads :
  EG.equiv (EG.uf aliased_multihead_graph) 2 3 /\
  Member.NodeMember aliased_multihead_graph 3 164 [0;1;0] /\
  Member.NodeMember aliased_multihead_graph 3 190 [].
Proof.
  split; [reflexivity|]. split; apply Member.an_exact_stored_node_supplies_membership;
    cbn; auto.
Qed.

Example full_head_comparison_retains_segment_order_splits_and_empty_segments :
  ((9%N,[[Ascii.ascii_of_nat 1];[Ascii.ascii_of_nat 2]]) : B.OperatorObservation) <>
    (9%N,[[Ascii.ascii_of_nat 2];[Ascii.ascii_of_nat 1]]) /\
  ((9%N,[[Ascii.ascii_of_nat 1];[Ascii.ascii_of_nat 2]]) : B.OperatorObservation) <>
    (9%N,[[Ascii.ascii_of_nat 1;Ascii.ascii_of_nat 2]]) /\
  ((9%N,[]) : B.OperatorObservation) <> (9%N,[[]]).
Proof. repeat split; discriminate. Qed.

Example a_missing_final_root_preserves_the_successful_lookup_prefix :
  RootsStopped successful_allocator [0;1;0;1] [3;4;1] (MissingRoot 4) [(FinalRoots,3)].
Proof.
  eapply roots_stopped_lookup with (mapped := [1]).
  - apply every_exact_request_succeeds_with_the_successful_allocator.
  - exists [3], [1]. split; [reflexivity|]. split; [repeat constructor|reflexivity].
Qed.

Example a_final_root_allocation_failure_precedes_every_root_lookup :
  RootsStopped (reject_nonempty_site FinalRoots) [0;1;0;1] [3;1;3] RootAllocation [(FinalRoots,3)].
Proof. constructor. reflexivity. Qed.

Example a_missing_child_stops_after_its_reservation_before_payload_copying : forall word,
  64 <= word ->
  NodeStopped Nat.compare (fun _ class => class) direct_fixture_head direct_fixture_memo
    (direct_fixture_limits word) 2 successful_allocator
    0 (direct_fixture_graph 0) [] 0 0 0
    (U.push_observation (Q.machine_main Q.example_variable_projection) [] [0] false)
    (MissingChild 0) 0 1 [(Children 0,1)].
Proof.
  intros word Hword. eapply node_stopped_child_lookup with (mapped := []).
  - apply bounded_observation_totals_supply_the_direct_fixture_counters; try exact Hword.
    + unfold B.U32Fits, B.WordFits. vm_compute. reflexivity.
    + constructor.
    + cbn. lia.
    + cbn. lia.
  - apply every_exact_request_succeeds_with_the_successful_allocator.
  - exists [], []. split; [reflexivity|]. split; [constructor|reflexivity].
Qed.

Example an_owner_change_is_refused_even_with_the_same_projection_context :
  ~ RetainedInvocation 4 5 Q.example_context Q.example_context.
Proof. apply retained_invocations_do_not_infer_owner_identity_from_equal_head_bytes. discriminate. Qed.

End RewriteSourceHeadOrigin.
