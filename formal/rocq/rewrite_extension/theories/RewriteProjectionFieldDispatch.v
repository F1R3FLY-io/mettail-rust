From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionParentComposition.
Import ListNotations.
Module T := RewriteProjectionParentComposition.RewriteProjectionParentComposition.
Module H := RewriteProjectionParentComposition.H.
Module J := RewriteProjectionParentComposition.J.
Module L := RewriteProjectionPathMapFields.L.
Module F := RewriteProjectionPathMapFields.F.
Module N := RewriteProjectionParentComposition.N.
Module V := RewriteProjectionParentComposition.V.
Module U := RewriteProjectionParentComposition.U.
Module B := RewriteProjectionParentComposition.B.
Module C := RewriteProjectionParentComposition.C.
Module M := RewriteProjectionParentComposition.M.
Module P := RewriteProjectionParentComposition.P.
Module R := RewriteProjectionParentComposition.R.
Module A := RewriteProjectionParentComposition.A.
Module E := RewriteProjectionParentComposition.E.
Module Q := RewriteProjectionParentComposition.Q.

Module RewriteProjectionFieldDispatch.

Theorem mapped_value_entries_supply_the_original_reference_extraction :
  forall resolve original mapped resolved,
  Forall2 (R.CollectionEntryMapped resolve) original mapped ->
  P.value_references mapped = Some resolved ->
  exists requested, P.value_references original = Some requested /\
    RewriteProjectionRoots.K.ChildrenRemapped resolve requested resolved.
Proof.
  intros resolve original mapped resolved Hmapping Hresolved.
  pose proof (J.compiled_values_retain_every_original_direct_reference _ _ _ Hmapping _ Hresolved) as Hentries.
  clear Hmapping Hresolved mapped.
  induction Hentries.
  - exists []. split; [reflexivity|constructor].
  - destruct H as [reference [Hentry Htarget]]. unfold J.CollectionValue in Hentry. subst x.
    destruct IHHentries as [requested [Hextract Hreferences]].
    exists (reference :: requested). split.
    + cbn [P.value_references]. now rewrite Hextract.
    + constructor; assumption.
Qed.

Inductive ExistingFieldCase : P.FieldProjection -> C.Field -> Prop :=
| existing_child : forall reference,
    ExistingFieldCase P.ProjectChild (C.ChildRef reference)
| existing_optional : forall none reference,
    ExistingFieldCase (P.ProjectOptional none) (C.OptionalRef (Some reference))
| existing_payload : forall projection field,
    L.PayloadLeaf field -> ExistingFieldCase projection field
| existing_vector : forall projection field requested,
    L.VectorFieldInput projection field requested -> ExistingFieldCase projection field
| existing_scope : forall domain template arity body,
    ExistingFieldCase (P.ProjectScope domain template) (C.ScopeRef domain arity body)
| existing_pairs : forall kind spine pair order entries,
    ExistingFieldCase (P.ProjectPairCollection kind spine pair order) (C.CollectionRefs kind entries)
| existing_inline_pairs : forall kind pair entries,
    ExistingFieldCase (P.ProjectInlinePairCollection kind pair) (C.CollectionRefs kind entries)
| existing_inline_values : forall kind entries,
    ExistingFieldCase (P.ProjectInlineValueCollection kind) (C.CollectionRefs kind entries)
| existing_pathmap : forall empty set map pair mode entries,
    ExistingFieldCase (P.ProjectInlinePathMap empty set map pair) (C.PathMapRefs mode entries).

Theorem existing_compilation_and_mapping_cover_every_original_field :
  forall resolve original mapped base projection compiled,
  R.FieldReferencesMapped resolve original mapped ->
  P.compile_field base projection mapped = Some compiled -> ExistingFieldCase projection original.
Proof.
  intros resolve original mapped base projection compiled Hmapping Hcompile.
  destruct Hmapping; destruct projection; cbn [P.compile_field] in Hcompile; try discriminate;
    try apply existing_child; try apply existing_optional;
    try (apply existing_payload; constructor);
    try (eapply existing_vector; constructor);
    try apply existing_pathmap.
  all: match type of Hcompile with
    | context [Nat.eqb ?expected ?actual] => destruct (Nat.eqb expected actual) eqn:Hequal
    end; try discriminate; apply Nat.eqb_eq in Hequal; subst.
  all: try apply existing_pairs; try apply existing_inline_pairs; try apply existing_inline_values; try apply existing_scope.
  destruct (P.value_references targets) as [resolved|] eqn:Hresolved; [|discriminate].
  destruct (mapped_value_entries_supply_the_original_reference_extraction _ _ _ _ H Hresolved)
    as [requested [Hrequested Hreferences]].
  eapply existing_vector. constructor. exact Hrequested.
Qed.

Theorem selected_payload_roles_preserve_the_exact_copied_segment :
  forall projection field slot tokens segments bytes,
  E.FieldRole projection field 0 slot tokens segments -> L.CopiedFieldBytes field bytes ->
  segments = [B.octet_bytes bytes].
Proof.
  intros projection field slot tokens segments bytes Hrole Hbytes.
  inversion Hbytes; subst; inversion Hrole; subst; reflexivity.
Qed.

Theorem selected_copied_payloads_cannot_skip_their_preparation :
  forall ceiling allocate source field_index projection field slot tokens segments bytes preparation,
  E.FieldRole projection field 0 slot tokens segments -> L.CopiedFieldBytes field bytes ->
  L.PayloadHelpersObserved ceiling allocate source field_index field segments preparation ->
  preparation = N.prepare_single_segment allocate (N.DynamicSegments source (Some field_index))
    (N.prepare_copy_bytes allocate (N.DynamicBytes source (Some field_index)) (B.octet_bytes bytes)).
Proof.
  intros ceiling allocate source field_index projection field slot tokens segments bytes preparation Hrole Hbytes Hhelpers.
  pose proof (selected_payload_roles_preserve_the_exact_copied_segment _ _ _ _ _ _ Hrole Hbytes) as ->.
  inversion Hhelpers; subst.
  - match goal with Hactual : L.CopiedFieldBytes field ?actual |- _ =>
      pose proof (L.copied_payload_bytes_are_determined_by_the_original_field _ _ _ Hbytes Hactual) as Hequal
    end. now subst.
  - inversion Hbytes.
  - inversion Hbytes.
Qed.

Theorem an_actual_source_field_selects_an_existing_dispatch_case :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    sources emitted roots chunks concrete source_index source field_index original,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error sources source_index = Some source ->
  nth_error (C.node_fields (snd source)) field_index = Some original ->
  exists projection,
    L.SourceFieldProjectionAt context sources source_index field_index projection /\
    ExistingFieldCase projection original.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete source_index source field_index original Harena Hsource Horiginal.
  destruct (J.every_original_source_field_has_its_actual_compilation_and_auxiliary_sites
    context sources emitted roots chunks concrete source_index source field_index original Harena Hsource Horiginal)
    as [base [schema [observation [mapped [compiled [Hchecked [Hfits [Hmapping [Hprojection [Hcompile Hsites]]]]]]]]]].
  exists (Q.observed_projection observation). split; [exact Hprojection|].
  eapply existing_compilation_and_mapping_cover_every_original_field; eauto.
Qed.

Definition AuxiliaryContribution result (root : nat) (contribution : list nat) :=
  match result with F.FieldCompleted _ => contribution = [root] | _ => True end.

Definition completed_parent_order observation previous :=
  if U.inline_projection (Q.observed_projection observation)
  then Q.observed_canonicalize observation else previous.

Definition completed_field_output result (contribution : list nat) (order : bool) :=
  match result with F.FieldCompleted _ => Some (contribution, order) | _ => None end.

Section ExistingArena.
Context {Grammar Bindings : Type} (context : Q.ProjectionContext Grammar Bindings).
Variables labels : list V.BorrowedRowLabels.
Variables sources : list Q.SourceNode.
Variables emitted : list P.MachineNode.
Variables roots : list nat.
Variables chunks : list A.SourceChunk.
Variables concrete : list E.NodeObservation.
Variable limits : U.ProjectionLimits.
Variable allocations : nat -> U.AllocationResults.

Definition SourceFieldSelectionAt source_index field_index original observation :=
  exists source declaration row schema,
    nth_error sources source_index = Some source /\
    nth_error (C.node_fields (snd source)) field_index = Some original /\
    Q.SelectedProjectionRow context (fst source) declaration row /\
    nth_error (Q.signature_fields declaration) field_index = Some schema /\
    nth_error (Q.machine_fields row) field_index = Some observation.

Inductive FieldDispatchObserved allocate source_index field_index position before current
    : C.Field -> P.FieldProjection -> list nat -> list N.PreparationCall -> F.FieldExit -> Prop :=
| dispatch_child : forall reference contribution calls result,
    L.DirectFieldObserved (firstn source_index roots) reference before contribution calls result ->
    FieldDispatchObserved allocate source_index field_index position before current
      (C.ChildRef reference) P.ProjectChild contribution calls result
| dispatch_optional : forall none reference contribution calls result,
    L.DirectFieldObserved (firstn source_index roots) reference before contribution calls result ->
    FieldDispatchObserved allocate source_index field_index position before current
      (C.OptionalRef (Some reference)) (P.ProjectOptional none) contribution calls result
| dispatch_payload : forall original projection slot tokens segments root contribution calls result,
    E.FieldRole projection original 0 slot tokens segments ->
    L.PayloadLeafObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index field_index original segments position before root calls result ->
    AuxiliaryContribution result root contribution ->
    FieldDispatchObserved allocate source_index field_index position before current original projection contribution calls result
| dispatch_vector : forall original projection requested root contribution calls result,
    L.VectorFieldInput projection original requested ->
    L.ReferencesAuxiliaryObserved context labels sources emitted roots chunks concrete limits allocations
      allocate (N.FieldChildren source_index field_index) (firstn source_index roots) requested position before root calls result ->
    AuxiliaryContribution result root contribution ->
    FieldDispatchObserved allocate source_index field_index position before current original projection contribution calls result
| dispatch_scope : forall domain template arity body contribution calls result,
    F.ScopeFieldObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index field_index (firstn source_index roots) arity body position before contribution calls result ->
    FieldDispatchObserved allocate source_index field_index position before current
      (C.ScopeRef domain arity body) (P.ProjectScope domain template) contribution calls result
| dispatch_pairs : forall kind entries spine pair order contribution calls result,
    J.PairCollectionObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index field_index (firstn source_index roots) entries position before contribution calls result ->
    FieldDispatchObserved allocate source_index field_index position before current
      (C.CollectionRefs kind entries) (P.ProjectPairCollection kind spine pair order) contribution calls result
| dispatch_inline_pairs : forall kind entries pair contribution calls result,
    J.InlinePairObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index field_index (firstn source_index roots) entries position before current contribution calls result ->
    FieldDispatchObserved allocate source_index field_index position before current
      (C.CollectionRefs kind entries) (P.ProjectInlinePairCollection kind pair) contribution calls result
| dispatch_inline_values : forall kind entries contribution calls result,
    J.InlineValueObserved limits allocate source_index field_index (firstn source_index roots)
      entries before current contribution calls result ->
    FieldDispatchObserved allocate source_index field_index position before current
      (C.CollectionRefs kind entries) (P.ProjectInlineValueCollection kind) contribution calls result
| dispatch_pathmap : forall mode entries empty set map pair contribution calls result,
    H.PathMapObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index field_index (firstn source_index roots) mode entries position before current contribution calls result ->
    FieldDispatchObserved allocate source_index field_index position before current
      (C.PathMapRefs mode entries) (P.ProjectInlinePathMap empty set map pair) contribution calls result.

Definition FieldPreparationObserved allocate source_index field_index original observation position before current order output calls result :=
  exists contribution,
    F.ContinueAfterPreparation (N.prepare_field_index (U.index_ceiling limits) field_index) before
      (fun checked_index later_calls final =>
        SourceFieldSelectionAt source_index checked_index original observation /\
        FieldDispatchObserved allocate source_index checked_index position before current original
          (Q.observed_projection observation) contribution later_calls final) calls result /\
    output = completed_field_output result contribution (completed_parent_order observation order).

Theorem field_index_refusal_prevents_dispatch_and_exposes_no_parent_output :
  forall allocate source_index field_index original observation position before current order,
  U.index_ceiling limits < field_index ->
  FieldPreparationObserved allocate source_index field_index original observation position before current order None []
    (F.FieldPreparationRefused (N.PreparationFieldIndexFailure field_index) before).
Proof.
  intros. exists []. split; [|reflexivity].
  apply F.stop_after_preparation. rewrite N.field_index_refusal_keeps_the_actual_index_and_has_no_allocation by assumption.
  reflexivity.
Qed.

Theorem a_checked_field_index_passes_the_original_field_to_its_existing_dispatch :
  forall allocate source_index field_index original observation position before current order contribution calls result,
  field_index <= U.index_ceiling limits ->
  SourceFieldSelectionAt source_index field_index original observation ->
  FieldDispatchObserved allocate source_index field_index position before current original
    (Q.observed_projection observation) contribution calls result ->
  FieldPreparationObserved allocate source_index field_index original observation position before current order
    (completed_field_output result contribution (completed_parent_order observation order)) calls result.
Proof.
  intros allocate source_index field_index original observation position before current order contribution calls result
    Hindex Hsource Hdispatch.
  exists contribution. split; [|reflexivity].
  unfold N.prepare_field_index. rewrite (proj2 (Nat.leb_le _ _) Hindex).
  change (F.ContinueAfterPreparation (N.local_observation [] (N.PreparationReady field_index)) before
    (fun checked_index later_calls final => SourceFieldSelectionAt source_index checked_index original observation /\
      FieldDispatchObserved allocate source_index checked_index position before current original
        (Q.observed_projection observation) contribution later_calls final) ([] ++ calls) result).
  apply F.continue_after_preparation with (value := field_index); [reflexivity|auto].
Qed.

Theorem completed_field_preparation_retains_the_actual_source_selection :
  forall allocate source_index field_index original observation position before current order output calls after,
  FieldPreparationObserved allocate source_index field_index original observation position before current order
    output calls (F.FieldCompleted after) ->
  field_index <= U.index_ceiling limits /\
  SourceFieldSelectionAt source_index field_index original observation /\
  exists contribution,
    output = Some (contribution, completed_parent_order observation order) /\
    FieldDispatchObserved allocate source_index field_index position before current original
      (Q.observed_projection observation) contribution calls (F.FieldCompleted after).
Proof.
  intros allocate source_index field_index original observation position before current order output calls after
    [contribution [Hprepare Houtput]].
  destruct (Nat.leb_spec0 field_index (U.index_ceiling limits)) as [Hindex|Hindex].
  - assert (Hready : N.preparation_result (N.prepare_field_index (U.index_ceiling limits) field_index) = N.PreparationReady field_index).
    { unfold N.prepare_field_index. rewrite (proj2 (Nat.leb_le _ _) Hindex). reflexivity. }
    destruct (F.ready_preparation_passes_its_exact_value_and_preserves_call_order _ _ _ _ _ _ _ Hready Hprepare)
      as [later [Hcalls [Hsource Hdispatch]]].
    cbn [N.prepare_field_index N.attempted_calls] in Hcalls. subst calls.
    split; [exact Hindex|]. split; [exact Hsource|]. exists contribution. split; assumption.
  - assert (Hlarge : U.index_ceiling limits < field_index) by lia.
    pose proof (N.field_index_refusal_keeps_the_actual_index_and_has_no_allocation _ _ Hlarge) as Hrefused.
    assert (Hresult : N.preparation_result (N.prepare_field_index (U.index_ceiling limits) field_index) =
      N.PreparationRefused (N.PreparationFieldIndexFailure field_index)) by (rewrite Hrefused; reflexivity).
    destruct (F.preparation_refusal_preserves_its_exact_private_state_and_call_prefix _ _ _ _ _ _ _ Hresult Hprepare).
    discriminate.
Qed.

Theorem refused_field_preparation_never_exposes_a_completed_parent_contribution :
  forall allocate source_index field_index original observation position before current order output calls result,
  FieldPreparationObserved allocate source_index field_index original observation position before current order output calls result ->
  (forall after, result <> F.FieldCompleted after) -> output = None.
Proof.
  intros allocate source_index field_index original observation position before current order output calls result
    [contribution [Hprepare Houtput]] Hrefused.
  destruct result; cbn [completed_field_output] in Houtput; [exfalso; eapply Hrefused; reflexivity|exact Houtput|exact Houtput].
Qed.

End ExistingArena.

Theorem a_successful_dispatch_retains_the_existing_next_parent_order : forall schemas observations index schema observation,
  Q.FieldsCompatible 0 (length schemas) schemas observations ->
  nth_error schemas index = Some schema -> nth_error observations index = Some observation ->
  completed_parent_order observation (Q.main_canonicalize (firstn index observations)) =
    Q.main_canonicalize (firstn (S index) observations).
Proof.
  intros. unfold completed_parent_order. symmetry.
  eapply T.a_checked_field_updates_only_its_admitted_parent_order; eauto.
Qed.

End RewriteProjectionFieldDispatch.
