From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionSourceTraversal.
Import ListNotations.
Module T := RewriteProjectionSourceTraversal.RewriteProjectionSourceTraversal.
Module Q := RewriteProjectionSourceTraversal.Q.
Module E := RewriteProjectionSourceTraversal.E.
Module R := RewriteProjectionSourceTraversal.R.
Module C := RewriteProjectionSourceTraversal.C.
Module P := RewriteProjectionSourceTraversal.P.
Module A := RewriteProjectionSourceTraversal.A.
Module V := RewriteProjectionSourceTraversal.V.
Module U := RewriteProjectionSourceTraversal.U.
Module F := RewriteProjectionSourceTraversal.F.
Module N := RewriteProjectionSourceTraversal.N.
Module B := RewriteProjectionRows.B.
Module O := RewriteProjectionRows.O.
Module K := RewriteProjectionRows.K.
Module G := RewriteProjectionRows.A.

Module RewriteProjectionAdmission.

Definition CollectionEntryShape (key : option nat) (entry : C.CollectionEntry) :=
  match key, entry with
  | None, C.CollectionValue _ | Some _, C.CollectionKeyValue _ _ => True
  | _, _ => False
  end.

Definition SchemaShape schema field :=
  match schema, field with
  | Q.SchemaChild _, C.ChildRef _
  | Q.SchemaSequence _, C.SequenceRefs _
  | Q.SchemaOptional _, C.OptionalRef _
  | Q.SchemaOptionalSequence _, C.OptionalSequenceRefs _
  | Q.SchemaOptionalToken, C.OptionalTokenText _
  | Q.SchemaToken, C.TokenText _
  | Q.SchemaBytes, C.ByteString _
  | Q.SchemaUnit, C.UnitField => True
  | Q.SchemaCollection kind key _, C.CollectionRefs actual entries =>
      actual = Q.collection_code kind /\ Forall (CollectionEntryShape key) entries
  | Q.SchemaPathMap _ _, C.PathMapRefs mode entries => C.pathmap_entries_valid mode entries
  | Q.SchemaScope scope, C.ScopeRef domain arity _ =>
      domain = O.scope_domain scope /\ O.scope_minimum_arity scope <= arity /\
      (forall maximum, O.scope_maximum_arity scope = Some maximum -> arity <= maximum)
  | Q.SchemaVariable _, C.VariableField (C.BoundVariable _ _) => True
  | Q.SchemaVariable _, C.VariableField (C.FreeVariable identity) => identity <> []
  | Q.SchemaAtom expected, C.ScalarField value => C.scalar_tag value = expected
  | Q.SchemaOpaque expected, C.OpaqueField actual _ => actual = expected
  | _, _ => False
  end.

Definition StructuralFieldAdmission schema field := SchemaShape schema field /\ E.FieldPayloadFits schema field.

Theorem structural_admission_supplies_exact_field_shape_and_payload : forall schema field,
  StructuralFieldAdmission schema field -> SchemaShape schema field /\ E.FieldPayloadFits schema field.
Proof. intros; assumption. Qed.

Lemma collection_transport_preserves_declared_entry_shape : forall resolve key sources targets,
  Forall2 (R.CollectionEntryMapped resolve) sources targets ->
  Forall (CollectionEntryShape key) sources -> Forall (CollectionEntryShape key) targets.
Proof.
  intros resolve key sources targets Hmapped. induction Hmapped; intros Hshape; inversion Hshape; subst; constructor; auto.
  inversion H; subst; destruct key; exact H2.
Qed.

Lemma pathmap_transport_preserves_the_exact_mode : forall resolve mode sources targets,
  Forall2 (R.PathMapEntryMapped resolve) sources targets ->
  C.pathmap_entries_valid mode sources -> C.pathmap_entries_valid mode targets.
Proof.
  intros resolve mode sources targets Hmapped. destruct mode.
  - intros Hempty. cbn [C.pathmap_entries_valid] in Hempty. subst sources. inversion Hmapped. reflexivity.
  - cbn [C.pathmap_entries_valid].
    induction Hmapped; intros Hshape; inversion Hshape; subst; constructor; auto.
    inversion H; subst; exact H2.
  - cbn [C.pathmap_entries_valid].
    induction Hmapped; intros Hshape; inversion Hshape; subst; constructor; auto.
    inversion H; subst; exact H2.
Qed.

Theorem reference_transport_preserves_schema_relative_field_admission : forall resolve source mapped schema,
  R.FieldReferencesMapped resolve source mapped ->
  StructuralFieldAdmission schema source -> StructuralFieldAdmission schema mapped.
Proof.
  intros resolve source mapped schema Hmapped [Hshape Hpayload]. split.
  - inversion Hmapped; subst; destruct schema; cbn [SchemaShape] in *; try contradiction; try assumption.
    + destruct Hshape as [Hkind Hentries]. split; [exact Hkind|].
      eapply collection_transport_preserves_declared_entry_shape; eauto.
    + eapply pathmap_transport_preserves_the_exact_mode; eauto.
  - apply (proj1 (E.source_reference_transport_preserves_payload_admission _ _ _ _ Hmapped)). exact Hpayload.
Qed.

Lemma value_entry_shapes_supply_existing_reference_extraction : forall entries,
  Forall (CollectionEntryShape None) entries -> exists references, P.value_references entries = Some references.
Proof.
  intros entries Hshape. induction Hshape as [|entry entries Hentry Hrest IH].
  - exists []; reflexivity.
  - destruct entry; cbn [CollectionEntryShape] in Hentry; [|contradiction].
    destruct IH as [references Hreferences]. cbn. rewrite Hreferences. eexists; reflexivity.
Qed.

Lemma pair_entry_shapes_supply_existing_pair_compilation : forall key entries base template,
  Forall (CollectionEntryShape (Some key)) entries ->
  exists nodes roots, P.compile_pair_entries base template entries = Some (nodes, roots).
Proof.
  intros key entries. induction entries as [|entry entries IH]; intros base template Hshape.
  - exists [], []; reflexivity.
  - inversion Hshape; subst. destruct entry; cbn [CollectionEntryShape] in H1; [contradiction|].
    destruct (IH (S base) template H2) as [nodes [roots Hcompiled]]. cbn. rewrite Hcompiled. do 2 eexists; reflexivity.
Qed.

Lemma set_mode_shapes_supply_existing_pathmap_extraction : forall entries,
  C.pathmap_entries_valid C.PathMapSetMode entries ->
  exists references, P.pathmap_set_references entries = Some references.
Proof.
  intros entries Hshape. induction Hshape as [|entry entries Hentry Hrest IH].
  - exists []; reflexivity.
  - destruct entry; cbn [C.pathmap_entry_matches_mode] in Hentry; [|contradiction].
    destruct IH as [references Hreferences]. cbn. rewrite Hreferences. eexists; reflexivity.
Qed.

Lemma map_mode_shapes_supply_existing_pathmap_compilation : forall entries base template,
  C.pathmap_entries_valid C.PathMapMapMode entries ->
  exists nodes roots, P.compile_pathmap_pair_entries base template entries = Some (nodes, roots).
Proof.
  induction entries as [|entry entries IH]; intros base template Hshape.
  - exists [], []; reflexivity.
  - inversion Hshape; subst. destruct entry; cbn [C.pathmap_entry_matches_mode] in H1; [contradiction|].
    destruct (IH (S base) template H2) as [nodes [roots Hcompiled]]. cbn. rewrite Hcompiled. do 2 eexists; reflexivity.
Qed.

Theorem compatible_admitted_fields_have_an_existing_compiler_result : forall position width schema observation field base,
  Q.FieldCompatible position width schema observation -> StructuralFieldAdmission schema field ->
  exists compiled, P.compile_field base (Q.observed_projection observation) field = Some compiled.
Proof.
  intros position width schema [projection templates order] field base [_ [_ [Hcompatible _]]] [Hshape Hpayload].
  cbn [Q.observed_projection Q.observed_canonicalize] in *.
  destruct schema; destruct field; cbn [SchemaShape] in Hshape; try contradiction;
    destruct projection; cbn [Q.SchemaCompatible] in Hcompatible; try contradiction;
    cbn [P.compile_field]; try solve [eexists; reflexivity].
  all: try (match goal with x : option _ |- _ => destruct x end; eexists; reflexivity).
  all: try (match goal with key : option nat |- _ => destruct key end; cbn [Q.SchemaCompatible] in Hcompatible; try contradiction).
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: subst.
  all: try rewrite Nat.eqb_refl.
  all: try solve [eexists; reflexivity].
  all: try solve [match goal with
    | H : Forall (CollectionEntryShape None) ?entries |- context [P.value_references ?entries] =>
      destruct (value_entry_shapes_supply_existing_reference_extraction entries H) as [references Hreferences];
      rewrite Hreferences; eexists; reflexivity
    | H : Forall (CollectionEntryShape (Some ?key)) ?entries |- context [P.compile_pair_entries ?base ?template ?entries] =>
      destruct (pair_entry_shapes_supply_existing_pair_compilation key entries base template H) as [nodes [roots Hcompiled]];
      rewrite Hcompiled; eexists; reflexivity
    end].
  destruct p.
  - cbn [C.pathmap_entries_valid] in Hshape. subst l. eexists; reflexivity.
  - destruct (set_mode_shapes_supply_existing_pathmap_extraction l Hshape) as [references Hreferences].
    rewrite Hreferences. eexists; reflexivity.
  - destruct (map_mode_shapes_supply_existing_pathmap_compilation l (S base) m2 Hshape) as [nodes [roots Hcompiled]].
    rewrite Hcompiled. eexists; reflexivity.
Qed.

Theorem compatible_admitted_field_rosters_have_an_existing_compiler_result :
  forall schemas observations fields position width base,
  Q.FieldsCompatible position width schemas observations ->
  Forall2 StructuralFieldAdmission schemas fields ->
  exists nodes children, P.compile_fields base (map Q.observed_projection observations) fields = Some (nodes, children).
Proof.
  intros schemas observations fields position width base Hcompatible Hadmitted.
  revert observations position base Hcompatible. induction Hadmitted; intros [|observation observations] position base Hcompatible;
    cbn [Q.FieldsCompatible] in Hcompatible; try contradiction.
  - exists [], []; reflexivity.
  - destruct Hcompatible as [Hfirst Hlater].
    destruct (compatible_admitted_fields_have_an_existing_compiler_result _ _ _ _ _ base Hfirst H) as [compiled Hcompiled].
    destruct (IHHadmitted observations (S position) (base + length (P.compiled_field_nodes compiled)) Hlater)
      as [nodes [children Hfields]].
    cbn [map P.compile_fields]. rewrite Hcompiled, Hfields. do 2 eexists; reflexivity.
Qed.

Theorem selected_admitted_nodes_have_an_existing_compiler_result :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) index declaration projection operator fields base,
  Q.SelectedProjectionRow context index declaration projection -> Q.HeaderMatches declaration operator ->
  Forall2 StructuralFieldAdmission (Q.signature_fields declaration) fields ->
  exists nodes root, P.compile_node base (Q.abstract_row projection) (C.node operator fields) = Some (nodes, root).
Proof.
  intros Grammar Bindings context index declaration projection operator fields base Hrow Hheader Hadmitted.
  pose proof (proj1 (Q.selected_rows_retain_main_identity_and_field_positions _ _ _ _ _ _ Hrow)) as Hdiscriminant.
  destruct Hheader as [_ [_ Hheader]].
  pose proof Hrow as [_ [_ [_ [_ [_ [_ [_ [_ Hfields]]]]]]]].
  destruct (compatible_admitted_field_rosters_have_an_existing_compiler_result _ _ _ _ _ base Hfields Hadmitted)
    as [nodes [children Hcompiled]].
  unfold P.compile_node. cbn [C.node_op C.node_fields]. rewrite Hdiscriminant, Hheader, Nat.eqb_refl.
  change (exists suffix root,
    match P.compile_fields base (map Q.observed_projection (Q.machine_fields projection)) fields with
    | Some (ns, cs) => Some (ns ++ [P.machine_node (P.project_main_operator (P.projection_main_template (Q.abstract_row projection)) operator) cs (P.projection_canonicalize (Q.abstract_row projection))], base + length ns)
    | None => None end = Some (suffix, root)).
  rewrite Hcompiled. do 2 eexists; reflexivity.
Qed.

Definition reference_categories schema field :=
  match schema, field with
  | Q.SchemaChild category, C.ChildRef _ => [category]
  | Q.SchemaSequence category, C.SequenceRefs references => repeat category (length references)
  | Q.SchemaCollection _ None value, C.CollectionRefs _ entries => repeat value (length entries)
  | Q.SchemaCollection _ (Some key) value, C.CollectionRefs _ entries => concat (repeat [key; value] (length entries))
  | Q.SchemaPathMap key _, C.PathMapRefs C.PathMapSetMode entries => repeat key (length entries)
  | Q.SchemaPathMap key value, C.PathMapRefs C.PathMapMapMode entries => concat (repeat [key; value] (length entries))
  | Q.SchemaOptional category, C.OptionalRef (Some _) => [category]
  | Q.SchemaOptionalSequence category, C.OptionalSequenceRefs (Some references) => repeat category (length references)
  | Q.SchemaScope scope, C.ScopeRef _ _ _ => [O.scope_body_category scope]
  | _, _ => []
  end.

Definition TypedReference {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    (sources : list Q.SourceNode) index category reference :=
  reference < index /\
  exists source declaration,
    nth_error sources reference = Some source /\
    nth_error (Q.context_signature context) (fst source) = Some declaration /\
    Q.signature_operator_id declaration = fst source /\
    Q.HeaderMatches declaration (C.node_op (snd source)) /\
    G.layout_category (Q.signature_layout declaration) = category.

Definition FieldReferencesTyped {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    sources index schema field :=
  Forall2 (TypedReference context sources index) (reference_categories schema field) (C.field_refs field).

Definition FieldAdmission {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    sources index schema field :=
  StructuralFieldAdmission schema field /\ FieldReferencesTyped context sources index schema field.

Theorem typed_field_references_are_exact_ordered_backward_references :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources index schema field,
  FieldReferencesTyped context sources index schema field ->
  Forall (fun reference => reference < index) (C.field_refs field).
Proof.
  intros Grammar Bindings context sources index schema field Htyped.
  induction Htyped; constructor; [exact (proj1 H)|exact IHHtyped].
Qed.

Theorem typed_reference_uses_its_actual_target_and_declared_category :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources index category reference,
  TypedReference context sources index category reference ->
  exists source declaration,
    reference < index /\ nth_error sources reference = Some source /\
    nth_error (Q.context_signature context) (fst source) = Some declaration /\
    Q.signature_operator_id declaration = fst source /\
    Q.HeaderMatches declaration (C.node_op (snd source)) /\
    C.core_category (C.node_op (snd source)) = category.
Proof.
  intros Grammar Bindings context sources index category reference [Hbefore [source [declaration [Hsource [Hdeclaration [Hid [Hheader Hcategory]]]]]]].
  exists source, declaration. repeat split; try assumption; try (exact (proj1 Hheader)); try (exact (proj1 (proj2 Hheader))); try (exact (proj2 (proj2 Hheader))).
  rewrite <- (proj1 Hheader). exact Hcategory.
Qed.

Theorem admitted_fields_transport_into_the_matching_existing_root_prefix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources index schemas fields roots,
  Forall2 (FieldAdmission context sources index) schemas fields -> length roots = index ->
  exists mapped,
    Forall2 (R.FieldReferencesMapped (R.SourceRoots roots)) fields mapped /\
    Forall2 StructuralFieldAdmission schemas mapped.
Proof.
  intros Grammar Bindings context sources index schemas fields roots Hadmitted Hcount.
  induction Hadmitted as [|schema field schemas fields Hfield Hrest IH].
  - exists []; split; constructor.
  - destruct Hfield as [Hstructural Htyped].
    pose proof (typed_field_references_are_exact_ordered_backward_references _ _ _ _ _ _ _ Htyped) as Hbackward.
    rewrite <- Hcount in Hbackward.
    destruct (R.backward_references_have_a_transport_at_the_matching_prefix _ _ Hbackward) as [mapped Hmapped].
    destruct IH as [later [Hlater Hlater_admitted]]. exists (mapped :: later). split.
    + constructor; assumption.
    + constructor; [eapply reference_transport_preserves_schema_relative_field_admission; eauto|exact Hlater_admitted].
Qed.

Definition SourceAdmission {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    sources index (source : Q.SourceNode) :=
  exists declaration tokens segments,
    nth_error (Q.context_signature context) (fst source) = Some declaration /\
    Q.signature_operator_id declaration = fst source /\
    Q.HeaderMatches declaration (C.node_op (snd source)) /\
    Forall2 (FieldAdmission context sources index) (Q.signature_fields declaration) (C.node_fields (snd source)) /\
    E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments.

Definition ArenaAdmission {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings) sources :=
  forall index source, nth_error sources index = Some source -> SourceAdmission context sources index source.

Lemma checked_signature_lookup_supplies_the_actual_projection_row :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) index declaration,
  Q.RowsChecked context -> nth_error (Q.context_signature context) index = Some declaration ->
  exists projection, Q.SelectedProjectionRow context index declaration projection.
Proof.
  intros Grammar Bindings context index declaration Hrows Hdeclaration.
  destruct (Q.checked_rosters_supply_the_exact_row_at_each_position _ _ _ _ _ Hrows Hdeclaration)
    as [projection [Hprojection [Hid [Hmachine Hcompatible]]]].
  exists projection. split; [exact Hdeclaration|]. split; [exact Hprojection|]. cbn in *. auto.
Qed.

Theorem source_admission_supplies_existing_local_payload_readiness :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources index source,
  Q.RowsChecked context -> SourceAdmission context sources index source -> A.LocalPayloadReady context source.
Proof.
  intros Grammar Bindings context sources index source Hrows
    [declaration [tokens [segments [Hdeclaration [Hid [Hheader [Hfields Hpayload]]]]]]].
  destruct (checked_signature_lookup_supplies_the_actual_projection_row _ _ _ _ _ Hrows Hdeclaration) as [projection Hrow].
  exists declaration, projection, tokens, segments. split; [exact Hrow|]. split; [|exact Hpayload].
  induction Hfields; constructor; [exact (proj2 (proj1 H))|exact IHHfields].
Qed.

Theorem independent_source_admission_constructs_the_existing_projection_prefix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources,
  Q.RowsChecked context -> ArenaAdmission context sources ->
  exists emitted roots, Q.SelectedProjectionPrefix context sources emitted roots.
Proof.
  intros Grammar Bindings context sources Hrows Hadmitted.
  assert (Hprefixes : forall count, count <= length sources ->
    exists emitted roots, Q.SelectedProjectionPrefix context (firstn count sources) emitted roots).
  { induction count as [|count IH]; intros Hcount.
    - exists [], []. exists []. split; constructor.
    - destruct (IH ltac:(lia)) as [emitted [roots Hprefix]].
      destruct (E.bounded_positions_select_existing_nodes Q.SourceNode sources count ltac:(lia)) as [source Hsource].
      destruct (Hadmitted count source Hsource) as [declaration [tokens [segments [Hdeclaration [Hid [Hheader [Hfields Hpayload]]]]]]].
      destruct (checked_signature_lookup_supplies_the_actual_projection_row _ _ _ _ _ Hrows Hdeclaration) as [projection Hrow].
      assert (Hroot_count : length roots = count).
      { rewrite (Q.selected_prefix_retains_one_root_per_actual_source_node _ _ _ _ _ _ Hprefix).
        rewrite firstn_length, Nat.min_l by lia. reflexivity. }
      destruct (admitted_fields_transport_into_the_matching_existing_root_prefix _ _ _ _ _ _ _ _ Hfields Hroot_count)
        as [mapped [Hmapping Hmapped_fields]].
      destruct (selected_admitted_nodes_have_an_existing_compiler_result _ _ _ _ _ _ _ _ (length emitted) Hrow Hheader Hmapped_fields)
        as [suffix [root Hcompiled]].
      exists (emitted ++ suffix), (roots ++ [root]).
      rewrite (A.a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hsource).
      destruct Hprefix as [projected [Hselected Hprefix]].
      exists (projected ++ [(Q.abstract_row projection, snd source)]). split.
      + apply Forall2_app; [exact Hselected|]. constructor; [|constructor].
        exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|reflexivity].
      + eapply R.projection_prefix_next; eassumption. }
  destruct (Hprefixes (length sources) ltac:(lia)) as [emitted [roots Hprefix]].
  rewrite firstn_all in Hprefix. exists emitted, roots. exact Hprefix.
Qed.

Theorem independent_source_admission_constructs_the_existing_concrete_arena :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources,
  Q.RowsChecked context -> ArenaAdmission context sources ->
  exists emitted roots chunks concrete, A.ArenaMaterialization context sources emitted roots chunks concrete.
Proof.
  intros Grammar Bindings context sources Hrows Hadmitted.
  destruct (independent_source_admission_constructs_the_existing_projection_prefix _ _ _ _ Hrows Hadmitted)
    as [emitted [roots Hprefix]].
  assert (Hpayload : Forall (A.LocalPayloadReady context) sources).
  { apply Forall_forall. intros source Hin. apply In_nth_error in Hin as [index Hsource].
    eapply source_admission_supplies_existing_local_payload_readiness; [exact Hrows|exact (Hadmitted index source Hsource)]. }
  destruct (A.every_existing_selected_arena_has_a_concrete_materialization _ _ _ _ _ _ Hprefix Hpayload)
    as [chunks [concrete Harena]].
  exists emitted, roots, chunks, concrete. exact Harena.
Qed.

Theorem independent_admission_supplies_the_existing_successful_publication :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources,
  Q.RowsChecked context -> ArenaAdmission context sources ->
  exists emitted roots chunks concrete,
    A.ArenaMaterialization context sources emitted roots chunks concrete /\
    forall labels limits allocations allocate requested allocate_final,
    V.SourceLabelsCover context labels -> V.ArenaBounds limits concrete ->
    T.SourceReadiness context labels sources emitted roots chunks concrete limits allocations allocate ->
    allocate N.SourceRoots (length sources) = true ->
    Forall (fun source => source < length sources) requested -> allocate_final (length requested) = true ->
    exists calls after resolved,
      T.ProjectionObserved context labels sources emitted roots chunks concrete limits allocations
        allocate requested allocate_final (Some roots) calls (F.FieldCompleted after)
        (Some (V.ForestPublished concrete resolved)) /\
      U.emitted_nodes after = concrete /\ U.used_children after = U.arena_child_count concrete /\
      U.used_payload_bytes after = U.arena_payload_bytes concrete /\
      RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved /\
      length requested = length resolved /\
      T.AllSourceAppendStorage context labels sources emitted roots chunks concrete limits allocations allocate.
Proof.
  intros Grammar Bindings context sources Hrows Hadmitted.
  destruct (independent_source_admission_constructs_the_existing_concrete_arena _ _ _ _ Hrows Hadmitted)
    as [emitted [roots [chunks [concrete Harena]]]].
  exists emitted, roots, chunks, concrete. split; [exact Harena|].
  intros labels limits allocations allocate requested allocate_final Hlabels Hbounds Hready Hsource_storage Hrequested Hfinal_storage.
  destruct (T.actual_source_readiness_publishes_the_complete_existing_forest
    context labels sources emitted roots chunks concrete limits allocations allocate requested allocate_final
    Harena Hlabels Hbounds Hready Hsource_storage Hrequested Hfinal_storage)
    as (calls & after & resolved & Hobserved & Hprefix & Hnodes & Hchildren & Hbytes & Hresolved & Hlength & Hstorage).
  exists calls, after, resolved. exact (conj Hobserved (conj Hnodes (conj Hchildren (conj Hbytes (conj Hresolved (conj Hlength Hstorage)))))).
Qed.

Theorem declared_scope_bounds_retain_empty_and_multiple_slot_frames : forall body,
  StructuralFieldAdmission (Q.SchemaScope (O.scope_schema 0 0 0 (Some 2))) (C.ScopeRef 0 0 body) /\
  StructuralFieldAdmission (Q.SchemaScope (O.scope_schema 0 0 0 (Some 2))) (C.ScopeRef 0 2 body).
Proof.
  intros. split; split.
  - split; [reflexivity|]. split; [reflexivity|]. intros maximum Hmaximum. injection Hmaximum as <-. lia.
  - unfold E.FieldPayloadFits, B.U32Fits, B.WordFits. vm_compute. reflexivity.
  - split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. injection Hmaximum as <-. lia.
  - unfold E.FieldPayloadFits, B.U32Fits, B.WordFits. vm_compute. reflexivity.
Qed.

Theorem declared_scope_minimum_and_maximum_are_both_required : forall scope domain arity body,
  StructuralFieldAdmission (Q.SchemaScope scope) (C.ScopeRef domain arity body) ->
  domain = O.scope_domain scope /\ O.scope_minimum_arity scope <= arity /\
  forall maximum, O.scope_maximum_arity scope = Some maximum -> arity <= maximum.
Proof. intros scope domain arity body [Hshape Hfits]. exact Hshape. Qed.

Example a_backward_reference_with_the_wrong_category_is_not_admitted :
  ~ TypedReference Q.example_context [(0, R.example_variable_source); (1, R.example_scope_source)] 1 1 0.
Proof.
  intros [Hbefore [source [declaration [Hsource [Hdeclaration [Hid [Hheader Hcategory]]]]]]].
  cbn in Hsource. injection Hsource as <-. cbn in Hdeclaration. injection Hdeclaration as <-.
  discriminate Hcategory.
Qed.

Example a_backward_reference_with_the_actual_category_is_admitted :
  TypedReference Q.example_context [(0, R.example_variable_source); (1, R.example_scope_source)] 1 0 0.
Proof.
  split; [lia|]. exists (0, R.example_variable_source), Q.example_variable_declaration.
  repeat split; reflexivity.
Qed.

Theorem mixed_collection_entry_shapes_are_not_admitted : forall kind key value first second third,
  ~ StructuralFieldAdmission (Q.SchemaCollection kind None value)
      (C.CollectionRefs (Q.collection_code kind) [C.CollectionValue first; C.CollectionKeyValue second third]) /\
  ~ StructuralFieldAdmission (Q.SchemaCollection kind (Some key) value)
      (C.CollectionRefs (Q.collection_code kind) [C.CollectionKeyValue first second; C.CollectionValue third]).
Proof.
  intros. split; intros [[Hkind Hentries] Hpayload];
    rewrite Forall_forall in Hentries;
    exact (Hentries _ (or_intror (or_introl eq_refl))).
Qed.

Example exact_empty_bytes_are_admitted_and_projected_without_losing_the_field :
  StructuralFieldAdmission Q.SchemaBytes (C.ByteString []) /\
  forall base template,
    P.compile_field base (P.ProjectBytes template) (C.ByteString []) =
      Some (P.compiled_field [P.leaf (P.instantiate template [])] [base]).
Proof. split; [split; [exact I|constructor]|intros; reflexivity]. Qed.

Theorem empty_free_variable_identity_is_not_structurally_admitted : forall category,
  ~ StructuralFieldAdmission (Q.SchemaVariable category) (C.VariableField (C.FreeVariable [])).
Proof. intros category [Hshape _]. apply Hshape. reflexivity. Qed.

Example the_existing_variable_scope_sources_have_independent_admission :
  ArenaAdmission Q.example_context [(0, R.example_variable_source); (1, R.example_scope_source)].
Proof.
  intros [|[|index]] source Hsource; cbn in Hsource; try (destruct index; discriminate); injection Hsource as <-.
  - exists Q.example_variable_declaration, [], [].
    split; [reflexivity|]. split; [reflexivity|]. split; [repeat split; reflexivity|]. split; [|constructor].
    constructor; [|constructor]. split.
    + split; [exact I|]. unfold E.FieldPayloadFits, B.VariableFits, B.U32Fits, B.WordFits. split; vm_compute; reflexivity.
    + constructor.
  - exists Q.example_scope_declaration, [], [].
    split; [reflexivity|]. split; [reflexivity|]. split; [repeat split; reflexivity|]. split; [|constructor].
    constructor; [|constructor]. split.
    + split.
      * split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. discriminate Hmaximum.
      * unfold E.FieldPayloadFits, B.U32Fits, B.WordFits. vm_compute. reflexivity.
    + constructor; [exact a_backward_reference_with_the_actual_category_is_admitted|constructor].
Qed.

Example the_existing_variable_scope_arena_is_constructed_from_admission :
  exists emitted roots chunks concrete,
    A.ArenaMaterialization Q.example_context [(0, R.example_variable_source); (1, R.example_scope_source)]
      emitted roots chunks concrete.
Proof.
  apply independent_source_admission_constructs_the_existing_concrete_arena.
  - exact (proj1 Q.variable_and_scope_rows_have_constructive_checked_selection).
  - exact the_existing_variable_scope_sources_have_independent_admission.
Qed.

End RewriteProjectionAdmission.
