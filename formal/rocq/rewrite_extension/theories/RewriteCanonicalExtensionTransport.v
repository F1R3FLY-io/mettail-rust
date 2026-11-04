From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import RewriteDdlGrammarExtension RewriteContextWireProjection
  RewriteRuleContextBoundary RewriteEvidence RewriteScopedFamilyEvidence.
From RuntimeGrammar Require Import CanonicalValueLiteral.
Import ListNotations.
Module G := NamedRewriteGraphs.NamedRewriteGraphs.
Module Ddl := RewriteDdlGrammarExtension.RewriteDdlGrammarExtension.
Module Syntax := RewriteFamilyContext.RewriteFamilyContext.
Module Wire := RewriteContextWireProjection.
Module P10 := RewriteRuleContextBoundary.RewriteRuleContextBoundary.
Module T := TypedRewriteContext.TypedRewriteContext.
Module O := RewriteRuleContextBoundary.O.
Module F := RewriteRuleContextBoundary.F.
Module E := RewriteEvidence.RewriteEvidence.
Module S := RewriteEvidence.S.
Module CV := CanonicalValueLiteral.
Module P12 := RewriteScopedFamilyEvidence.RewriteScopedFamilyEvidence.
Module Boundary := RewriteScopedFamilyEvidence.Boundary.
Module Prem := RewriteScopedFamilyEvidence.Prem.
Module Extract := RewriteScopedFamilyEvidence.Extract.

Module RewriteCanonicalExtensionTransport.

Definition one_field tag child := G.StructuralType tag [] (G.MoreFields child G.NoFields).
Definition two_fields tag first second :=
  G.StructuralType tag [] (G.MoreFields first (G.MoreFields second G.NoFields)).

Fixpoint common_type ast :=
  match ast with
  | Ddl.Category name => G.NamedType name
  | Ddl.Arrow domain codomain => two_fields 0 (common_type domain) (common_type codomain)
  | Ddl.Multi element => one_field 1 (common_type element)
  | Ddl.HashBag element => one_field 2 (common_type element)
  | Ddl.SetType element => one_field 3 (common_type element)
  | Ddl.ListType element => one_field 4 (common_type element)
  | Ddl.RewriteType endpoint => G.GraphAlias (common_type endpoint)
  | Ddl.MapType key value => two_fields 5 (common_type key) (common_type value)
  | Ddl.PathMapType key value => two_fields 6 (common_type key) (common_type value)
  end.

Definition TypeTransportAt ordinary graphs wire ast normalized :=
  Wire.decode_wire wire = Ddl.type_observation ast /\
  G.normalize_registered_value_type ordinary graphs (common_type ast) = Some normalized.

Theorem complete_canonical_type_transport_uses_the_same_common_expansion :
  forall ordinary graphs ast normalized,
  TypeTransportAt ordinary graphs (Wire.select_wire (Ddl.type_observation ast)) ast normalized <->
  (exists root, G.RegistryMeaning ordinary graphs root) /\
  G.TypeExpansion ordinary graphs (common_type ast) normalized.
Proof.
  intros. unfold TypeTransportAt. rewrite Wire.selected_context_wire_decodes_to_the_original_type.
  rewrite G.registered_value_normalization_requires_the_complete_registry. tauto.
Qed.

Theorem one_canonical_type_observation_determines_one_complete_common_type :
  forall wire first second,
  Wire.decode_wire wire = Ddl.type_observation first ->
  Wire.decode_wire wire = Ddl.type_observation second ->
  common_type first = common_type second.
Proof.
  intros wire first second Hfirst Hsecond.
  assert (first = second) by (apply Ddl.complete_type_observations_are_injective; congruence).
  now subst second.
Qed.

Theorem invalid_graph_admission_cannot_publish_a_transported_type :
  forall ordinary graphs wire ast normalized,
  G.admit_registry ordinary graphs = None ->
  ~ TypeTransportAt ordinary graphs wire ast normalized.
Proof.
  intros ordinary graphs wire ast normalized Hbad [_ Htype].
  rewrite G.invalid_composed_registry_publishes_no_normalized_type in Htype by exact Hbad.
  discriminate.
Qed.

Definition nested_control_type := Ddl.Arrow (Ddl.RewriteType (Ddl.Category 10))
  (Ddl.MapType (Ddl.Category 11) (Ddl.RewriteType (Ddl.RewriteType (Ddl.Category 10)))).
Definition control_graphs := [G.declaration 20 10; G.declaration 30 20].

Example nested_arrow_map_aliases_keep_their_ordered_children :
  TypeTransportAt [10; 11] control_graphs
    (Wire.select_wire (Ddl.type_observation nested_control_type)) nested_control_type
    (two_fields 0 (G.NamedType 20) (two_fields 5 (G.NamedType 11) (G.NamedType 30))).
Proof. split; reflexivity. Qed.

Example same_endpoint_graphs_do_not_make_an_alias_unambiguous :
  G.admit_registry [10; 11] [G.declaration 20 10; G.declaration 40 10] = Some (Some 10) /\
  ~ TypeTransportAt [10; 11] [G.declaration 20 10; G.declaration 40 10]
    (Wire.select_wire (Ddl.type_observation nested_control_type)) nested_control_type
    (two_fields 0 (G.NamedType 20) (two_fields 5 (G.NamedType 11) (G.NamedType 30))).
Proof. split; [reflexivity|]. intros [_ H]. discriminate H. Qed.

Example unknown_canonical_unary_tags_cannot_supply_a_type_observation :
  forall ast,
  Wire.decode_wire (Wire.WireUnary (Wire.CanonicalUnary 9) (Wire.WireText 10)) <>
    Ddl.type_observation ast.
Proof. destruct ast; discriminate. Qed.

Definition raw_list values := fold_right CV.VListCons CV.VListNil values.
Definition raw_map fields := fold_right (fun field rest => CV.VMapCons (fst field) (snd field) rest) CV.VMapNil fields.
Definition key_name := [110; 97; 109; 101].
Definition key_endpoint := [101; 110; 100; 112; 111; 105; 110; 116].
Definition key_graph := [103; 114; 97; 112; 104].
Definition key_context := [99; 111; 110; 116; 101; 120; 116].
Definition key_premises := [112; 114; 101; 109; 105; 115; 101; 115].
Definition key_left := [108; 101; 102; 116].
Definition key_right := [114; 105; 103; 104; 116].
Definition same_key left right := if list_eq_dec Nat.eq_dec left right then true else false.
Definition field_value key (fields : list (list nat * CV.Value)) :=
  option_map snd (find (fun field => same_key key (fst field)) fields).

Local Lemma raw_map_observation_is_injective : forall left right,
  raw_map left = raw_map right -> left = right.
Proof.
  induction left as [|[key value] rest IH]; intros [|[other_key other_value] other] H;
    cbn in H; try discriminate; [reflexivity|].
  inversion H; subst. f_equal. now apply IH.
Qed.

Section CanonicalRecords.
Variable intern_name : list nat -> option nat.

Definition GraphRecordAt raw declaration := exists name endpoint,
  raw = raw_map [(key_endpoint, CV.VString endpoint); (key_name, CV.VString name)] /\
  intern_name name = Some (G.graph_name declaration) /\
  intern_name endpoint = Some (G.endpoint_name declaration).

Definition GraphMetadataAt (member : option CV.Value) declarations :=
  match member with
  | None => declarations = []
  | Some raw => exists records, raw = raw_list records /\ Forall2 GraphRecordAt records declarations
  end.

Theorem a_graph_record_retains_one_exact_name_and_endpoint : forall raw first second,
  GraphRecordAt raw first -> GraphRecordAt raw second -> first = second.
Proof.
  intros raw [name endpoint] [other_name other_endpoint]
    [name_bytes [endpoint_bytes [Hraw [Hname Hend]]]]
    [other_name_bytes [other_endpoint_bytes [Hother [Hother_name Hother_end]]]].
  cbn in *. rewrite Hraw in Hother. inversion Hother; subst. congruence.
Qed.

Theorem graph_roster_positions_keep_their_actual_source_record :
  forall records declarations position raw declaration,
  Forall2 GraphRecordAt records declarations ->
  nth_error records position = Some raw -> nth_error declarations position = Some declaration ->
  GraphRecordAt raw declaration.
Proof.
  intros records declarations position raw declaration Hrows. revert position.
  induction Hrows; intros [|position] Hraw Hdeclaration; cbn in *; try discriminate.
  - inversion Hraw; inversion Hdeclaration; subst. exact H.
  - eapply IHHrows; eassumption.
Qed.

Definition RuleGraphAt raw graph := exists fields,
  raw = raw_map fields /\ NoDup (map fst fields) /\
  Forall (fun field => In (fst field)
    [key_name; key_context; key_premises; key_left; key_right; key_graph]) fields /\
  match field_value key_graph fields, graph with
  | None, None => True
  | Some (CV.VString name), Some selected => intern_name name = Some selected
  | _, _ => False
  end.

Theorem an_absent_graph_member_does_not_assign_a_rule_to_a_declared_graph :
  forall fields selected,
  field_value key_graph fields = None ->
  ~ RuleGraphAt (raw_map fields) (Some selected).
Proof.
  intros fields selected Habsent [observed [Hraw [_ [_ Hselected]]]].
  apply raw_map_observation_is_injective in Hraw.
  subst observed. now rewrite Habsent in Hselected.
Qed.

Theorem a_raw_rule_has_one_graph_selection : forall raw first second,
  RuleGraphAt raw first -> RuleGraphAt raw second -> first = second.
Proof.
  intros raw first second [fields [Hraw [_ [_ Hfirst]]]] [observed [Hother [_ [_ Hsecond]]]].
  rewrite Hraw in Hother. apply raw_map_observation_is_injective in Hother. subst observed.
  destruct (field_value key_graph fields) as [value|].
  - destruct value; destruct first, second; cbn in *; try contradiction; congruence.
  - destruct first, second; cbn in *; try contradiction; reflexivity.
Qed.

End CanonicalRecords.

Definition derived_registration theory program_index constructor graph program :=
  E.registration constructor (S.source_owner theory) graph program_index program (S.variables (S.rule_arena program)).
Definition derived_headers theory (rows : list (nat * E.Registration)) :=
  E.header_assignments (S.source_owner theory)
    (map (fun row => (E.registration_rule (snd row), E.registration_graph (snd row))) rows).
Definition derived_registrations (rows : list (nat * E.Registration)) := map snd rows.

Section CompiledRules.
Context {Source : Type}.
Variable source : Source.
Variable theory : S.SourceTheory.
Variable intern_name : Source -> list nat -> option nat.
Variable original_rules : Source -> list CV.Value.
Variable compiled_rule : Source -> nat -> CV.Value -> option (nat * S.SourceRule).
Variable evidence_constructor : Source -> nat -> option nat.

Inductive CompiledRulesFrom : nat -> list CV.Value -> list (nat * E.Registration) -> Prop :=
| rules_empty : forall position, CompiledRulesFrom position [] []
| rules_unnamed : forall position raw rest rows,
    RuleGraphAt (intern_name source) raw None ->
    CompiledRulesFrom (S position) rest rows ->
    CompiledRulesFrom position (raw :: rest) rows
| rules_named : forall position raw rest rows graph program_index program constructor,
    RuleGraphAt (intern_name source) raw (Some graph) ->
    compiled_rule source position raw = Some (program_index, program) ->
    nth_error (S.source_rewrites theory) program_index = Some program ->
    evidence_constructor source position = Some constructor ->
    CompiledRulesFrom (S position) rest rows ->
    CompiledRulesFrom position (raw :: rest)
      ((position, derived_registration theory program_index constructor graph program) :: rows).

Definition CompiledRulesAt rows := CompiledRulesFrom 0 (original_rules source) rows.

Theorem derived_metadata_retains_the_actual_rule_program_owner_and_complete_telescope :
  forall position raws rows source_position row,
  CompiledRulesFrom position raws rows -> In (source_position, row) rows ->
  (exists raw, compiled_rule source source_position raw =
    Some (E.registration_rule row, E.registration_program row)) /\
  nth_error (S.source_rewrites theory) (E.registration_rule row) = Some (E.registration_program row) /\
  evidence_constructor source source_position = Some (E.registration_constructor row) /\
  E.registration_owner row = S.source_owner theory /\
  E.registration_parameters row = S.variables (S.rule_arena (E.registration_program row)).
Proof.
  intros position raws rows source_position row Hrows. induction Hrows; intros Hin.
  - contradiction.
  - now apply IHHrows.
  - destruct Hin as [Heq|Hin]; [inversion Heq; subst; cbn; eauto 8|now apply IHHrows].
Qed.

Theorem named_metadata_occurs_at_its_actual_canonical_rule_position :
  forall position raws rows source_position row,
  CompiledRulesFrom position raws rows -> In (source_position, row) rows ->
  exists relative raw,
    source_position = position + relative /\ nth_error raws relative = Some raw /\
    RuleGraphAt (intern_name source) raw (Some (E.registration_graph row)) /\
    compiled_rule source source_position raw = Some (E.registration_rule row, E.registration_program row).
Proof.
  intros position raws rows source_position row Hrows. induction Hrows; intros Hin.
  - contradiction.
  - destruct (IHHrows Hin) as [relative [found [Hposition [Hraw Hgraph]]]].
    exists (S relative), found. split; [rewrite Nat.add_succ_r; exact Hposition|]. auto.
  - destruct Hin as [Heq|Hin].
    + inversion Heq; subst. exists 0, raw. split; [now rewrite Nat.add_0_r|]. auto.
    + destruct (IHHrows Hin) as [relative [found [Hposition [Hraw Hgraph]]]].
      exists (S relative), found. split; [rewrite Nat.add_succ_r; exact Hposition|]. auto.
Qed.

Theorem every_named_raw_rule_contributes_its_registration :
  forall position raws rows relative raw graph,
  CompiledRulesFrom position raws rows ->
  nth_error raws relative = Some raw -> RuleGraphAt (intern_name source) raw (Some graph) ->
  exists row, In (position + relative, row) rows /\ E.registration_graph row = graph.
Proof.
  intros position raws rows relative raw graph Hrows. revert relative raw graph.
  induction Hrows; intros [|relative] selected selected_graph Hraw Hgraph; cbn in Hraw; try discriminate.
  - inversion Hraw; subst. pose proof (a_raw_rule_has_one_graph_selection _ _ _ _ H Hgraph). discriminate.
  - rewrite Nat.add_succ_r. apply IHHrows with selected; assumption.
  - inversion Hraw; subst. pose proof (a_raw_rule_has_one_graph_selection _ _ _ _ H Hgraph) as Heq.
    inversion Heq; subst. exists (derived_registration theory program_index constructor selected_graph program).
    rewrite Nat.add_0_r. cbn. auto.
  - destruct (IHHrows _ _ _ Hraw Hgraph) as [row [Hin Heq]].
    exists row. rewrite Nat.add_succ_r. cbn. auto.
Qed.

Definition ProgramEndpointsAt graphs row := exists graph left right,
  G.lookup (E.registration_graph row) graphs = Some graph /\
  nth_error (S.terms (S.rule_arena (E.registration_program row)))
    (S.rule_left (E.registration_program row)) = Some left /\
  nth_error (S.terms (S.rule_arena (E.registration_program row)))
    (S.rule_right (E.registration_program row)) = Some right /\
  S.node_sort left = G.endpoint_name graph /\ S.node_sort right = G.endpoint_name graph.

Definition MetadataChecks ordinary graphs ordinary_constructors (rows : list (nat * E.Registration)) :=
  (exists root, G.admit_registry ordinary graphs = Some root) /\
  NoDup (map (fun entry => E.registration_rule (snd entry)) rows) /\
  NoDup (map (fun entry => E.registration_constructor (snd entry)) rows) /\
  Forall (fun entry => ~ In (E.registration_constructor (snd entry)) ordinary_constructors /\
    ProgramEndpointsAt graphs (snd entry)) rows.

Theorem source_derived_rows_satisfy_the_existing_registration_table :
  forall ordinary graphs ordinary_constructors rows,
  CompiledRulesAt rows -> MetadataChecks ordinary graphs ordinary_constructors rows ->
  E.RegistrationTableMatchesSource theory (derived_headers theory rows)
    ordinary graphs ordinary_constructors (derived_registrations rows).
Proof.
  intros ordinary graphs ordinary_constructors rows Hrows [Hregistry [Hindices [Hconstructors Hchecks]]].
  assert (Hregistrations : forall position row, In (position, row) rows ->
    E.RegistrationMatchesSource theory graphs ordinary_constructors row).
  { intros position row Hin.
    destruct (derived_metadata_retains_the_actual_rule_program_owner_and_complete_telescope
      _ _ _ _ _ Hrows Hin) as [_ [Hprogram [_ [Howner Hparameters]]]].
    rewrite Forall_forall in Hchecks. specialize (Hchecks _ Hin). cbn in Hchecks.
    destruct Hchecks as [Hseparate Hendpoints].
    unfold E.RegistrationMatchesSource. auto. }
  unfold E.RegistrationTableMatchesSource. split.
  - unfold E.HeaderAssignmentsMatchSource, derived_headers. cbn. split; [reflexivity|].
    split; [now rewrite map_map|]. rewrite Forall_map, Forall_forall.
    intros [position row] Hin. cbn.
    destruct (Hregistrations _ _ Hin) as [_ [_ [Hprogram [_ [graph [left [right Hendpoints]]]]]]].
    exists (E.registration_program row), graph, left, right. auto.
  - split; [exact Hregistry|]. split.
    + unfold derived_registrations. now rewrite map_map.
    + unfold derived_registrations. rewrite Forall_map, Forall_forall.
      intros [position row] Hin. cbn. split; [eapply Hregistrations; exact Hin|].
      unfold derived_headers. cbn. apply in_map_iff. exists (position, row). auto.
Qed.

Theorem a_changed_owner_or_parameter_roster_cannot_be_derived_from_the_named_rule :
  forall rows position row,
  CompiledRulesAt rows -> In (position, row) rows ->
  E.registration_owner row <> S.source_owner theory \/
  E.registration_parameters row <> S.variables (S.rule_arena (E.registration_program row)) -> False.
Proof.
  intros rows position row Hrows Hin Hchanged.
  destruct (derived_metadata_retains_the_actual_rule_program_owner_and_complete_telescope
    _ _ _ _ _ Hrows Hin) as [_ [_ [_ [Howner Hparameters]]]]. tauto.
Qed.

End CompiledRules.

Section ContextTransport.
Context {Source Declaration ObjectDeclaration Call Origin Use : Type}.
Variable original_declarations declarations : Source -> list Declaration.
Variable declaration_name declaration_identity : Declaration -> nat.
Variable declaration_sort : Source -> Declaration -> S.Core.SortId.
Variable declaration_role : Source -> Declaration -> T.BindingRole.
Variable declaration_variable_role : Source -> Declaration -> S.Core.VariableRole.
Variable lexical_declarations : Source -> list ObjectDeclaration.
Variable object_binding : Source -> ObjectDeclaration -> F.Binding.
Variable declaration_frames : Source -> Declaration -> list O.Frame.
Variable source_rule_index : Source -> nat.
Variable raw_context : Source -> list CV.Value.
Variable name_bytes : Declaration -> list nat.
Variable raw_type : Declaration -> CV.Value.
Variable intern_name : Source -> list nat -> option nat.
Variable type_observation : Source -> CV.Value -> option Wire.WireValue.
Variable type_sort : Source -> G.TypeTree -> option nat.
Variable ordinary_sorts : Source -> list nat.
Variable graph_declarations : Source -> list G.Declaration.
Variable source_origin : Source -> Declaration -> Origin.
Variable source_uses : Source -> Declaration -> list Use.
Variable plan_graph : Source -> nat -> option nat.
Variable call_source : Call -> Source.
Variable call_rule call_position : Call -> nat.
Variable call_type : Call -> CV.Value.
Variable call_origin : Call -> Origin.
Variable call_uses : Call -> list Use.
Variable call_result : Call -> option (T.BindingRole * option nat).
Variable context_reference : Source -> S.RuleReference.
Variable context_program : Source -> S.SourceRule.

Definition RowAt := @P10.CompiledDeclarationAt Source Declaration ObjectDeclaration
  declarations declaration_name declaration_identity declaration_sort declaration_role declaration_variable_role
  lexical_declarations object_binding declaration_frames.

Record ContextTransportAt source arena source_position compiled_position declaration row call wire ast normalized : Prop := {
  context_original_declaration : nth_error (original_declarations source) source_position = Some declaration;
  context_compiled_row : RowAt source arena compiled_position declaration row;
  context_raw_entry : nth_error (raw_context source) source_position = Some
    (raw_list [CV.VString [116; 121; 112; 101; 100]; CV.VString (name_bytes declaration); raw_type declaration]);
  context_name : intern_name source (name_bytes declaration) = Some (declaration_name declaration);
  context_type_wire : type_observation source (raw_type declaration) = Some wire;
  context_type_transport : TypeTransportAt (ordinary_sorts source) (graph_declarations source) wire ast normalized;
  context_type_sort : type_sort source normalized = Some (declaration_sort source declaration);
  context_ordinary : declaration_role source declaration = T.OrdinaryValue;
  context_no_family : plan_graph source source_position = None;
  context_call_source : call_source call = source;
  context_call_rule : call_rule call = source_rule_index source;
  context_call_position : call_position call = source_position;
  context_call_type : call_type call = raw_type declaration;
  context_call_origin : call_origin call = source_origin source declaration;
  context_call_uses : call_uses call = source_uses source declaration;
  context_call_result : call_result call = Some (T.OrdinaryValue, None)
}.

Theorem canonical_context_transport_retains_the_same_role_call_and_declaration_snapshot :
  forall source arena source_position compiled_position declaration row call wire ast normalized,
  ContextTransportAt source arena source_position compiled_position declaration row call wire ast normalized ->
  nth_error (original_declarations source) source_position = Some declaration /\
  nth_error (declarations source) compiled_position = Some declaration /\
  P10.row_slot row = compiled_position /\
  T.entry_sort (P10.row_context row) = declaration_sort source declaration /\
  call_position call = source_position /\ call_type call = raw_type declaration /\
  call_origin call = source_origin source declaration /\ call_uses call = source_uses source declaration /\
  call_result call = Some (T.entry_role (P10.row_context row), None) /\
  T.permitted_dependencies (P10.row_context row) =
    map F.binder_identity (O.lexical_scope (declaration_frames source declaration)
      (map (object_binding source) (lexical_declarations source))).
Proof.
  intros source arena source_position compiled_position declaration row call wire ast normalized H.
  destruct H as [Horiginal Hrow Hraw Hname Hwire Htransport Hsort Hordinary Hfamily
    Hsource Hrule Hposition Htype Horigin Huses Hresult].
  destruct Hrow as [Hlookup Hrow_position Hslot Hvariable Hcontext Hcompiled].
  rewrite Hcontext. cbn. rewrite Hordinary. repeat split; assumption.
Qed.

Theorem a_refused_shared_role_call_cannot_publish_a_context_row :
  forall source arena source_position compiled_position declaration row call wire ast normalized,
  call_result call = None ->
  ~ ContextTransportAt source arena source_position compiled_position declaration row call wire ast normalized.
Proof.
  intros source arena source_position compiled_position declaration row call wire ast normalized Hrefused H.
  destruct H. congruence.
Qed.

Theorem canonical_context_transport_preserves_both_equation_directions :
  forall source rule direction source_position compiled_position declaration row call wire ast normalized,
  ContextTransportAt source (S.rule_arena rule) source_position compiled_position declaration row call wire ast normalized ->
  ContextTransportAt source (S.rule_arena (S.orient_equation rule direction))
    source_position compiled_position declaration row call wire ast normalized.
Proof. intros. exact H. Qed.

Variable original_family_rule normalized_family_rule : Source -> Boundary.Rule.
Variable generated_requests : Source -> list Prem.Request.
Variable family_context_indices : Source -> list nat.
Variable normalized_names : Source -> list (nat * nat).
Variable compiler_names : Source -> list nat.
Variable family_categories : Source -> list nat.
Variable family_ambient : Source -> list F.Binding.
Variable legacy_family_decode : Source -> CV.Value -> option F.Family.
Variable family_call_descriptor : Call -> option F.Family.

Definition FamilyTransportAt source source_position declaration call ordinal descriptor selected_graph :=
  nth_error (original_declarations source) source_position = Some declaration /\
  nth_error (raw_context source) source_position = Some
    (raw_list [CV.VString [116; 121; 112; 101; 100]; CV.VString (name_bytes declaration); raw_type declaration]) /\
  intern_name source (name_bytes declaration) = Some (declaration_name declaration) /\
  declaration_role source declaration = T.EndpointFamily /\
  (exists index, context_reference source = S.RewriteRef index) /\
  call_source call = source /\ call_rule call = source_rule_index source /\
  call_position call = source_position /\ call_type call = raw_type declaration /\
  call_origin call = source_origin source declaration /\ call_uses call = source_uses source declaration /\
  call_result call = Some (T.EndpointFamily, selected_graph) /\
  family_call_descriptor call = Some descriptor /\
  plan_graph source source_position = selected_graph /\
  nth_error (family_context_indices source) ordinal = Some source_position /\
  nth_error (Boundary.rule_families (original_family_rule source)) ordinal =
    Some (declaration_name declaration, descriptor) /\
  match selected_graph with
  | Some graph => exists request occurrence premise_ordinal premise_id source_slot target_slot,
      @P12.SourceRequestAt Source original_family_rule normalized_family_rule generated_requests
        family_context_indices plan_graph normalized_names compiler_names context_program
        (graph_declarations source) source (family_categories source) (family_ambient source)
        ordinal source_position graph request occurrence descriptor
        premise_ordinal premise_id source_slot target_slot
  | None => legacy_family_decode source (raw_type declaration) = Some descriptor /\
      Boundary.normalize_rule (family_categories source) (family_ambient source)
        (original_family_rule source) = Some (normalized_family_rule source)
  end.

Definition ProgramRowsAt := @P10.ProgramContextAt Source Declaration ObjectDeclaration
  declarations declaration_name declaration_identity declaration_sort declaration_role declaration_variable_role
  lexical_declarations object_binding declaration_frames.

Theorem a_refused_shared_role_call_cannot_publish_a_family_row :
  forall source position declaration call ordinal descriptor graph,
  call_result call = None ->
  ~ FamilyTransportAt source position declaration call ordinal descriptor graph.
Proof.
  intros source position declaration call ordinal descriptor graph Hrefused
    [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hresult _]]]]]]]]]]]]. congruence.
Qed.

Definition ContextRosterAt source rows :=
  length (raw_context source) = length (original_declarations source) /\
  ProgramRowsAt source (S.rule_arena (context_program source)) rows /\
  forall position declaration,
    nth_error (original_declarations source) position = Some declaration ->
    (exists compiled_position row call wire ast normalized,
      nth_error rows compiled_position = Some row /\
      ContextTransportAt source (S.rule_arena (context_program source))
        position compiled_position declaration row call wire ast normalized) \/
    (exists call ordinal descriptor graph,
      FamilyTransportAt source position declaration call ordinal descriptor graph).

Theorem complete_context_transport_keeps_every_original_entry_and_compiled_row :
  forall source rows,
  ContextRosterAt source rows ->
  length (raw_context source) = length (original_declarations source) /\
  length rows = length (declarations source) /\
  forall position declaration,
    nth_error (declarations source) position = Some declaration ->
    exists row, nth_error rows position = Some row /\
      RowAt source (S.rule_arena (context_program source)) position declaration row.
Proof. intros source rows [Hlength [[Hrows Hpositions] Hcoverage]]. auto. Qed.

Theorem equation_contexts_cannot_use_the_family_transport_path :
  forall source index direction position declaration call ordinal descriptor graph,
  context_reference source = S.EquationRef index direction ->
  ~ FamilyTransportAt source position declaration call ordinal descriptor graph.
Proof.
  intros source index direction position declaration call ordinal descriptor graph Hequation
    [_ [_ [_ [_ [[rule Hrewrite] _]]]]]. congruence.
Qed.

Section SourcePublication.
Context {Candidate TypeField : Type}.
Variable source_theory : Source -> S.SourceTheory.
Variable graph_member : Source -> option CV.Value.
Variable original_rules : Source -> list CV.Value.
Variable compiled_rule : Source -> nat -> CV.Value -> option (nat * S.SourceRule).
Variable evidence_constructor : Source -> nat -> option nat.
Variable ordinary_constructors : Source -> list nat.
Variable type_fields : Source -> list TypeField.
Variable field_wire : Source -> TypeField -> Wire.WireValue.
Variable field_type : Source -> TypeField -> Ddl.TypeAst.
Variable source_contexts : Source -> list Source.
Variable context_parent : Source -> Source.
Variable candidate_theory : Candidate -> S.SourceTheory.
Variable candidate_graphs : Candidate -> list G.Declaration.
Variable candidate_headers : Candidate -> E.HeaderAssignments.
Variable candidate_registrations : Candidate -> list E.Registration.
Variable candidate_types : Candidate -> list (TypeField * G.TypeTree).
Variable candidate_contexts : Candidate -> list (Source * list P10.DependencyRow).
Variable source_candidate : Source -> option Candidate.
Variable validation_result : Candidate -> bool.
Variable extension_present : Source -> bool.
Variable source_version : Source -> nat.

Definition completed_source source :=
  match source_candidate source with
  | Some candidate => if validation_result candidate then Some candidate else None
  | None => None
  end.

Definition TypeFieldsAt source candidate :=
  Forall2 (fun field row => fst row = field /\
    TypeTransportAt (ordinary_sorts source) (graph_declarations source)
      (field_wire source field) (field_type source field) (snd row))
    (type_fields source) (candidate_types candidate).

Definition ContextFieldsAt source candidate :=
  Forall2 (fun context row => fst row = context /\ context_parent context = source /\
    ordinary_sorts context = ordinary_sorts source /\
    graph_declarations context = graph_declarations source /\
    S.lookup_rule (source_theory source) (context_reference context) = Some (context_program context) /\
    ContextRosterAt context (snd row)) (source_contexts source) (candidate_contexts candidate).

Definition UsesExtension source :=
  graph_member source <> None \/ exists raw graph,
    In raw (original_rules source) /\ RuleGraphAt (intern_name source) raw (Some graph).

Record SourceCandidateAt source candidate rows : Prop := {
  candidate_from_actual_source : source_candidate source = Some candidate;
  candidate_extension_presence : extension_present source = true <-> UsesExtension source;
  candidate_extension_version : extension_present source = true ->
    source_version source = 3 \/ source_version source = 4;
  candidate_from_actual_theory : candidate_theory candidate = source_theory source;
  candidate_graph_records : GraphMetadataAt (intern_name source) (graph_member source) (graph_declarations source);
  candidate_compiled_rules : CompiledRulesAt source (source_theory source) intern_name original_rules
    compiled_rule evidence_constructor rows;
  candidate_metadata_checks : MetadataChecks (ordinary_sorts source) (graph_declarations source)
    (ordinary_constructors source) rows;
  candidate_exact_graphs : candidate_graphs candidate = graph_declarations source;
  candidate_exact_headers : candidate_headers candidate = derived_headers (source_theory source) rows;
  candidate_exact_registrations : candidate_registrations candidate = derived_registrations rows;
  candidate_complete_types : TypeFieldsAt source candidate;
  candidate_complete_contexts : ContextFieldsAt source candidate
}.

Theorem completed_canonical_transport_retains_the_source_derived_registration_table_and_complete_rosters :
  forall source candidate rows,
  SourceCandidateAt source candidate rows -> validation_result candidate = true ->
  completed_source source = Some candidate /\
  E.RegistrationTableMatchesSource (candidate_theory candidate) (candidate_headers candidate)
    (ordinary_sorts source) (candidate_graphs candidate) (ordinary_constructors source)
    (candidate_registrations candidate) /\
  map fst (candidate_types candidate) = type_fields source /\
  map fst (candidate_contexts candidate) = source_contexts source.
Proof.
  intros source candidate rows Hcandidate Hvalid.
  destruct Hcandidate as [Hsource Hpresence Hversion Htheory Hgraphs Hrules Hchecks Hgraph Hheaders Hregistrations Htypes Hcontexts].
  split; [unfold completed_source; now rewrite Hsource, Hvalid|]. split.
  - rewrite Htheory, Hgraph, Hheaders, Hregistrations.
    eapply source_derived_rows_satisfy_the_existing_registration_table; eassumption.
  - split.
    + unfold TypeFieldsAt in Htypes. induction Htypes; cbn; [reflexivity|].
      destruct H. now rewrite H, IHHtypes.
    + unfold ContextFieldsAt in Hcontexts. induction Hcontexts; cbn; [reflexivity|].
      destruct H. now rewrite H, IHHcontexts.
Qed.

Theorem shape_or_late_validation_failure_exposes_no_completed_candidate :
  forall source,
  source_candidate source = None \/
  (exists candidate, source_candidate source = Some candidate /\ validation_result candidate = false) ->
  completed_source source = None.
Proof. intros source [H|[candidate [H Hfalse]]]; unfold completed_source; now rewrite H, ?Hfalse. Qed.

Theorem an_extension_cannot_be_admitted_as_language_two :
  forall source candidate rows,
  extension_present source = true -> source_version source = 2 ->
  ~ SourceCandidateAt source candidate rows.
Proof.
  intros source candidate rows Hpresent Hversion Hcandidate.
  destruct Hcandidate as [_ _ Hallowed]. specialize (Hallowed Hpresent). destruct Hallowed; congruence.
Qed.

Variable emitted_payload legacy_payload extended_payload : Source -> CV.Value.

Theorem absent_extension_retains_the_actual_old_payload_and_context_decoder :
  forall source allow_family value,
  extension_present source = false ->
  emitted_payload source =
    (if extension_present source then extended_payload source else legacy_payload source) ->
  emitted_payload source = legacy_payload source /\
  Syntax.decode_context allow_family (Wire.decode_wire (Wire.select_wire value)) =
    Syntax.decode_context allow_family value.
Proof.
  intros source allow_family value Habsent Hemit. rewrite Habsent in Hemit.
  split; [exact Hemit|apply Wire.context_wire_preserves_admission_and_refusal].
Qed.

End SourcePublication.

End ContextTransport.

Definition control_intern (bytes : list nat) := match bytes with [name] => Some name | _ => None end.
Definition control_graph_record := raw_map
  [(key_endpoint, CV.VString [10]); (key_name, CV.VString [20])].

Example canonical_graph_records_have_an_inhabited_exact_observation :
  GraphMetadataAt control_intern (Some (raw_list [control_graph_record])) [G.declaration 20 10].
Proof.
  exists [control_graph_record]. split; [reflexivity|]. constructor; [|constructor].
  exists [20], [10]. repeat split; reflexivity.
Qed.

Example absent_and_empty_graph_members_have_the_same_empty_roster :
  GraphMetadataAt control_intern None [] /\
  GraphMetadataAt control_intern (Some CV.VListNil) [].
Proof. split; [reflexivity|]. exists []. split; [reflexivity|constructor]. Qed.

Example malformed_graph_records_cannot_supply_a_declaration : forall declaration,
  ~ GraphRecordAt control_intern
    (raw_map [(key_endpoint, CV.VNil); (key_name, CV.VString [20])]) declaration /\
  ~ GraphRecordAt control_intern
    (raw_map [(key_endpoint, CV.VString [10]); (key_name, CV.VString [20]); ([0], CV.VNil)]) declaration /\
  ~ GraphRecordAt control_intern
    (raw_map [(key_name, CV.VString [20])]) declaration.
Proof. intros. repeat split; intros [name [endpoint [H _]]]; discriminate H. Qed.

Definition control_unnamed := raw_map [].
Definition control_named := raw_map [(key_graph, CV.VString [20])].

Example unnamed_and_named_rule_observations_are_distinct :
  RuleGraphAt control_intern control_unnamed None /\
  RuleGraphAt control_intern control_named (Some 20).
Proof.
  split.
  - exists []. repeat split; constructor.
  - exists [(key_graph, CV.VString [20])]. split; [reflexivity|]. split.
    + constructor; [cbn; tauto|constructor].
    + split; [constructor; [cbn; auto 8|constructor]|reflexivity].
Qed.

Definition control_program : S.SourceRule := {|
  S.rule_arena := {|
    S.variables := [P10.control_variable tt 0; P10.control_variable tt 1; P10.control_variable tt 0];
    S.terms := S.terms P10.control_arena; S.premises := []; S.premise_roots := [] |};
  S.rule_left := 0; S.rule_right := 0; S.rule_grade := None |}.
Definition control_theory : S.SourceTheory := {|
  S.source_owner := P10.control_owner; S.source_equations := [];
  S.source_rewrites := [control_program]; S.source_judgment_clauses := [] |}.
Definition control_compile (_ : unit) position raw :=
  match position, raw with
  | 1, CV.VMapCons _ (CV.VString [20]) CV.VMapNil => Some (0, control_program)
  | _, _ => None
  end.
Definition control_allocate (_ : unit) position := if Nat.eqb position 1 then Some 900 else None.
Definition control_registration := derived_registration control_theory 0 900 20 control_program.
Definition control_rows := [(1, control_registration)].

Example an_unnamed_rule_does_not_shift_the_named_source_position_to_its_program_index :
  CompiledRulesAt tt control_theory (fun _ => control_intern)
    (fun _ => [control_unnamed; control_named]) control_compile control_allocate control_rows.
Proof.
  unfold CompiledRulesAt, control_rows. apply rules_unnamed.
  - exact (proj1 unnamed_and_named_rule_observations_are_distinct).
  - eapply rules_named; try reflexivity.
    + exact (proj2 unnamed_and_named_rule_observations_are_distinct).
    + constructor.
Qed.

Example actual_program_parameters_keep_their_order_and_duplicate_occurrences :
  E.registration_parameters control_registration =
    [P10.control_variable tt 0; P10.control_variable tt 1; P10.control_variable tt 0] /\
  E.registration_parameters control_registration <>
    [P10.control_variable tt 0; P10.control_variable tt 0; P10.control_variable tt 1] /\
  derived_headers control_theory control_rows = E.header_assignments P10.control_owner [(0, 20)].
Proof. repeat split; discriminate || reflexivity. Qed.

Definition control_raw_entry declaration :=
  raw_list [CV.VString [116; 121; 112; 101; 100]; CV.VString [declaration]; CV.VString [10]].
Definition ordinary_control source_position compiled_position :=
  @ContextTransportAt unit nat F.Binding nat nat nat
    (fun _ => [2; 0; 1]) P10.control_declarations (fun name => name) P10.control_identity
    P10.control_sort (fun _ declaration => if Nat.eqb declaration 2 then T.EndpointFamily else T.OrdinaryValue)
    P10.control_variable_role P10.control_lexical P10.control_binding P10.control_frames
    (fun _ => 4) (fun _ => map control_raw_entry [2; 0; 1]) (fun name => [name])
    (fun _ => CV.VString [10]) (fun _ => control_intern)
    (fun _ _ => Some (Wire.WireText 10)) (fun _ _ => Some 10)
    (fun _ => [10; 20]) (fun _ => []) (fun _ declaration => declaration) (fun _ declaration => [declaration])
    (fun _ _ => None) (fun _ => tt) (fun _ => 4) (fun position => position)
    (fun _ => CV.VString [10]) (fun _ => 0) (fun _ => [0]) (fun _ => Some (T.OrdinaryValue, None))
    tt P10.control_arena source_position compiled_position 0 (P10.control_row 0)
    1 (Wire.WireText 10) (Ddl.Category 10) (G.NamedType 10).

Example retained_ordinary_contexts_can_have_different_original_and_compiled_positions :
  ordinary_control 1 0.
Proof.
  unfold ordinary_control. constructor; try reflexivity.
  - constructor; reflexivity.
  - split; reflexivity.
Qed.

Example substituting_the_compiled_position_for_the_original_position_is_refused :
  ~ ordinary_control 0 0.
Proof. intros H. destruct H. discriminate. Qed.

End RewriteCanonicalExtensionTransport.
