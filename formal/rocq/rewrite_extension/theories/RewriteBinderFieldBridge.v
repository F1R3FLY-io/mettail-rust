From Stdlib Require Import List Bool PeanoNat Lia Strings.String.
From IntegratedRewrite Require Import RewriteProducerBinding RewriteCanonicalFieldReadback.
Import ListNotations.
Module B := RewriteProducerBinding.RewriteProducerBinding.
Module R := RewriteProducerBinding.R.
Module Q := RewriteCanonicalFieldReadback.Q.
Module O := RewriteCanonicalFieldReadback.O.
Module V := RewriteCanonicalFieldReadback.RewriteCanonicalFieldReadback.
Module A := RewriteProducerBinding.A.
Module Bytes := RewriteProducerBinding.B.
Module P := RewriteCanonicalFieldReadback.P.
Module G := RewriteCanonicalFieldReadback.G.
Module C := RewriteCanonicalFieldReadback.C.
Module Roots := RewriteCanonicalFieldReadback.R.
Module F := RewriteCanonicalFieldReadback.F.

Module RewriteBinderFieldBridge.

Definition CategoryJoin (generated_names : list string) (canonical_by_name : string -> option nat) tag category :=
  exists name, nth_error generated_names tag = Some name /\ canonical_by_name name = Some category.

Theorem a_generated_category_tag_has_one_canonical_category_in_the_same_source : forall names lookup tag left right,
  CategoryJoin names lookup tag left -> CategoryJoin names lookup tag right -> left = right.
Proof. intros names lookup tag left right [name [Hname Hleft]] [other [Hother Hright]]. congruence. Qed.

Inductive FieldAction names lookup position : R.FieldPlan -> Q.SchemaView -> Prop :=
| required_child : forall tag category,
    CategoryJoin names lookup tag category ->
    FieldAction names lookup position (R.CategoryField tag R.Required) (Q.SchemaChild category)
| optional_child : forall tag category,
    CategoryJoin names lookup tag category ->
    FieldAction names lookup position (R.CategoryField tag (R.Optional position)) (Q.SchemaOptional category)
| required_token :
    FieldAction names lookup position (R.ProjectedField R.TokenProjection R.Required) Q.SchemaToken
| optional_token :
    FieldAction names lookup position (R.ProjectedField R.TokenProjection (R.Optional position)) Q.SchemaOptionalToken
| required_sequence : forall tag category,
    CategoryJoin names lookup tag category ->
    FieldAction names lookup position (R.ProjectedField (R.SequenceProjection tag) R.Required) (Q.SchemaSequence category)
| optional_sequence : forall tag category,
    CategoryJoin names lookup tag category ->
    FieldAction names lookup position (R.ProjectedField (R.SequenceProjection tag) (R.Optional position)) (Q.SchemaOptionalSequence category).

Inductive PrefixActions names lookup : nat -> list R.FieldPlan -> list Q.SchemaView -> Prop :=
| prefix_nil : forall position, PrefixActions names lookup position [] []
| prefix_cons : forall position action schema actions schemas,
    FieldAction names lookup position action schema -> PrefixActions names lookup (S position) actions schemas ->
    PrefixActions names lookup position (action :: actions) (schema :: schemas).

Theorem one_field_action_selects_one_exact_schema : forall names lookup position action left right,
  FieldAction names lookup position action left -> FieldAction names lookup position action right -> left = right.
Proof.
  intros names lookup position action left right Hleft Hright.
  inversion Hleft; subst; inversion Hright; subst; try reflexivity;
    f_equal; eapply a_generated_category_tag_has_one_canonical_category_in_the_same_source; eauto.
Qed.

Theorem optional_category_actions_keep_the_exact_source_field_index : forall names lookup position category index schema,
  FieldAction names lookup position (R.CategoryField category (R.Optional index)) schema -> index = position.
Proof. intros. inversion H. reflexivity. Qed.

Theorem optional_projection_actions_keep_the_exact_source_field_index : forall names lookup position projection index schema,
  FieldAction names lookup position (R.ProjectedField projection (R.Optional index)) schema -> index = position.
Proof. intros. inversion H; reflexivity. Qed.

Theorem an_unadmitted_withheld_action_has_no_canonical_prefix_schema : forall names lookup position category mode schema,
  ~ FieldAction names lookup position (R.ProjectedField (R.WithheldProjection category) mode) schema.
Proof. intros names lookup position category mode schema H. inversion H. Qed.

Theorem the_prefix_relation_retains_every_field_occurrence : forall names lookup position actions schemas,
  PrefixActions names lookup position actions schemas -> List.length actions = List.length schemas.
Proof. intros names lookup position actions schemas H. induction H; cbn; congruence. Qed.

Theorem the_prefix_relation_retains_each_exact_action_and_schema_position : forall names lookup position actions schemas,
  PrefixActions names lookup position actions schemas -> forall index action,
  nth_error actions index = Some action ->
  exists schema, nth_error schemas index = Some schema /\ FieldAction names lookup (position + index) action schema.
Proof.
  intros names lookup position actions schemas Hprefix. induction Hprefix as [position|position action schema actions schemas Hfield Hrest IH];
    intros [|index] selected Hnth; try discriminate.
  - cbn in Hnth. injection Hnth as ->. exists schema. split; [reflexivity|]. now rewrite Nat.add_0_r.
  - cbn in Hnth. destruct (IH index selected Hnth) as [selected_schema [Hschema Haction]].
    exists selected_schema. split; [exact Hschema|]. replace (position + S index) with (S position + index) by lia. exact Haction.
Qed.

Theorem fixed_prefix_actions_determine_the_complete_ordered_schema_roster : forall names lookup position actions left right,
  PrefixActions names lookup position actions left -> PrefixActions names lookup position actions right -> left = right.
Proof.
  intros names lookup position actions left right Hleft. revert right.
  induction Hleft as [position|position action schema actions schemas Hfield Hrest IH]; intros right Hright.
  - inversion Hright. reflexivity.
  - inversion Hright; subst. f_equal.
    + eapply one_field_action_selects_one_exact_schema; eauto.
    + eapply IH; eauto.
Qed.

Inductive BinderBounds : B.SourceKind -> R.BinderKind -> O.ScopeSchema -> Prop :=
| unary_bounds : forall domain body,
    BinderBounds B.Binder R.SingleBinder (O.scope_schema domain body 1 (Some 1))
| multiple_bounds : forall domain body maximum,
    BinderBounds B.MultiBinder (R.MultiBinder maximum) (O.scope_schema domain body 0 None).

Record BinderFields names lookup raw_kind descriptor row actions schemas body_tag scope kind : Prop := {
  binder_plan : R.descriptor_plan descriptor = R.BinderPlan actions body_tag kind;
  binder_prefix : PrefixActions names lookup 0 actions schemas;
  binder_schemas : Q.signature_fields row = schemas ++ [Q.SchemaScope scope];
  binder_body_category : CategoryJoin names lookup body_tag (O.scope_body_category scope);
  binder_source_bounds : BinderBounds raw_kind kind scope
}.

Section SourceBinding.
Context {Source Category Variant Entry Field : Type}.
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
Variable reconstruction_plan : Source -> Category -> Entry -> option R.ConstructorPlan.
Variable signature : Source -> list Q.SignatureRow.
Variable descriptors : Source -> list R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.

Definition SelectedDescriptor := @B.BoundDescriptor Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  reconstruction_plan signature descriptors.

Record SourceBinder source ci ordinal ri category variant entry row descriptor
    domain_name body_name actions schemas body_tag scope kind : Prop := {
  source_selected_descriptor : SelectedDescriptor source ci ordinal ri category variant entry row descriptor;
  source_scope_names : raw_scope_names (entry_variant entry) = Some (domain_name, body_name);
  source_prefix_fields : map snd (entry_prefix_fields entry) = raw_prefix_fields (entry_variant entry);
  source_prefix_indices : map fst (entry_prefix_fields entry) = seq 0 (List.length (entry_prefix_fields entry));
  source_action_roster : Forall2 (fun field action => source_field_action source category entry (fst field) = Some action)
    (entry_prefix_fields entry) actions;
  source_schema_roster : Forall2 (fun field schema => source_field_schema source category entry (fst field) = Some schema)
    (entry_prefix_fields entry) schemas;
  source_action_schemas : PrefixActions (map category_name (categories source)) (grammar_category source) 0 actions schemas;
  source_descriptor_plan : R.descriptor_plan descriptor = R.BinderPlan actions body_tag kind;
  source_complete_schemas : Q.signature_fields row = schemas ++ [Q.SchemaScope scope];
  source_domain_category : grammar_category source domain_name = Some (O.scope_domain scope);
  source_body_category : grammar_category source body_name = Some (O.scope_body_category scope);
  source_body_tag : nth_error (map category_name (categories source)) body_tag = Some body_name;
  source_binder_bounds : BinderBounds (source_kind (entry_variant entry)) kind scope;
  source_invertible : all_fields_invertible entry = true
}.

Theorem the_same_selected_source_entry_supplies_the_complete_binder_field_join : forall source ci ordinal ri category variant entry row descriptor
    domain_name body_name actions schemas body_tag scope kind,
  SourceBinder source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind ->
  BinderFields (map category_name (categories source)) (grammar_category source) (source_kind variant)
    descriptor row actions schemas body_tag scope kind /\
  raw_scope_names variant = Some (domain_name, body_name) /\
  grammar_category source domain_name = Some (O.scope_domain scope) /\
  grammar_category source body_name = Some (O.scope_body_category scope) /\
  map snd (entry_prefix_fields entry) = raw_prefix_fields variant.
Proof.
  intros source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind Hsource.
  destruct Hsource as [Hselected Hnames Hprefix Hindices Hactions Hschemas Hmatched Hplan Hcomplete Hdomain Hbody Htag Hbounds].
  assert (entry_variant entry = variant) as Hvariant.
  { destruct Hselected as [Hrow]. destruct Hrow. assumption. }
  rewrite Hvariant in Hnames, Hprefix, Hbounds. split.
  - constructor; try assumption. exists body_name. auto.
  - auto.
Qed.

Theorem the_source_binder_preserves_both_complete_prefix_lengths : forall source ci ordinal ri category variant entry row descriptor
    domain_name body_name actions schemas body_tag scope kind,
  SourceBinder source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind ->
  List.length actions = List.length (raw_prefix_fields variant) /\
  List.length schemas = List.length (raw_prefix_fields variant).
Proof.
  intros source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind Hsource.
  pose proof (the_same_selected_source_entry_supplies_the_complete_binder_field_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsource)
    as [Hjoin [_ [_ [_ Hraw]]]].
  destruct Hsource as [_ _ _ _ Hactions Hschemas].
  apply Forall2_length in Hactions. apply Forall2_length in Hschemas.
  apply (f_equal (@List.length Field)) in Hraw. rewrite map_length in Hraw. lia.
Qed.

Theorem the_source_binder_retains_its_complete_raw_prefix_and_both_observed_projections : forall source ci ordinal ri category variant entry row descriptor
    domain_name body_name actions schemas body_tag scope kind,
  SourceBinder source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind ->
  map snd (entry_prefix_fields entry) = raw_prefix_fields variant /\
  map fst (entry_prefix_fields entry) = seq 0 (List.length (raw_prefix_fields variant)) /\
  Forall2 (fun field action => source_field_action source category entry (fst field) = Some action)
    (entry_prefix_fields entry) actions /\
  Forall2 (fun field schema => source_field_schema source category entry (fst field) = Some schema)
    (entry_prefix_fields entry) schemas.
Proof.
  intros source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind Hsource.
  pose proof (the_same_selected_source_entry_supplies_the_complete_binder_field_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsource)
    as [Hjoin [_ [_ [_ Hraw]]]].
  destruct Hsource as [_ _ _ Hindices Hactions Hschemas].
  split; [exact Hraw|]. split.
  - rewrite <- Hraw, map_length. exact Hindices.
  - split; assumption.
Qed.

Theorem a_wrong_raw_domain_name_cannot_supply_the_selected_scope : forall source ci ordinal ri category variant entry row descriptor
    domain_name body_name actions schemas body_tag scope kind actual,
  grammar_category source domain_name = Some actual -> actual <> O.scope_domain scope ->
  ~ SourceBinder source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind.
Proof.
  intros source ci ordinal ri category variant entry row descriptor domain_name body_name actions schemas body_tag scope kind actual Hlookup Hdifferent Hsource.
  destruct Hsource. congruence.
Qed.

End SourceBinding.

Theorem the_canonical_scope_follows_every_prefix_field_at_one_exact_position : forall names lookup raw_kind descriptor row actions schemas body_tag scope kind,
  BinderFields names lookup raw_kind descriptor row actions schemas body_tag scope kind ->
  nth_error (Q.signature_fields row) (List.length actions) = Some (Q.SchemaScope scope) /\
  List.length (Q.signature_fields row) = List.length actions + 1 /\
  nth_error (G.adapter_fields (V.selected_layout row)) (List.length actions) = Some (Q.erase_schema (Q.SchemaScope scope)).
Proof.
  intros names lookup raw_kind descriptor row actions schemas body_tag scope kind Hjoin.
  destruct Hjoin as [Hplan Hprefix Hschemas Hbody Hbounds].
  pose proof (the_prefix_relation_retains_every_field_occurrence _ _ _ _ _ Hprefix) as Hlength.
  assert (Hscope : nth_error (Q.signature_fields row) (List.length actions) = Some (Q.SchemaScope scope)).
  { rewrite Hschemas, Hlength, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  split; [exact Hscope|]. split.
  - rewrite Hschemas, app_length. cbn. lia.
  - now apply V.selected_layout_retains_every_exact_schema_position.
Qed.

Theorem canonical_scope_width_and_machine_child_width_remain_distinct : forall names lookup raw_kind descriptor row actions schemas body_tag scope kind children,
  BinderFields names lookup raw_kind descriptor row actions schemas body_tag scope kind ->
  R.validate_shape (R.descriptor_plan descriptor) children = true ->
  List.length children = List.length actions + 2 /\
  List.length (Q.signature_fields row) = List.length actions + 1.
Proof.
  intros names lookup raw_kind descriptor row actions schemas body_tag scope kind children Hjoin Hvalid.
  pose proof (the_canonical_scope_follows_every_prefix_field_at_one_exact_position _ _ _ _ _ _ _ _ _ _ Hjoin) as [_ [Hwidth _]].
  destruct Hjoin as [Hplan]. rewrite Hplan in Hvalid.
  split; [eapply R.binder_shape_exact_arity; exact Hvalid|exact Hwidth].
Qed.

Theorem a_selected_binder_scope_retains_its_actual_machine_field_and_canonical_schema : forall Grammar Bindings
    (context : Q.ProjectionContext Grammar Bindings) index projection names lookup raw_kind descriptor row actions schemas body_tag scope kind,
  Q.SelectedProjectionRow context index row projection ->
  BinderFields names lookup raw_kind descriptor row actions schemas body_tag scope kind ->
  exists observation,
    nth_error (Q.machine_fields projection) (List.length actions) = Some observation /\
    Q.FieldCompatible (List.length actions) (List.length (Q.signature_fields row)) (Q.SchemaScope scope) observation /\
    nth_error (P.projection_fields (Q.abstract_row projection)) (List.length actions) = Some (Q.observed_projection observation) /\
    nth_error (map Q.erase_schema (Q.signature_fields row)) (List.length actions) = Some (Q.erase_schema (Q.SchemaScope scope)).
Proof.
  intros Grammar Bindings context index projection names lookup raw_kind descriptor row actions schemas body_tag scope kind Hrow Hjoin.
  eapply Q.selected_field_positions_retain_full_source_metadata; [exact Hrow|].
  exact (proj1 (the_canonical_scope_follows_every_prefix_field_at_one_exact_position _ _ _ _ _ _ _ _ _ _ Hjoin)).
Qed.

Theorem the_actual_binder_scope_block_keeps_its_unique_canonical_body_and_lexical_frame : forall Grammar Bindings
    (context : Q.ProjectionContext Grammar Bindings) index projection names lookup raw_kind descriptor row actions schemas body_tag schema kind
    emitted roots category_sorts sorts arena limits frames ambient binders parent canonical domain arity body extended codecs typed,
  Q.SelectedProjectionRow context index row projection ->
  BinderFields names lookup raw_kind descriptor row actions schemas body_tag schema kind ->
  Q.UniqueOperatorPairs (Q.context_signature context) -> Q.HeaderMatches row (C.node_op canonical) ->
  C.well_formed_arena arena -> nth_error arena parent = Some canonical ->
  nth_error (C.node_fields canonical) (List.length actions) = Some (C.ScopeRef domain arity body) ->
  O.ScopeView category_sorts sorts arena schema limits frames ambient binders (C.ScopeRef domain arity body) body extended ->
  V.FieldBlockReadback emitted roots parent row projection (C.node_fields canonical) (List.length actions)
    (C.ScopeRef domain arity body) (Q.SchemaScope schema) ->
  G.decode_typed_node codecs (V.selected_layout row) canonical = Some typed ->
  exists observation before_roots base template compiled machine_body body_node,
    nth_error (Q.machine_fields projection) (List.length actions) = Some observation /\
    Q.observed_projection observation = P.ProjectScope domain template /\
    List.length before_roots = parent /\
    V.DecodedSourceField before_roots base (P.ProjectScope domain template) (C.ScopeRef domain arity body) compiled /\
    Roots.SourceRoots before_roots body = Some machine_body /\
    P.decode_field base (P.ProjectScope domain template) compiled = Some (C.ScopeRef domain arity machine_body) /\
    nth_error (G.typed_node_fields typed) (List.length actions) = Some (G.TypedScope domain arity body) /\
    (forall candidate, Roots.FieldReferencesMapped (Roots.SourceRoots before_roots) candidate (C.ScopeRef domain arity machine_body) ->
      candidate = C.ScopeRef domain arity body) /\
    O.ScopeAt category_sorts sorts arena (Q.scope_schema_lookup (Q.context_signature context))
      limits frames ambient binders parent (List.length actions) body extended /\
    domain = O.scope_domain schema /\ arity = List.length binders /\ extended = O.frame domain binders :: frames /\
    nth_error arena body = Some body_node /\ C.core_category (C.node_op body_node) = O.scope_body_category schema /\
    body < parent /\ O.lexical_scope extended ambient = O.lexical_scope frames ambient ++ binders /\
    NoDup (map F.binder_identity (O.lexical_scope extended ambient)).
Proof.
  intros Grammar Bindings context index projection names lookup raw_kind descriptor row actions schemas body_tag schema kind
    emitted roots category_sorts sorts arena limits frames ambient binders parent canonical domain arity body extended codecs typed
    Hrow Hjoin Hunique Hheader Harena Hcanonical Hfield Hview Hblock Htyped.
  pose proof (proj1 (the_canonical_scope_follows_every_prefix_field_at_one_exact_position _ _ _ _ _ _ _ _ _ _ Hjoin)) as Hschema.
  pose proof (O.scope_admission_checks_schema_and_resource_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ Hview) as [Hdomain Hlimits].
  destruct Hblock as (observation & before_nodes & before_roots & field_before & field_after & suffix & root & later_nodes & later_roots &
    before_children & after_children & compiled & machine_parent & mapped_fields & mapped &
    Hobservation & Hcompatible & Hlayout & Hroot_count & Hroots & Hemitted & Hparent & Hsuffix & Hchildren & Hmapped_at &
    Hmapped_fields & Hmapped & Hcompile_prefix & Hcompile & Hdecode & Hdecoded).
  assert (Hprojection : exists template, Q.observed_projection observation = P.ProjectScope domain template).
  { destruct Hcompatible as [_ [_ [Hcompatible _]]].
    destruct (Q.observed_projection observation); cbn [Q.SchemaCompatible] in Hcompatible; try contradiction.
    destruct Hcompatible as [Hactual _]. exists m. f_equal. congruence. }
  destruct Hprojection as [template Hprojection]. rewrite Hprojection in Hdecoded.
  destruct (V.selected_scope_field_retains_actual_decode_canonical_body_and_lexical_frame
    Grammar Bindings context index row projection category_sorts sorts arena limits frames ambient binders parent
    (List.length actions) canonical schema domain arity body extended before_roots
    (List.length before_nodes + List.length field_before) template compiled codecs typed
    Hrow Hunique Hheader Harena Hcanonical Hfield Hschema Hview Hdecoded Htyped)
    as [machine_body [body_node Hreadback]].
  exists observation, before_roots, (List.length before_nodes + List.length field_before), template, compiled, machine_body, body_node.
  split; [exact Hobservation|]. split; [exact Hprojection|]. split; [exact Hroot_count|].
  split; [exact Hdecoded|exact Hreadback].
Qed.

Definition fixture_names := ["Proc"%string; "Name"%string].
Definition fixture_lookup name := B.fixture_grammar_category tt name.
Definition fixture_actions :=
  [R.CategoryField 1 R.Required;
   R.ProjectedField R.TokenProjection (R.Optional 1);
   R.ProjectedField (R.SequenceProjection 1) (R.Optional 2);
   R.CategoryField 1 R.Required].
Definition fixture_schemas := [Q.SchemaChild 8; Q.SchemaOptionalToken; Q.SchemaOptionalSequence 8; Q.SchemaChild 8].

Example generated_tags_and_optional_indices_use_their_separate_namespaces :
  PrefixActions fixture_names fixture_lookup 0 fixture_actions fixture_schemas.
Proof.
  constructor.
  - constructor. exists "Name"%string. split; reflexivity.
  - constructor; [constructor|].
    constructor.
    + constructor. exists "Name"%string. split; reflexivity.
    + constructor; [constructor; exists "Name"%string; split; reflexivity|constructor].
Qed.

Example a_wrong_optional_index_is_not_a_category_translation :
  ~ FieldAction fixture_names fixture_lookup 2
    (R.ProjectedField (R.SequenceProjection 1) (R.Optional 8)) (Q.SchemaOptionalSequence 8).
Proof.
  intros H. apply optional_projection_actions_keep_the_exact_source_field_index in H. discriminate H.
Qed.

Example changing_a_canonical_category_does_not_preserve_the_source_name_join :
  ~ FieldAction fixture_names fixture_lookup 0 (R.CategoryField 1 R.Required) (Q.SchemaChild 7).
Proof.
  intros H. inversion H; subst.
  match goal with Hjoin : CategoryJoin _ _ _ _ |- _ => destruct Hjoin as [name [Hname Hlookup]] end.
  cbn in Hname. injection Hname as <-. discriminate Hlookup.
Qed.

Definition fixture_scope_names entry :=
  match entry with 0 | 4 | 5 => Some ("Name"%string, "Proc"%string) | _ => None end.
Definition fixture_prefix_fields entry :=
  combine (seq 0 (List.length (B.fixture_raw_fields entry))) (B.fixture_raw_fields entry).
Definition fixture_field_action (_ : unit) (_ entry position : nat) :=
  match entry, position with 0, 0 => Some (R.CategoryField 1 R.Required) | _, _ => None end.
Definition fixture_field_schema (_ : unit) (_ entry position : nat) :=
  match entry, position with 0, 0 => Some (Q.SchemaChild 8) | _, _ => None end.

Definition FixtureSourceBinder := @SourceBinder unit nat nat nat (nat * bool)%type
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  (fun _ _ => B.fixture_roster) (fun _ _ => B.fixture_roster) B.fixture_kind B.fixture_label
  (fun entry => entry) (fun entry => entry) B.fixture_discriminant B.fixture_grammar_category B.fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => B.fixture_qualified entry)
  (fun _ _ entry => Some (B.fixture_fields entry)) (fun _ _ entry => Some (B.fixture_payload entry))
  (fun _ _ entry => Some (B.fixture_plan entry)) (fun _ => map B.fixture_row B.fixture_accepted)
  (fun _ => map (fun entry => R.ConstructorSlot (B.fixture_descriptor entry)) B.fixture_accepted)
  fixture_scope_names B.fixture_raw_fields fixture_prefix_fields fixture_field_action fixture_field_schema (fun _ => true).

Example the_authored_binder_retains_its_nonempty_prefix_and_exact_scope_names :
  FixtureSourceBinder tt 0 0 0 0 0 0 (B.fixture_row 0) (B.fixture_descriptor 0)
    "Name"%string "Proc"%string [R.CategoryField 1 R.Required] [Q.SchemaChild 8] 0
    (O.scope_schema 8 7 1 (Some 1)) R.SingleBinder.
Proof.
  constructor; try reflexivity.
  - exact (proj1 (proj2 (proj2 B.ordinary_binder_and_generated_unary_entry_keep_their_distinct_positions_and_headers))).
  - constructor; [reflexivity|constructor].
  - constructor; [reflexivity|constructor].
  - constructor; [constructor; exists "Name"%string; split; reflexivity|constructor].
  - constructor.
Qed.

Example the_generated_unary_binder_retains_its_empty_prefix_and_actual_hol_provenance :
  FixtureSourceBinder tt 0 4 3 0 4 4 (B.fixture_row 4) (B.fixture_descriptor 4)
    "Name"%string "Proc"%string [] [] 0 (O.scope_schema 8 7 1 (Some 1)) R.SingleBinder /\
  B.FixtureHolBound tt 0 4 3 0 4 4 (B.fixture_row 4) B.fixture_prefix B.fixture_hol 4 0 8.
Proof.
  split.
  - constructor; try reflexivity.
    + exact (proj1 (proj2 (proj2 (proj2 B.ordinary_binder_and_generated_unary_entry_keep_their_distinct_positions_and_headers)))).
    + constructor.
    + constructor.
    + constructor.
    + constructor.
  - exact B.the_generated_unary_fixture_is_bound_to_its_actual_callbacks_and_signature_row.
Qed.

Example the_generated_multiple_binder_keeps_source_bounds_separate_from_resource_capacity :
  FixtureSourceBinder tt 0 5 4 0 5 5 (B.fixture_row 5) (B.fixture_descriptor 5)
    "Name"%string "Proc"%string [] [] 0 (O.scope_schema 8 7 0 None) (R.MultiBinder 0).
Proof.
  constructor; try reflexivity.
  - constructor; try reflexivity. constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
Qed.

Example a_body_tag_cannot_replace_the_raw_domain_category :
  ~ FixtureSourceBinder tt 0 0 0 0 0 0 (B.fixture_row 0) (B.fixture_descriptor 0)
    "Name"%string "Proc"%string [R.CategoryField 1 R.Required] [Q.SchemaChild 8] 0
    (O.scope_schema 7 7 1 (Some 1)) R.SingleBinder.
Proof. intros Hsource. destruct Hsource as [_ _ _ _ _ _ _ _ _ Hdomain]. discriminate Hdomain. Qed.

Example reordered_prefix_fields_do_not_preserve_the_same_source_actions :
  ~ PrefixActions fixture_names fixture_lookup 0
    [R.ProjectedField R.TokenProjection (R.Optional 1); R.CategoryField 1 R.Required]
    [Q.SchemaOptionalToken; Q.SchemaChild 8].
Proof.
  intros Hprefix. inversion Hprefix; subst.
  match goal with Hfield : FieldAction _ _ _ _ _ |- _ =>
    apply optional_projection_actions_keep_the_exact_source_field_index in Hfield; discriminate Hfield end.
Qed.

Example an_arity_one_scope_does_not_change_the_raw_multiple_binder_branch : forall maximum,
  BinderBounds B.MultiBinder (R.MultiBinder maximum) (O.scope_schema 8 7 0 None) /\
  ~ BinderBounds B.MultiBinder R.SingleBinder (O.scope_schema 8 7 1 (Some 1)).
Proof. intros maximum. split; [constructor|intros H; inversion H]. Qed.

End RewriteBinderFieldBridge.
