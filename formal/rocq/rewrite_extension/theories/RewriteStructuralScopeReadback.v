From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteObjectScopeView.
From RuntimeGrammar Require Import GeneratedSemanticAdapter.
Import ListNotations.
Module O := RewriteObjectScopeView.RewriteObjectScopeView.
Module T := RewriteObjectScopeView.T.
Module F := RewriteObjectScopeView.F.
Module C := RewriteObjectScopeView.C.
Module P := RewriteObjectScopeView.P.
Module A := GeneratedSemanticAdapter.GeneratedSemanticAdapter.

Module RewriteStructuralScopeReadback.

Definition ProjectedFieldAt (arena : C.CoreArena) parent position base projection compiled :=
  exists node field,
    nth_error arena parent = Some node /\
    nth_error (C.node_fields node) position = Some field /\
    P.decode_field base projection compiled = Some field.

Definition ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference :=
  ProjectedFieldAt arena parent position base (P.ProjectVariable template) compiled /\
  O.ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas parent position reference.

Definition ScopeReadback category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended :=
  ProjectedFieldAt arena parent position base (P.ProjectScope domain template) compiled /\
  O.ScopeAt category_sorts sorts arena schemas limits frames ambient roster parent position body extended.

Theorem an_exact_projected_field_has_one_canonical_observation :
  forall arena parent position base projection compiled node field,
  ProjectedFieldAt arena parent position base projection compiled ->
  nth_error arena parent = Some node -> nth_error (C.node_fields node) position = Some field ->
  P.decode_field base projection compiled = Some field.
Proof.
  intros arena parent position base projection compiled node field [other [observed [Hnode [Hfield Hdecode]]]] Howner Hposition.
  assert (other = node) by congruence. subst other. congruence.
Qed.

Theorem variable_readback_retains_the_exact_canonical_variable :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference,
  ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference ->
  exists node category variable,
    nth_error arena parent = Some node /\
    nth_error (C.node_fields node) position = Some (C.VariableField variable) /\
    schemas (C.node_op node) position = Some category /\
    P.decode_field base (P.ProjectVariable template) compiled = Some (C.VariableField variable) /\
    O.CheckedReferenceView category_sorts sorts maximum_depth frames ambient ambient_lookup category variable reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference [Hprojected [Hshape [node [category [variable [Hnode [Hfield [Hschema Hview]]]]]]]].
  exists node, category, variable. split; [exact Hnode|]. split; [exact Hfield|].
  split; [exact Hschema|]. split; [|exact Hview].
  eapply an_exact_projected_field_has_one_canonical_observation; eauto.
Qed.

Theorem checked_variable_readback_derives_registered_typing :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference contract literals,
  ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference ->
  T.RegisteredTyped sorts contract literals (O.lexical_scope frames ambient)
    (F.Bound reference) (F.binder_category reference).
Proof.
  intros. destruct H as [_ Hreference].
  eapply O.an_object_reference_at_its_declared_field_has_registered_typing; eauto.
Qed.

Theorem variable_readback_has_one_identity_for_fixed_inputs :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference other,
  ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference ->
  ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled other -> reference = other.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference other Hfirst Hsecond.
  apply variable_readback_retains_the_exact_canonical_variable in Hfirst, Hsecond.
  destruct Hfirst as [node [category [variable [Hnode [Hfield [Hschema [Hdecode [_ [_ Hview]]]]]]]]].
  destruct Hsecond as [other_node [other_category [other_variable [Hother_node [Hother_field [Hother_schema [Hother_decode [_ [_ Hother_view]]]]]]]]].
  assert (other_node = node) by congruence. subst other_node.
  assert (other_variable = variable) by congruence. subst other_variable.
  assert (other_category = category) by congruence. subst other_category.
  eapply O.a_checked_reference_is_determined_by_its_environment; eauto.
Qed.

Theorem every_checked_variable_field_has_an_existing_projection_readback :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas parent position reference base template,
  O.ReferenceAt category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas parent position reference ->
  exists node variable compiled,
    nth_error arena parent = Some node /\
    nth_error (C.node_fields node) position = Some (C.VariableField variable) /\
    P.compile_field base (P.ProjectVariable template) (C.VariableField variable) = Some compiled /\
    ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
      parent position base template compiled reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas parent position reference base template Hreference.
  destruct Hreference as [Hshape [node [category [variable [Hnode [Hfield [Hschema Hview]]]]]]].
  set (compiled := P.compiled_field [P.leaf (P.instantiate template (P.encode_variable variable))] [base]).
  assert (Hcompile : P.compile_field base (P.ProjectVariable template) (C.VariableField variable) = Some compiled)
    by reflexivity.
  exists node, variable, compiled. repeat split; try assumption.
  - exists node, (C.VariableField variable). repeat split; try assumption.
    now apply P.variable_projection_is_lossless.
  - exists node, category, variable. auto.
Qed.

Theorem a_failed_variable_decoder_has_no_checked_readback :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference,
  P.decode_field base (P.ProjectVariable template) compiled = None ->
  ~ ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference Hfailed [[node [field [Hnode [Hfield Hdecode]]]] Hreference].
  congruence.
Qed.

Theorem a_failed_scope_decoder_has_no_checked_readback :
  forall category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended,
  P.decode_field base (P.ProjectScope domain template) compiled = None ->
  ~ ScopeReadback category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended.
Proof.
  intros category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended Hfailed [[node [field [Hnode [Hfield Hdecode]]]] Hscope].
  congruence.
Qed.

Theorem checked_scope_readback_retains_the_exact_scope_field :
  forall category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended,
  ScopeReadback category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended ->
  exists node schema actual_domain arity,
    nth_error arena parent = Some node /\
    nth_error (C.node_fields node) position = Some (C.ScopeRef actual_domain arity body) /\
    schemas (C.node_op node) position = Some schema /\
    P.decode_field base (P.ProjectScope domain template) compiled = Some (C.ScopeRef actual_domain arity body) /\
    O.ScopeView category_sorts sorts arena schema limits frames ambient roster
      (C.ScopeRef actual_domain arity body) body extended.
Proof.
  intros category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended [Hprojected [Hshape [node [schema [field [Hnode [Hfield [Hschema Hview]]]]]]]].
  inversion Hview; subst. exists node, schema, (O.scope_domain schema), (length roster).
  repeat split; try assumption.
  eapply an_exact_projected_field_has_one_canonical_observation; eauto.
Qed.

Theorem every_checked_scope_field_has_an_existing_projection_readback :
  forall category_sorts sorts arena schemas limits frames ambient roster parent position body extended base template,
  O.ScopeAt category_sorts sorts arena schemas limits frames ambient roster parent position body extended ->
  exists node domain arity compiled,
    nth_error arena parent = Some node /\
    nth_error (C.node_fields node) position = Some (C.ScopeRef domain arity body) /\
    P.compile_field base (P.ProjectScope domain template) (C.ScopeRef domain arity body) = Some compiled /\
    ScopeReadback category_sorts sorts arena schemas limits frames ambient roster
      parent position base domain template compiled body extended.
Proof.
  intros category_sorts sorts arena schemas limits frames ambient roster parent position body extended base template Hscope.
  destruct Hscope as [Hshape [node [schema [field [Hnode [Hfield [Hschema Hview]]]]]]].
  inversion Hview; subst.
  set (compiled := P.compiled_field [P.leaf (P.instantiate template [length roster])] [base; body]).
  assert (Hcompile : P.compile_field base (P.ProjectScope (O.scope_domain schema) template)
    (C.ScopeRef (O.scope_domain schema) (length roster) body) = Some compiled).
  { simpl. now rewrite Nat.eqb_refl. }
  exists node, (O.scope_domain schema), (length roster), compiled. repeat split; try assumption.
  - exists node, (C.ScopeRef (O.scope_domain schema) (length roster) body). repeat split; try assumption.
    now apply P.scope_projection_is_lossless.
  - exists node, schema, (C.ScopeRef (O.scope_domain schema) (length roster) body). auto.
Qed.

Theorem checked_scope_readback_preserves_context_and_backward_reference :
  forall category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended,
  ScopeReadback category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended ->
  body < parent /\
  O.lexical_scope extended ambient = O.lexical_scope frames ambient ++ roster /\
  NoDup (map F.binder_identity (O.lexical_scope extended ambient)).
Proof.
  intros category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended [Hprojected Hscope].
  split; [eapply O.a_scope_at_an_admitted_field_uses_a_backward_body_reference; eauto|].
  destruct Hscope as [_ [node [schema [field [_ [_ [_ Hview]]]]]]].
  eapply O.a_scope_body_uses_exactly_the_extended_lexical_context; eauto.
Qed.

Lemma successful_typed_node_readback_decodes_the_same_ordered_fields : forall codecs layout canonical typed,
  A.decode_typed_node codecs layout canonical = Some typed ->
  A.decode_typed_fields codecs (A.adapter_fields layout) (C.node_fields canonical) =
    Some (A.typed_node_fields typed).
Proof.
  intros codecs layout [op fields] typed Hdecode.
  unfold A.decode_typed_node, A.reconstruct_typed_node in Hdecode. simpl in Hdecode.
  destruct (A.reconstruct_typed_op codecs (A.adapter_operator layout) (C.decode_op op)) as [typed_op|] eqn:Hop;
    [|discriminate].
  destruct (A.decode_typed_fields codecs (A.adapter_fields layout) fields) as [typed_fields|] eqn:Hfields;
    [|discriminate].
  inversion Hdecode; subst. exact Hfields.
Qed.

Theorem successful_typed_node_readback_retains_every_field_position :
  forall codecs layout canonical typed position field_layout field,
  A.decode_typed_node codecs layout canonical = Some typed ->
  nth_error (A.adapter_fields layout) position = Some field_layout ->
  nth_error (C.node_fields canonical) position = Some field ->
  exists typed_field,
    nth_error (A.typed_node_fields typed) position = Some typed_field /\
    A.decode_typed_field codecs field_layout field = Some typed_field.
Proof.
  intros codecs layout canonical typed position field_layout field Hdecode Hlayout Hfield.
  apply successful_typed_node_readback_decodes_the_same_ordered_fields in Hdecode.
  apply A.encode_decode_typed_fields in Hdecode.
  destruct (@A.encoded_fields_typed_nth_exists codecs (A.adapter_fields layout)
    (A.typed_node_fields typed) (C.node_fields canonical) position field Hdecode Hfield) as [typed_field Htyped].
  exists typed_field. split; [exact Htyped|].
  apply A.decode_encode_typed_field.
  eapply A.encoded_fields_preserve_nth; eauto.
Qed.

Theorem whole_node_readback_retains_its_typed_variable :
  forall codecs layout canonical typed position variable,
  A.decode_typed_node codecs layout canonical = Some typed ->
  nth_error (A.adapter_fields layout) position = Some A.LayoutVariable ->
  nth_error (C.node_fields canonical) position = Some (C.VariableField variable) ->
  nth_error (A.typed_node_fields typed) position = Some (A.TypedVariable variable).
Proof.
  intros codecs layout canonical typed position variable Hdecode Hlayout Hfield.
  destruct (successful_typed_node_readback_retains_every_field_position _ _ _ _ _ _ _ Hdecode Hlayout Hfield)
    as [typed_field [Hposition Htyped]].
  simpl in Htyped. inversion Htyped; subst. exact Hposition.
Qed.

Theorem whole_node_readback_retains_its_typed_scope :
  forall codecs layout canonical typed position domain arity body,
  A.decode_typed_node codecs layout canonical = Some typed ->
  nth_error (A.adapter_fields layout) position = Some (A.LayoutScope domain) ->
  nth_error (C.node_fields canonical) position = Some (C.ScopeRef domain arity body) ->
  nth_error (A.typed_node_fields typed) position = Some (A.TypedScope domain arity body).
Proof.
  intros codecs layout canonical typed position domain arity body Hdecode Hlayout Hfield.
  destruct (successful_typed_node_readback_retains_every_field_position _ _ _ _ _ _ _ Hdecode Hlayout Hfield)
    as [typed_field [Hposition Htyped]].
  simpl in Htyped. rewrite Nat.eqb_refl in Htyped. inversion Htyped; subst. exact Hposition.
Qed.

Theorem a_refused_field_codec_prevents_whole_node_reconstruction :
  forall codecs layout canonical typed position field_layout field,
  nth_error (A.adapter_fields layout) position = Some field_layout ->
  nth_error (C.node_fields canonical) position = Some field ->
  A.decode_typed_field codecs field_layout field = None ->
  A.decode_typed_node codecs layout canonical <> Some typed.
Proof.
  intros codecs layout canonical typed position field_layout field Hlayout Hfield Hfailed Hdecode.
  destruct (successful_typed_node_readback_retains_every_field_position _ _ _ _ _ _ _ Hdecode Hlayout Hfield)
    as [typed_field [Hposition Htyped]]. congruence.
Qed.

Theorem a_variable_leaf_with_extra_children_is_refused : forall base template actual child rest roots,
  P.decode_field base (P.ProjectVariable template)
    (P.compiled_field [P.machine_node actual (child :: rest) false] roots) = None.
Proof. intros. destruct roots as [|root [|extra tail]]; reflexivity. Qed.

Theorem a_scope_arity_leaf_with_extra_children_is_refused : forall base domain template actual child rest roots,
  P.decode_field base (P.ProjectScope domain template)
    (P.compiled_field [P.machine_node actual (child :: rest) false] roots) = None.
Proof. intros. destruct roots as [|root [|body [|extra tail]]]; reflexivity. Qed.

Theorem a_variable_leaf_with_malformed_payload_is_refused : forall base template bytes,
  P.decode_variable bytes = None ->
  P.decode_field base (P.ProjectVariable template)
    (P.compiled_field [P.leaf (P.instantiate template bytes)] [base]) = None.
Proof.
  intros base template bytes Hmalformed. simpl.
  rewrite P.decode_dynamic_instantiate, Nat.eqb_refl, Hmalformed. reflexivity.
Qed.

Theorem a_variable_leaf_with_a_different_template_discriminant_is_refused : forall base template actual,
  P.machine_discriminant template <> P.machine_discriminant actual ->
  P.decode_field base (P.ProjectVariable template) (P.compiled_field [P.leaf actual] [base]) = None.
Proof.
  intros base template actual Hdifferent. simpl. unfold P.decode_dynamic.
  apply Nat.eqb_neq in Hdifferent. now rewrite Hdifferent.
Qed.

Theorem a_scope_decoder_retains_its_declared_domain : forall base domain template compiled actual_domain arity body,
  P.decode_field base (P.ProjectScope domain template) compiled = Some (C.ScopeRef actual_domain arity body) ->
  actual_domain = domain.
Proof.
  intros base domain template [nodes roots] actual_domain arity body Hdecode.
  destruct nodes as [|[op children canonicalize] [|extra nodes]]; try discriminate.
  destruct children; try discriminate. destruct canonicalize; try discriminate.
  destruct roots as [|root [|target [|extra roots]]]; try discriminate.
  simpl in Hdecode. destruct (P.decode_dynamic template op) as [payload|]; [|discriminate].
  destruct payload as [|value [|extra payload]]; try discriminate.
  destruct (Nat.eqb base root); inversion Hdecode. reflexivity.
  all: destruct children; destruct canonicalize;
    destruct roots as [|root [|target [|extra_root roots]]]; discriminate.
Qed.

Theorem nonvariable_fields_do_not_acquire_lexical_reference_meaning :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference node field,
  nth_error arena parent = Some node -> nth_error (C.node_fields node) position = Some field ->
  (forall variable, field <> C.VariableField variable) ->
  ~ ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference node field Hnode Hfield Hrole Hreadback.
  apply variable_readback_retains_the_exact_canonical_variable in Hreadback.
  destruct Hreadback as [other [category [variable [Hother [Hvariable Hrest]]]]].
  assert (other = node) by congruence. subst other. apply (Hrole variable). congruence.
Qed.

Theorem structural_variable_readback_composes_with_whole_node_reconstruction :
  forall category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference codecs layout canonical typed contract literals,
  ReferenceReadback category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference ->
  nth_error arena parent = Some canonical ->
  A.decode_typed_node codecs layout canonical = Some typed ->
  nth_error (A.adapter_fields layout) position = Some A.LayoutVariable ->
  exists variable,
    P.decode_field base (P.ProjectVariable template) compiled = Some (C.VariableField variable) /\
    nth_error (A.typed_node_fields typed) position = Some (A.TypedVariable variable) /\
    T.RegisteredTyped sorts contract literals (O.lexical_scope frames ambient)
      (F.Bound reference) (F.binder_category reference).
Proof.
  intros category_sorts sorts maximum_depth frames ambient ambient_lookup arena schemas
    parent position base template compiled reference codecs layout canonical typed contract literals
    Hreadback Hcanonical Htyped Hlayout.
  pose proof Hreadback as Hfields. apply variable_readback_retains_the_exact_canonical_variable in Hfields.
  destruct Hfields as [node [category [variable [Hnode [Hfield [Hschema [Hdecode Hview]]]]]]].
  assert (node = canonical) by congruence. subst node. exists variable. split; [exact Hdecode|].
  split; [eapply whole_node_readback_retains_its_typed_variable; eauto|].
  eapply checked_variable_readback_derives_registered_typing; eauto.
Qed.

Theorem structural_scope_readback_composes_with_whole_node_reconstruction :
  forall category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended codecs layout canonical typed,
  ScopeReadback category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended ->
  nth_error arena parent = Some canonical ->
  A.decode_typed_node codecs layout canonical = Some typed ->
  nth_error (A.adapter_fields layout) position = Some (A.LayoutScope domain) ->
  nth_error (A.typed_node_fields typed) position = Some (A.TypedScope domain (length roster) body) /\
  O.lexical_scope extended ambient = O.lexical_scope frames ambient ++ roster /\ body < parent.
Proof.
  intros category_sorts sorts arena schemas limits frames ambient roster
    parent position base domain template compiled body extended codecs layout canonical typed
    Hreadback Hcanonical Htyped Hlayout.
  pose proof Hreadback as Hfields. apply checked_scope_readback_retains_the_exact_scope_field in Hfields.
  destruct Hfields as [node [schema [actual_domain [arity [Hnode [Hfield [Hschema [Hdecode Hview]]]]]]]].
  assert (node = canonical) by congruence. subst node.
  pose proof (a_scope_decoder_retains_its_declared_domain _ _ _ _ _ _ _ Hdecode) as Hdomain. subst actual_domain.
  pose proof (O.a_scope_view_preserves_its_exact_body_and_single_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Hview) as [_ [_ Harity]].
  subst arity. split; [eapply whole_node_readback_retains_its_typed_scope; eauto|].
  apply checked_scope_readback_preserves_context_and_backward_reference in Hreadback. tauto.
Qed.

Theorem the_existing_two_binder_witness_has_an_actual_projected_variable : forall base template,
  exists node variable compiled,
    nth_error O.example_reference_arena 0 = Some node /\
    nth_error (C.node_fields node) 0 = Some (C.VariableField variable) /\
    P.compile_field base (P.ProjectVariable template) (C.VariableField variable) = Some compiled /\
    ReferenceReadback O.example_category_sorts O.example_sorts 8 [O.example_two_binder_frame] [] (fun _ => None)
      O.example_reference_arena O.example_reference_schemas 0 0 base template compiled (F.binding 11 0).
Proof.
  intros. apply every_checked_variable_field_has_an_existing_projection_readback.
  exact O.the_two_binder_reference_body_selects_its_second_binding.
Qed.

Definition variable_node variable := C.node (C.core_op 0 0 0 None) [C.VariableField variable].
Definition variable_layout := A.semantic_adapter_layout (A.operator_layout 0 0 0 None) [A.LayoutVariable].
Definition typed_variable_node variable := A.typed_node (A.typed_op 0 0 0 None) [A.TypedVariable variable].

Theorem the_single_variable_node_has_an_actual_typed_round_trip : forall codecs variable,
  A.encode_typed_node codecs variable_layout (typed_variable_node variable) = Some (variable_node variable) /\
  A.decode_typed_node codecs variable_layout (variable_node variable) = Some (typed_variable_node variable).
Proof. intros. split; reflexivity. Qed.

Lemma the_single_variable_arena_has_backward_references : forall variable,
  C.well_formed_arena [variable_node variable].
Proof.
  intros variable index fields Hfields. destruct index; simpl in Hfields.
  - inversion Hfields; subst. constructor.
  - destruct index; discriminate.
Qed.

Theorem a_checked_variable_supplies_its_actual_declared_variable_field :
  forall maximum_depth frames ambient ambient_lookup variable reference,
  O.CheckedReferenceView O.example_category_sorts O.example_sorts maximum_depth frames ambient ambient_lookup
    0 variable reference ->
  O.ReferenceAt O.example_category_sorts O.example_sorts maximum_depth frames ambient ambient_lookup
    [variable_node variable] O.example_reference_schemas 0 0 reference.
Proof.
  intros maximum_depth frames ambient ambient_lookup variable reference Hview.
  split; [apply the_single_variable_arena_has_backward_references|].
  exists (variable_node variable), 0, variable.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact Hview].
Qed.

Theorem a_checked_variable_composes_actual_field_and_node_readback :
  forall maximum_depth frames ambient ambient_lookup variable reference base template codecs contract literals,
  O.CheckedReferenceView O.example_category_sorts O.example_sorts maximum_depth frames ambient ambient_lookup
    0 variable reference ->
  exists compiled,
    P.compile_field base (P.ProjectVariable template) (C.VariableField variable) = Some compiled /\
    ReferenceReadback O.example_category_sorts O.example_sorts maximum_depth frames ambient ambient_lookup
      [variable_node variable] O.example_reference_schemas 0 0 base template compiled reference /\
    A.decode_typed_node codecs variable_layout (variable_node variable) = Some (typed_variable_node variable) /\
    T.RegisteredTyped O.example_sorts contract literals (O.lexical_scope frames ambient)
      (F.Bound reference) (F.binder_category reference).
Proof.
  intros maximum_depth frames ambient ambient_lookup variable reference base template codecs contract literals Hview.
  pose proof (a_checked_variable_supplies_its_actual_declared_variable_field _ _ _ _ _ _ Hview) as Hat.
  destruct (every_checked_variable_field_has_an_existing_projection_readback _ _ _ _ _ _ _ _ _ _ _ base template Hat)
    as [node [decoded [compiled [Hnode [Hfield [Hcompile Hreadback]]]]]].
  simpl in Hnode. inversion Hnode; subst node. simpl in Hfield. inversion Hfield; subst decoded.
  exists compiled. split; [exact Hcompile|]. split; [exact Hreadback|].
  split; [exact (proj2 (the_single_variable_node_has_an_actual_typed_round_trip codecs variable))|].
  eapply O.a_checked_reference_has_its_registered_sort; eauto.
Qed.

Definition example_free_lookup : O.AmbientLookup := fun bytes =>
  if list_eq_dec Nat.eq_dec bytes [7; 8] then Some (F.binding 42 0) else None.

Lemma example_free_lookup_retains_full_identity_bytes : O.AmbientIdentityFaithful example_free_lookup.
Proof.
  intros left right left_reference right_reference Hleft Hright Hequal.
  unfold example_free_lookup in Hleft, Hright.
  destruct (list_eq_dec Nat.eq_dec left [7; 8]); [|discriminate].
  destruct (list_eq_dec Nat.eq_dec right [7; 8]); [|discriminate]. congruence.
Qed.

Lemma example_free_reference_has_a_checked_identity :
  O.CheckedReferenceView O.example_category_sorts O.example_sorts 8 [] [F.binding 42 0] example_free_lookup
    0 (C.FreeVariable [7; 8]) (F.binding 42 0).
Proof.
  split; [exact example_free_lookup_retains_full_identity_bytes|].
  split; [constructor; [simpl; tauto|constructor]|].
  apply O.reference_free; try reflexivity.
  - discriminate.
  - now left.
  - exact (proj1 O.example_domain_and_body_sorts_are_registered).
Qed.

Theorem a_free_identity_has_an_actual_projection_and_typed_readback : forall base template codecs,
  exists compiled,
    P.compile_field base (P.ProjectVariable template) (C.VariableField (C.FreeVariable [7; 8])) = Some compiled /\
    ReferenceReadback O.example_category_sorts O.example_sorts 8 [] [F.binding 42 0] example_free_lookup
      [variable_node (C.FreeVariable [7; 8])] O.example_reference_schemas 0 0 base template compiled (F.binding 42 0) /\
    A.decode_typed_node codecs variable_layout (variable_node (C.FreeVariable [7; 8])) =
      Some (typed_variable_node (C.FreeVariable [7; 8])) /\
    T.RegisteredTyped O.example_sorts (fun _ _ _ => False) (fun _ => None)
      [F.binding 42 0] (F.Bound (F.binding 42 0)) 0.
Proof.
  intros. exact (a_checked_variable_composes_actual_field_and_node_readback _ _ _ _ _ _ base template codecs
    (fun _ _ _ => False) (fun _ => None) example_free_reference_has_a_checked_identity).
Qed.

Lemma example_outer_reference_crosses_an_empty_frame :
  O.CheckedReferenceView O.example_category_sorts O.example_sorts 8
    [O.frame 0 []; O.example_two_binder_frame] [] (fun _ => None)
    0 (C.BoundVariable 1 1) (F.binding 11 0).
Proof.
  split; [unfold O.AmbientIdentityFaithful; intros; discriminate|].
  split.
  - change (NoDup [10; 11]). constructor; [simpl; intuition congruence|constructor; [simpl; tauto|constructor]].
  - eapply O.reference_bound with (selected := O.example_two_binder_frame); try reflexivity.
    + lia.
    + exact (proj1 O.example_domain_and_body_sorts_are_registered).
Qed.

Theorem an_outer_reference_across_an_empty_frame_has_actual_readback : forall base template codecs,
  exists compiled,
    P.compile_field base (P.ProjectVariable template) (C.VariableField (C.BoundVariable 1 1)) = Some compiled /\
    ReferenceReadback O.example_category_sorts O.example_sorts 8
      [O.frame 0 []; O.example_two_binder_frame] [] (fun _ => None)
      [variable_node (C.BoundVariable 1 1)] O.example_reference_schemas 0 0 base template compiled (F.binding 11 0) /\
    A.decode_typed_node codecs variable_layout (variable_node (C.BoundVariable 1 1)) =
      Some (typed_variable_node (C.BoundVariable 1 1)) /\
    T.RegisteredTyped O.example_sorts (fun _ _ _ => False) (fun _ => None)
      [F.binding 10 0; F.binding 11 0] (F.Bound (F.binding 11 0)) 0.
Proof.
  intros. exact (a_checked_variable_composes_actual_field_and_node_readback _ _ _ _ _ _ base template codecs
    (fun _ _ _ => False) (fun _ => None) example_outer_reference_crosses_an_empty_frame).
Qed.

Definition empty_scope_node := C.node (C.core_op 1 1 1 None) [C.ScopeRef 0 0 0].
Definition empty_scope_layout := A.semantic_adapter_layout (A.operator_layout 1 1 1 None) [A.LayoutScope 0].
Definition typed_empty_scope_node := A.typed_node (A.typed_op 1 1 1 None) [A.TypedScope 0 0 0].

Theorem an_empty_scope_has_an_actual_typed_round_trip : forall codecs,
  A.encode_typed_node codecs empty_scope_layout typed_empty_scope_node = Some empty_scope_node /\
  A.decode_typed_node codecs empty_scope_layout empty_scope_node = Some typed_empty_scope_node.
Proof. intros. split; reflexivity. Qed.

Theorem an_empty_scope_composes_actual_field_and_node_readback : forall base template codecs,
  exists compiled,
    P.compile_field base (P.ProjectScope 0 template) (C.ScopeRef 0 0 0) = Some compiled /\
    ScopeReadback O.example_category_sorts O.example_sorts (O.example_scope_arena 0)
      (O.example_scope_schemas (O.scope_schema 0 1 0 None)) (O.scope_limits 8 8)
      [] [] [] 1 0 base 0 template compiled 0 [O.frame 0 []] /\
    A.decode_typed_node codecs empty_scope_layout empty_scope_node = Some typed_empty_scope_node.
Proof.
  intros base template codecs.
  destruct (every_checked_scope_field_has_an_existing_projection_readback
    _ _ _ _ _ _ _ _ _ _ _ _ base template O.an_empty_multibinder_scope_is_constructively_admitted)
    as [node [domain [arity [compiled [Hnode [Hfield [Hcompile Hreadback]]]]]]].
  simpl in Hnode. inversion Hnode; subst node. simpl in Hfield. inversion Hfield; subst domain arity.
  exists compiled. split; [exact Hcompile|]. split; [exact Hreadback|].
  exact (proj2 (an_empty_scope_has_an_actual_typed_round_trip codecs)).
Qed.

Theorem projected_readback_cannot_supply_a_missing_body_slot : forall base template compiled reference,
  ~ ReferenceReadback O.example_category_sorts O.example_sorts 8 [O.frame 0 [F.binding 10 0]] [] (fun _ => None)
    O.example_reference_arena O.example_reference_schemas 0 0 base template compiled reference.
Proof.
  intros base template compiled reference [_ Hreference].
  exact (O.the_same_body_node_is_refused_under_a_frame_without_its_second_slot reference Hreference).
Qed.

End RewriteStructuralScopeReadback.
