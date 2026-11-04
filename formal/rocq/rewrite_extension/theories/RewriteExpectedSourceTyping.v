From Stdlib Require Import List PeanoNat Lia Strings.String.
From IntegratedRewrite Require Import RewriteExpectedScopeTyping.
Import ListNotations.
Module U := RewriteSourceBoundTyping.RewriteSourceBoundTyping.
Module X := RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.
Module B := RewriteSourceBoundTyping.B.
Module Fields := RewriteSourceBoundTyping.Fields.
Module Q := RewriteSourceBoundTyping.Q.
Module O := RewriteSourceBoundTyping.O.
Module G := RewriteSourceBoundTyping.G.
Module C := RewriteSourceBoundTyping.C.
Module F := RewriteSourceBoundTyping.F.
Module D := RewriteSourceBoundTyping.D.
Module T := RewriteSourceBoundTyping.T.
Module Bytes := RewriteSourceBoundTyping.Bytes.
Module Bridge := RewriteSourceBoundTyping.Bridge.
Module R := RewriteSourceBoundTyping.R.
Module A := RewriteFieldOccurrences.A.

Module RewriteExpectedSourceTyping.

Section Source.
Context {Source Category Variant Entry Grammar Bindings : Type}.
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
Variable sorts : Source -> D.Sorts.

Definition SelectedBoundRow := @B.BoundRow Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature.

Variable ambient_carriers : Source -> X.AmbientCarriers.

Record VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup : Prop := {
  variable_source_row : SelectedBoundRow source ci ordinal ri category variant entry row;
  variable_context_signature : Q.context_signature (context source) = signature source;
  variable_raw_kind : source_kind variant = B.Var;
  variable_complete_schema : Q.signature_fields row = [Q.SchemaVariable (G.layout_category (Q.signature_layout row))];
  variable_absent_schema_payload : Q.signature_payload_schema row = None;
  variable_absent_main_payload : C.core_payload (C.node_op (snd canonical_source)) = None;
  variable_complete_fields : C.node_fields (snd canonical_source) = [C.VariableField variable];
  variable_field_carrier : Fields.FieldCarrierAt (context source) (nodes source) (codecs source) (category_sort source) (sorts source)
    limits frames ambient [] parent 0 canonical_source ri row projection
    (Q.SchemaVariable (G.layout_category (Q.signature_layout row))) (C.VariableField variable) (G.TypedVariable variable) frames;
  variable_same_ambient : X.ambient_bindings (ambient_carriers source) = ambient;
  variable_reference_view : X.ExpectedReference (sorts source) maximum_depth frames (ambient_carriers source) ambient_lookup
    (G.layout_category (Q.signature_layout row)) variable reference expected;
  variable_whole_decode : G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) =
    Some (G.typed_node (G.typed_op (G.layout_category (Q.signature_layout row))
      (G.layout_constructor (Q.signature_layout row)) (G.layout_discriminant (Q.signature_layout row)) None) [G.TypedVariable variable])
}.

Theorem selected_source_variable_retains_its_root_binding_and_expected_sort :
  forall source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup contract literals,
  VariableAt source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup ->
  nth_error (nodes source) parent = Some canonical_source /\
  F.binder_category reference = expected /\
  T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient) (F.Bound reference) expected.
Proof.
  intros source ci ordinal ri category variant entry row projection parent canonical_source variable reference expected
    limits maximum_depth frames ambient ambient_lookup contract literals Hsource.
  destruct Hsource as [Hrow Hsignature Hkind Hschema Hpayload Hmain Hfields Hcarrier Hambient Hreference Hdecode].
  pose proof Hcarrier as [[Hroot]].
  split; [exact Hroot|]. split; [exact (proj1 (proj2 Hreference))|].
  rewrite <- Hambient. eapply X.expected_reference_derives_typing_from_its_binding. exact Hreference.
Qed.

Context {Field : Type}.
Variable reconstruction_plan : Source -> Category -> Entry -> option R.ConstructorPlan.
Variable descriptors : Source -> list R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.

Definition SelectedSourceBinder := @Bridge.SourceBinder Source Category Variant Entry Field
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload
  reconstruction_plan signature descriptors raw_scope_names raw_prefix_fields entry_prefix_fields source_field_action source_field_schema
  all_fields_invertible.

Record UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
    function_sort domain_sort body_sort limits frames ambient extended : Prop := {
  unary_source_binder : SelectedSourceBinder source ci ordinal ri category variant entry row descriptor
    domain_name body_name actions schemas body_tag schema R.SingleBinder;
  unary_context_signature : Q.context_signature (context source) = signature source;
  unary_raw_kind : source_kind variant = B.Binder;
  unary_complete_fields : C.node_fields (snd canonical_source) = prefix_fields ++ [C.ScopeRef domain arity body];
  unary_prefix_length : List.length prefix_fields = List.length actions;
  unary_selected_field : Fields.SelectedField (context source) (nodes source) (codecs source)
    parent (List.length actions) canonical_source ri row projection
    (Q.SchemaScope schema) (C.ScopeRef domain arity body) (G.TypedScope domain arity body);
  unary_expected_scope : X.ExpectedUnaryScope (sorts source) (map snd (nodes source)) schema limits frames ambient reference
    (C.ScopeRef domain arity body) body extended function_sort domain_sort body_sort;
  unary_whole_decode : exists typed_prefix typed_operator,
    G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row) (snd canonical_source) =
      Some (G.typed_node typed_operator (typed_prefix ++ [G.TypedScope domain arity body])) /\
    List.length typed_prefix = List.length actions
}.

Theorem selected_scope_uses_its_actual_earlier_body :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
    function_sort domain_sort body_sort limits frames ambient extended,
  UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
    function_sort domain_sort body_sort limits frames ambient extended ->
  nth_error (nodes source) parent = Some canonical_source /\ body < parent.
Proof.
  intros source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
    function_sort domain_sort body_sort limits frames ambient extended Hsource.
  destruct Hsource as [_ _ _ _ _ Hselected].
  destruct Hselected as [Hroot _ _ _ _ _ [_ Hreferences]].
  split; [exact Hroot|].
  pose proof (A.typed_field_references_are_exact_ordered_backward_references _ _ _ _ _ _ _ Hreferences) as Hbefore.
  inversion Hbefore. assumption.
Qed.

Theorem selected_source_scope_derives_typing_from_its_earlier_body :
  forall source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
    function_sort domain_sort body_sort limits frames ambient extended body_value contract literals
    (interpret : list O.Frame -> nat -> F.Value -> nat -> Prop),
  UnaryScopeAt source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
    function_sort domain_sort body_sort limits frames ambient extended ->
  (forall child_frames child value expected, child < parent -> interpret child_frames child value expected ->
    T.RegisteredTyped (sorts source) contract literals (O.lexical_scope child_frames ambient) value expected) ->
  interpret extended body body_value body_sort ->
  T.RegisteredTyped (sorts source) contract literals (O.lexical_scope frames ambient)
    (F.Bind [reference] body_value) function_sort.
Proof.
  intros source ci ordinal ri category variant entry row projection descriptor parent canonical_source
    domain_name body_name actions schemas body_tag schema prefix_fields domain arity body reference
    function_sort domain_sort body_sort limits frames ambient extended body_value contract literals interpret
    Hsource Hrecursive Hbody.
  pose proof Hsource as Hlocation.
  apply selected_scope_uses_its_actual_earlier_body in Hlocation.
  destruct Hlocation as [_ Hbefore].
  destruct Hsource as [_ _ _ _ _ _ Hscope].
  eapply X.expected_scope_types_only_its_declared_body; [exact Hscope|].
  eapply Hrecursive; eauto.
Qed.

End Source.

End RewriteExpectedSourceTyping.
