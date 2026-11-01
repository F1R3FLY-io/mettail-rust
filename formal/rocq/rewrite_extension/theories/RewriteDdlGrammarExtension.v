From Stdlib Require Import List Bool PeanoNat Strings.String.
From IntegratedRewrite Require Import RewriteFamilyContext.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Module Context := RewriteFamilyContext.RewriteFamilyContext.

Module RewriteDdlGrammarExtension.

Inductive TypeAst :=
| Category (name : nat)
| Arrow (domain codomain : TypeAst)
| Multi (element : TypeAst)
| HashBag (element : TypeAst)
| SetType (element : TypeAst)
| ListType (element : TypeAst)
| RewriteType (element : TypeAst)
| MapType (key value : TypeAst)
| PathMapType (key value : TypeAst).

Fixpoint type_observation ast :=
  match ast with
  | Category name => Context.Atom name
  | Arrow domain codomain => Context.Arrow (type_observation domain) (type_observation codomain)
  | Multi element => Context.Unary 3 (type_observation element)
  | HashBag element => Context.Unary 0 (type_observation element)
  | SetType element => Context.Unary 1 (type_observation element)
  | ListType element => Context.Unary 2 (type_observation element)
  | RewriteType element => Context.Rewrite (type_observation element)
  | MapType key value => Context.Binary 0 (type_observation key) (type_observation value)
  | PathMapType key value => Context.Binary 1 (type_observation key) (type_observation value)
  end.

Inductive TypeObservation : TypeAst -> Context.Syntax -> Prop :=
| observe_category : forall name, TypeObservation (Category name) (Context.Atom name)
| observe_arrow : forall domain codomain first second,
    TypeObservation domain first -> TypeObservation codomain second ->
    TypeObservation (Arrow domain codomain) (Context.Arrow first second)
| observe_multi : forall element child, TypeObservation element child ->
    TypeObservation (Multi element) (Context.Unary 3 child)
| observe_bag : forall element child, TypeObservation element child ->
    TypeObservation (HashBag element) (Context.Unary 0 child)
| observe_set : forall element child, TypeObservation element child ->
    TypeObservation (SetType element) (Context.Unary 1 child)
| observe_list : forall element child, TypeObservation element child ->
    TypeObservation (ListType element) (Context.Unary 2 child)
| observe_rewrite : forall element child, TypeObservation element child ->
    TypeObservation (RewriteType element) (Context.Rewrite child)
| observe_map : forall key value first second,
    TypeObservation key first -> TypeObservation value second ->
    TypeObservation (MapType key value) (Context.Binary 0 first second)
| observe_pathmap : forall key value first second,
    TypeObservation key first -> TypeObservation value second ->
    TypeObservation (PathMapType key value) (Context.Binary 1 first second).

Theorem every_recursive_type_has_its_exact_constructor_observation : forall ast,
  TypeObservation ast (type_observation ast).
Proof. induction ast; simpl; constructor; assumption. Qed.

Theorem recursive_type_observations_have_no_alternative_payload : forall ast value,
  TypeObservation ast value -> value = type_observation ast.
Proof. intros ast value H. induction H; simpl; congruence. Qed.

Theorem complete_type_observations_are_injective : forall first second,
  type_observation first = type_observation second -> first = second.
Proof.
  induction first; intros second H; destruct second; simpl in H; try discriminate;
    injection H; intros; f_equal; auto.
Qed.

Inductive ShallowType := ShallowCategory (name : nat) | ShallowBag (name : nat)
  | ShallowSet (name : nat) | ShallowList (name : nat).

Definition embed_shallow value := match value with
| ShallowCategory name => Category name | ShallowBag name => HashBag (Category name)
| ShallowSet name => SetType (Category name) | ShallowList name => ListType (Category name) end.

Definition shallow_observation value := match value with
| ShallowCategory name => Context.Atom name | ShallowBag name => Context.Unary 0 (Context.Atom name)
| ShallowSet name => Context.Unary 1 (Context.Atom name) | ShallowList name => Context.Unary 2 (Context.Atom name) end.

Theorem existing_shallow_types_keep_their_exact_observation : forall value,
  type_observation (embed_shallow value) = shallow_observation value.
Proof. destruct value; reflexivity. Qed.

Definition ContextBindings := list (nat * TypeAst).
Definition FreshnessClauses := list (nat * nat).

Inductive Part :=
| Literal (text : string)
| Name (identity : nat)
| TypeName (identity : nat)
| TypeKeyword (text : string)
| TheoryChild (identity : nat)
| RuleChild (identity : nat)
| TypeChild (ast : TypeAst)
| ContextChildren (bindings : ContextBindings)
| FreshnessChildren (clauses : FreshnessClauses).

Definition type_parts ast := match ast with
| Category name => [TypeName name]
| Arrow domain codomain => [Literal "["; TypeChild domain; Literal "->"; TypeChild codomain; Literal "]"]
| Multi element => [TypeChild element; Literal "*"]
| HashBag element => [TypeKeyword "HashBag"; Literal "("; TypeChild element; Literal ")"]
| SetType element => [TypeKeyword "Set"; Literal "("; TypeChild element; Literal ")"]
| ListType element => [TypeKeyword "List"; Literal "("; TypeChild element; Literal ")"]
| RewriteType element => [TypeKeyword "Rewrite"; Literal "("; TypeChild element; Literal ")"]
| MapType key value => [TypeKeyword "Map"; Literal "("; TypeChild key; Literal ","; TypeChild value; Literal ")"]
| PathMapType key value => [TypeKeyword "PathMap"; Literal "("; TypeChild key; Literal ","; TypeChild value; Literal ")"]
end.

Inductive TypeReading : list Part -> TypeAst -> Prop :=
| read_category : forall name, TypeReading [TypeName name] (Category name)
| read_arrow : forall domain codomain,
    TypeReading [Literal "["; TypeChild domain; Literal "->"; TypeChild codomain; Literal "]"]
      (Arrow domain codomain)
| read_multi : forall element, TypeReading [TypeChild element; Literal "*"] (Multi element)
| read_bag : forall element,
    TypeReading [TypeKeyword "HashBag"; Literal "("; TypeChild element; Literal ")"] (HashBag element)
| read_set : forall element,
    TypeReading [TypeKeyword "Set"; Literal "("; TypeChild element; Literal ")"] (SetType element)
| read_list : forall element,
    TypeReading [TypeKeyword "List"; Literal "("; TypeChild element; Literal ")"] (ListType element)
| read_rewrite : forall element,
    TypeReading [TypeKeyword "Rewrite"; Literal "("; TypeChild element; Literal ")"] (RewriteType element)
| read_map : forall key value,
    TypeReading [TypeKeyword "Map"; Literal "("; TypeChild key; Literal ","; TypeChild value; Literal ")"]
      (MapType key value)
| read_pathmap : forall key value,
    TypeReading [TypeKeyword "PathMap"; Literal "("; TypeChild key; Literal ","; TypeChild value; Literal ")"]
      (PathMapType key value).

Theorem every_existing_type_production_has_an_exact_reading : forall ast,
  TypeReading (type_parts ast) ast.
Proof. destruct ast; constructor. Qed.

Theorem type_readings_preserve_exact_keyword_and_ordered_children : forall parts ast,
  TypeReading parts ast -> parts = type_parts ast /\ TypeObservation ast (type_observation ast).
Proof. intros parts ast H. split; [destruct H; reflexivity|apply every_recursive_type_has_its_exact_constructor_observation]. Qed.

Theorem arrow_reading_cannot_omit_its_closing_bracket : forall domain codomain,
  ~ TypeReading [Literal "["; TypeChild domain; Literal "->"; TypeChild codomain] (Arrow domain codomain).
Proof. intros domain codomain H. inversion H. Qed.

Theorem applied_type_keywords_cannot_be_substituted : forall element,
  ~ TypeReading [TypeKeyword "Set"; Literal "("; TypeChild element; Literal ")"] (HashBag element).
Proof. intros element H. inversion H. Qed.

Definition base_parts base := match base with None => [] | Some value => [TheoryChild value] end.

Record GraphAst := graph_ast {
  graph_base : option nat;
  graph_header : option (nat * nat);
  graph_rules : list nat
}.

Inductive GraphReading : list Part -> GraphAst -> Prop :=
| read_unnamed_graph : forall base rules,
    GraphReading
      (base_parts base ++ [Literal "Rewrites"; Literal "{"] ++ map RuleChild rules ++ [Literal "}"])
      (graph_ast base None rules)
| read_named_graph : forall base name endpoint rules,
    GraphReading
      (base_parts base ++ [Literal "Rewrites"; Name name; Literal "("; Name endpoint;
        Literal ")"; Literal "{"] ++ map RuleChild rules ++ [Literal "}"])
      (graph_ast base (Some (name, endpoint)) rules).

Definition graph_parts ast :=
  base_parts (graph_base ast) ++
  (match graph_header ast with
   | None => [Literal "Rewrites"; Literal "{"]
   | Some (name, endpoint) => [Literal "Rewrites"; Name name; Literal "("; Name endpoint; Literal ")"; Literal "{"]
   end) ++ map RuleChild (graph_rules ast) ++ [Literal "}"].

Theorem every_graph_production_has_its_exact_source_reading : forall ast,
  GraphReading (graph_parts ast) ast.
Proof. intros [base [[name endpoint]|] rules]; constructor. Qed.

Theorem graph_reading_retains_every_mandatory_field : forall parts ast,
  GraphReading parts ast -> parts = graph_parts ast.
Proof. intros parts ast H. destruct H; reflexivity. Qed.

Theorem graph_reading_requires_its_closing_delimiter : forall parts ast,
  GraphReading parts ast -> last parts (Literal "") = Literal "}".
Proof.
  intros parts ast H. apply graph_reading_retains_every_mandatory_field in H.
  rewrite H. unfold graph_parts. repeat rewrite app_assoc. apply last_last.
Qed.

Theorem missing_graph_closing_delimiter_has_no_reading : forall parts ast,
  last parts (Literal "") <> Literal "}" -> ~ GraphReading parts ast.
Proof. intros parts ast Hmissing Hreading. apply Hmissing. eapply graph_reading_requires_its_closing_delimiter. exact Hreading. Qed.

Theorem named_graph_headers_do_not_resolve_or_change_endpoints : forall base name endpoint rules,
  graph_header (graph_ast base (Some (name, endpoint)) rules) = Some (name, endpoint) /\
  graph_base (graph_ast base (Some (name, endpoint)) rules) = base /\
  graph_rules (graph_ast base (Some (name, endpoint)) rules) = rules.
Proof. intros; repeat split; reflexivity. Qed.

Theorem graph_rule_occurrences_retain_order_and_duplicates : forall rules index rule,
  nth_error rules index = Some rule -> nth_error (map RuleChild rules) index = Some (RuleChild rule).
Proof. intros rules index rule H. rewrite nth_error_map, H. reflexivity. Qed.

Inductive BindingAst := PlainBinding (name : nat) (ty : TypeAst)
  | BinderBinding (binder body : nat) (ty : TypeAst).

Inductive BindingReading : list Part -> BindingAst -> Prop :=
| read_plain_binding : forall name ty,
    BindingReading [Name name; Literal ":"; TypeChild ty] (PlainBinding name ty)
| read_binder_binding : forall binder body ty,
    BindingReading [Literal "^"; Name binder; Literal "."; Name body; Literal ":"; TypeChild ty]
      (BinderBinding binder body ty).

Definition binding_type ast := match ast with
| PlainBinding _ ty | BinderBinding _ _ ty => ty end.

Theorem full_recursive_types_remain_available_in_both_binding_forms : forall name binder body ty,
  BindingReading [Name name; Literal ":"; TypeChild ty] (PlainBinding name ty) /\
  BindingReading [Literal "^"; Name binder; Literal "."; Name body; Literal ":"; TypeChild ty]
    (BinderBinding binder body ty) /\
  TypeObservation (binding_type (PlainBinding name ty)) (type_observation ty) /\
  TypeObservation (binding_type (BinderBinding binder body ty)) (type_observation ty).
Proof. intros; repeat split; try constructor; apply every_recursive_type_has_its_exact_constructor_observation. Qed.

Theorem binder_transport_does_not_erase_domain_or_body_types : forall binder body domain codomain,
  type_observation (binding_type (BinderBinding binder body (Arrow domain codomain))) =
    Context.Arrow (type_observation domain) (type_observation codomain).
Proof. reflexivity. Qed.

Record EquationAst := equation_ast {
  equation_context : option (nat * ContextBindings);
  equation_freshness : option FreshnessClauses;
  equation_left : nat;
  equation_right : nat
}.

Definition context_parts context := match context with
| None => []
| Some (name, bindings) => [Name name; Literal "("; ContextChildren bindings; Literal ")"; Literal ":"] end.

Definition freshness_parts freshness := match freshness with
| None => [] | Some clauses => [FreshnessChildren clauses] end.

Definition equation_parts ast := context_parts (equation_context ast) ++
  freshness_parts (equation_freshness ast) ++
  [RuleChild (equation_left ast); Literal "=="; RuleChild (equation_right ast); Literal ";"].

Inductive EquationReading : list Part -> EquationAst -> Prop :=
| read_direct_equation : forall left right,
    EquationReading [RuleChild left; Literal "=="; RuleChild right; Literal ";"]
      (equation_ast None None left right)
| read_conditional_equation : forall first rest left right,
    EquationReading [FreshnessChildren (first :: rest); RuleChild left; Literal "=="; RuleChild right; Literal ";"]
      (equation_ast None (Some (first :: rest)) left right)
| read_typed_direct_equation : forall name context left right,
    EquationReading
      ([Name name; Literal "("; ContextChildren context; Literal ")"; Literal ":"] ++
       [RuleChild left; Literal "=="; RuleChild right; Literal ";"])
      (equation_ast (Some (name, context)) None left right)
| read_typed_conditional_equation : forall name context first rest left right,
    EquationReading
      ([Name name; Literal "("; ContextChildren context; Literal ")"; Literal ":"] ++
       [FreshnessChildren (first :: rest); RuleChild left; Literal "=="; RuleChild right; Literal ";"])
      (equation_ast (Some (name, context)) (Some (first :: rest)) left right).

Theorem equation_readings_preserve_context_freshness_and_both_endpoints : forall parts ast,
  EquationReading parts ast -> parts = equation_parts ast.
Proof. intros parts ast H. destruct H; reflexivity. Qed.

Theorem empty_explicit_freshness_cannot_replace_the_direct_branch : forall parts context left right,
  ~ EquationReading parts (equation_ast context (Some []) left right).
Proof. intros parts context left right H. inversion H. Qed.

Theorem equation_readings_retain_the_existing_terminator : forall parts ast,
  EquationReading parts ast -> last parts (Literal "") = Literal ";".
Proof. intros parts ast H. destruct H; reflexivity. Qed.

Theorem missing_equation_terminator_has_no_reading : forall parts ast,
  last parts (Literal "") <> Literal ";" -> ~ EquationReading parts ast.
Proof. intros parts ast Hmissing Hreading. apply Hmissing. eapply equation_readings_retain_the_existing_terminator. exact Hreading. Qed.

Definition context_observation (bindings : ContextBindings) :=
  map (fun item => (fst item, type_observation (snd item))) bindings.

Theorem equation_context_occurrences_preserve_names_types_and_order : forall bindings index name ty,
  nth_error bindings index = Some (name, ty) ->
  nth_error (context_observation bindings) index = Some (name, type_observation ty).
Proof. intros bindings index name ty H. unfold context_observation. rewrite nth_error_map, H. reflexivity. Qed.

Inductive LegacyReading : list Part -> Prop :=
| legacy_graph : forall base rules,
    LegacyReading (graph_parts (graph_ast base None rules))
| legacy_plain_binding : forall name ty,
    LegacyReading [Name name; Literal ":"; TypeChild (embed_shallow ty)]
| legacy_binder : forall binder body domain codomain,
    LegacyReading [Literal "^"; Name binder; Literal "."; Name body; Literal ":";
      TypeChild (Arrow (Category domain) (Category codomain))]
| legacy_equation : forall left right,
    LegacyReading (equation_parts (equation_ast None None left right))
| legacy_conditional_equation : forall first rest left right,
    LegacyReading (equation_parts (equation_ast None (Some (first :: rest)) left right)).

Definition ExtendedReading parts :=
  (exists ast, GraphReading parts ast) \/
  (exists ast, BindingReading parts ast) \/
  (exists ast, EquationReading parts ast).

Theorem each_legacy_branch_retains_its_existing_reading : forall parts,
  LegacyReading parts -> ExtendedReading parts.
Proof.
  intros parts H. destruct H; unfold ExtendedReading.
  - left. eexists. apply every_graph_production_has_its_exact_source_reading.
  - right; left. eexists. constructor.
  - right; left. eexists. constructor.
  - right; right. eexists. constructor.
  - right; right. eexists. constructor.
Qed.

Definition existing_literals : list string :=
  ["Rewrites"; "{"; "}"; "("; ")"; ":"; "^"; "."; "=="; ";"].

Definition is_existing_part part := match part with
| Literal spelling => In spelling existing_literals | _ => True end.

Lemma all_existing_base_parts : forall base, Forall is_existing_part (base_parts base).
Proof. intros [base|]; repeat constructor. Qed.

Lemma all_existing_rule_parts : forall rules, Forall is_existing_part (map RuleChild rules).
Proof. induction rules; simpl; repeat constructor; auto. Qed.

Theorem outer_productions_use_only_existing_literal_spellings : forall parts,
  ExtendedReading parts -> Forall is_existing_part parts.
Proof.
  intros parts [[ast Hgraph]|[[ast Hbinding]|[ast Hequation]]].
  - destruct Hgraph; repeat rewrite Forall_app; repeat split;
      try apply all_existing_base_parts; try apply all_existing_rule_parts;
      repeat (apply Forall_cons; [cbn; auto 12|]); constructor.
  - destruct Hbinding; repeat (apply Forall_cons; [cbn; auto 12|]); constructor.
  - destruct Hequation; repeat (apply Forall_cons; [cbn; auto 12|]); constructor.
Qed.

Example stored_transformer_keeps_both_rewrite_type_children : forall proc,
  type_observation (Arrow (RewriteType (Category proc)) (RewriteType (Category proc))) =
    Context.Arrow (Context.Rewrite (Context.Atom proc)) (Context.Rewrite (Context.Atom proc)).
Proof. reflexivity. Qed.

Example nested_rewrite_and_function_types_retain_every_level : forall name proc,
  type_observation (Arrow (Category name)
    (Arrow (RewriteType (Category proc)) (RewriteType (RewriteType (Category proc))))) =
    Context.Arrow (Context.Atom name)
      (Context.Arrow (Context.Rewrite (Context.Atom proc))
        (Context.Rewrite (Context.Rewrite (Context.Atom proc)))).
Proof. reflexivity. Qed.

Example bare_and_applied_constructor_names_remain_distinct : forall name child,
  type_observation (Category name) <> type_observation (RewriteType child) /\
  type_observation (Category name) <> type_observation (MapType child child).
Proof. intros; split; discriminate. Qed.

Example postfix_multi_position_remains_distinct : forall domain codomain,
  type_observation (Multi (Arrow domain codomain)) <>
    type_observation (Arrow domain (Multi codomain)).
Proof. intros; discriminate. Qed.

Example named_higher_graph_reading_is_inhabited : forall graph endpoint first second,
  GraphReading
    [Literal "Rewrites"; Name graph; Literal "("; Name endpoint; Literal ")"; Literal "{";
      RuleChild first; RuleChild second; Literal "}"]
    (graph_ast None (Some (graph, endpoint)) [first; second]).
Proof. intros. exact (read_named_graph None graph endpoint [first; second]). Qed.

Example typed_scope_equation_reading_is_inhabited : forall label p q proc name left right,
  let context := [(p, Category proc); (q, Arrow (Category name) (Category proc))] in
  EquationReading
    [Name label; Literal "("; ContextChildren context; Literal ")"; Literal ":";
      RuleChild left; Literal "=="; RuleChild right; Literal ";"]
    (equation_ast (Some (label, context)) None left right).
Proof. intros. constructor. Qed.

End RewriteDdlGrammarExtension.
