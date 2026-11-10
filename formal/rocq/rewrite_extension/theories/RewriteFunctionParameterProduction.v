From Stdlib Require Import List String Bool.
From PrattailWpdaRuntime Require Import TermContextItemsProjection BinderRuleProjection.
From PrattailWpdaRuntime Require Import AuthoredRuleStoreProjection AuthoredRuleCaptureProjection.
From FunctionCarrier Require Import RewriteFunctionCarrierSelection.
Import ListNotations.
Open Scope string_scope.
Module C := TermContextItemsProjection.TermContextItemsProjection.
Module B := BinderRuleProjection.BinderRuleProjection.
Module O := BinderRuleProjection.BinderRuleProjection.O.
Module T := BinderRuleProjection.BinderRuleProjection.T.
Module M := RewriteFunctionCarrierSelection.M.
Module A := RewriteFunctionCarrierSelection.RewriteFunctionCarrierSelection.

Module RewriteFunctionParameterProduction.
Section Producer.
Variable source : C.Source.
Variable reader : B.Reader.
Variable probes : C.Probes.
Variable value_root : nat -> nat.
Variable value_category : nat -> option nat.

Definition term_output category :=
  (C.nt source category, O.Simple (B.spelling reader category), category).
Definition collection_output kind category separator :=
  (C.Coll kind category separator, O.Collection (B.spelling reader category) kind, category).

Definition ordinary_output original :=
  match value_category original with
  | Some category => Some (term_output category)
  | None =>
      let root := value_root original in
      match C.collection probes root with
      | Some (kind, child) =>
          match value_category child with
          | Some category => Some (collection_output kind category "|")
          | None => None end
      | None => match C.map_type probes root with
        | Some (key, value) =>
            match value_category key, value_category value with
            | Some key_category, Some value_category =>
                if C.names_equal source key_category value_category
                then Some (collection_output (C.hash_map_kind source) value_category ",")
                else None
            | _, _ => None end
        | None => None end
      end
  end.

Definition append_ordinary original buffer :=
  match ordinary_output original with
  | Some (item, _, _) => Some (C.emit buffer [item] [])
  | None => None end.

Definition mark_optional leaf declarations :=
  if T.is_optional leaf
  then B.insert_optional (B.spelling reader (B.leaf_name leaf)) declarations
  else declarations.

Definition accepted_parameter kind :=
  match kind with O.Collection _ tag => B.accepted_collection tag | _ => true end.

Definition register_ordinary leaf declarations :=
  let marked := mark_optional leaf declarations in
  match T.kind leaf with
  | T.LSimple _ name original =>
      match ordinary_output original with
      | Some (_, kind, category) =>
          if accepted_parameter kind then B.Registered
            (B.insert_binding (B.spelling reader name) kind
              (B.append_category (B.spelling reader category) marked))
          else B.RegistrationRejected marked
      | None => B.RegistrationRejected marked end
  | _ => B.RegistrationRejected marked end.

Theorem selected_value_emits_one_category_without_a_binding :
  forall original category buffer,
  value_category original = Some category ->
  ordinary_output original = Some (term_output category) /\
  append_ordinary original buffer = Some (C.emit buffer [C.nt source category] []) /\
  C.bindings (C.emit buffer [C.nt source category] []) = C.bindings buffer.
Proof.
  intros original category buffer Hvalue.
  assert (Houtput : ordinary_output original = Some (term_output category)).
  { unfold ordinary_output. now rewrite Hvalue. }
  split; [exact Houtput|]. split; [unfold append_ordinary; now rewrite Houtput|reflexivity].
Qed.

Theorem collection_output_retains_the_observed_kind_and_child_category :
  forall original kind child category,
  value_category original = None ->
  C.collection probes (value_root original) = Some (kind, child) ->
  value_category child = Some category ->
  ordinary_output original = Some (collection_output kind category "|").
Proof. intros. unfold ordinary_output. now rewrite H, H0, H1. Qed.

Theorem keyed_output_requires_both_original_child_categories :
  forall original key value key_category result_category,
  value_category original = None ->
  C.collection probes (value_root original) = None ->
  C.map_type probes (value_root original) = Some (key, value) ->
  value_category key = Some key_category -> value_category value = Some result_category ->
  C.names_equal source key_category result_category = true ->
  ordinary_output original = Some (collection_output (C.hash_map_kind source) result_category ",").
Proof. intros. unfold ordinary_output. now rewrite H, H0, H1, H2, H3, H4. Qed.

Theorem registration_preserves_optional_and_binding_state :
  forall leaf position name original declarations item kind category,
  T.kind leaf = T.LSimple position name original ->
  ordinary_output original = Some (item, kind, category) ->
  accepted_parameter kind = true ->
  exists registered,
    register_ordinary leaf declarations = B.Registered registered /\
    B.lookup (B.parameter_map registered) (B.spelling reader name) = Some kind /\
    B.has_binder registered = B.has_binder declarations /\
    B.is_multi registered = B.is_multi declarations /\
    B.body_cat registered = B.body_cat declarations /\
    B.optional_params registered = B.optional_params (mark_optional leaf declarations) /\
    B.param_cats registered = (B.param_cats declarations ++ [B.spelling reader category])%list.
Proof.
  intros leaf position name original declarations item kind category Hleaf Houtput Hkind.
  unfold register_ordinary. rewrite Hleaf, Houtput, Hkind.
  eexists. split; [reflexivity|]. split.
  - apply B.duplicate_binding_is_last_wins.
  - unfold mark_optional. destruct (T.is_optional leaf); cbn; repeat split; reflexivity.
Qed.

Theorem refused_value_cannot_publish_a_partial_item : forall original buffer,
  ordinary_output original = None -> append_ordinary original buffer = None.
Proof. intros. unfold append_ordinary. now rewrite H. Qed.

Theorem selected_category_has_an_actual_source_origin : forall head_at original category,
  (forall handle result, value_category handle = Some result -> A.CarrierRun head_at handle (Some result)) ->
  value_category original = Some category ->
  exists path terminal,
    RewriteFunctionCarrierSelection.M.DescendantAt head_at original path terminal /\
    head_at terminal = RewriteFunctionCarrierSelection.M.BaseHead category.
Proof.
  intros head_at original category Hlookup Hvalue.
  eapply A.successful_carrier_walk_retains_its_source_category;
    [apply Hlookup; exact Hvalue|reflexivity].
Qed.

Definition scope_body codomain :=
  match value_category codomain with
  | Some category => [C.nt source category]
  | None => [] end.

Definition scope_body_category original :=
  match C.arrow probes original with
  | Some (_, codomain) => value_category codomain
  | None => None end.

Theorem authored_scope_retains_its_codomain_and_binding_indices :
  forall original domain codomain category buffer domain_items domain_trace,
  C.arrow probes original = Some (domain, codomain) ->
  value_category codomain = Some category ->
  scope_body_category original = Some category /\
  scope_body codomain = [C.nt source category] /\
  C.bindings (C.append_abstraction buffer original
    (domain_items, domain_trace) (scope_body codomain, [])) =
    (C.bindings buffer ++ [(List.length (C.items buffer),
      [List.length (C.items buffer ++ domain_items)])])%list.
Proof.
  intros original domain codomain category buffer domain_items domain_trace Harrow Hcategory.
  split; [unfold scope_body_category; now rewrite Harrow|].
  unfold scope_body. rewrite Hcategory. split; reflexivity.
Qed.

Variable category_id : nat -> option nat.

Definition canonical_category original (full_type : RewriteMacroExtensionTransport.D.TypeAst) :=
  match value_category original with
  | Some name => match category_id name with
      | Some id => Some (original, full_type, C.nt source id)
      | None => None end
  | None => None end.

Theorem canonical_category_retains_the_original_complete_type :
  forall head_at original full_type name id,
  M.TypeAt head_at original full_type ->
  value_category original = Some name -> category_id name = Some id ->
  canonical_category original full_type = Some (original, full_type, C.nt source id) /\
  M.TypeAt head_at original full_type.
Proof. intros. split; [unfold canonical_category; now rewrite H0, H1|assumption]. Qed.

Theorem absent_category_cannot_become_an_identifier_capture :
  forall original full_type name,
  value_category original = Some name -> category_id name = None ->
  canonical_category original full_type = None.
Proof. intros. unfold canonical_category. now rewrite H, H0. Qed.

Theorem admitted_arrow_emits_its_selected_real_category :
  forall head_at pairs original selected,
  (forall root domain codomain, head_at root = M.ArrowHead domain codomain ->
    value_category root = value_category codomain) ->
  A.select_arrow head_at value_category pairs original = Some selected ->
  ordinary_output original = Some (term_output (A.result_category selected)) /\
  A.source_type selected = original /\
  In (A.result_category selected, A.domain_category selected) pairs.
Proof.
  intros head_at pairs original selected Hstep Hselect.
  pose proof (A.selection_keeps_the_original_type_and_exact_generated_pair
    head_at value_category pairs original selected Hselect) as
    [Horiginal [Hhead [Hdomain [Hresult [Hpair Hmultiple]]]]].
  split; [unfold ordinary_output; rewrite (Hstep _ _ _ Hhead), Hresult; reflexivity|].
  auto.
Qed.

End Producer.

Section SourceRoot.
Variable head_at : nat -> M.TypeHead.

Definition is_refined head := match head with M.RefinedHead _ _ _ => true | _ => false end.
Inductive RefinedRootAt : nat -> nat -> Prop :=
| root_stop : forall original,
    is_refined (head_at original) = false -> RefinedRootAt original original
| root_step : forall original variable base predicate terminal,
    head_at original = M.RefinedHead variable base predicate ->
    RefinedRootAt base terminal -> RefinedRootAt original terminal.

Theorem refinement_root_is_an_original_descendant : forall original terminal,
  RefinedRootAt original terminal ->
  exists path, M.DescendantAt head_at original path terminal /\
    is_refined (head_at terminal) = false.
Proof.
  intros original terminal Hrun. induction Hrun.
  - exists []. split; [constructor|assumption].
  - destruct IHHrun as [path [Hpath Hstop]]. exists (0 :: path).
    split; [econstructor; [rewrite H; reflexivity|exact Hpath]|exact Hstop].
Qed.

Definition source_collection root := match head_at root with
| M.ListHead child => Some (0, child)
| M.BagHead child => Some (1, child)
| M.SetHead child => Some (2, child)
| _ => None end.
Definition source_map root := match head_at root with
| M.MapHead key value => Some (key, value) | _ => None end.

Theorem collection_probe_retains_exact_source_children_and_tags : forall root kind child,
  source_collection root = Some (kind, child) ->
  B.accepted_collection kind = true /\
  (head_at root = M.ListHead child /\ kind = 0 \/
   head_at root = M.BagHead child /\ kind = 1 \/
   head_at root = M.SetHead child /\ kind = 2).
Proof.
  intros root kind child Hprobe. unfold source_collection in Hprobe.
  destruct (head_at root) eqn:Hhead; try discriminate;
    injection Hprobe as <- <-; cbn; auto.
Qed.

Theorem map_probe_retains_both_ordered_source_children : forall root key value,
  source_map root = Some (key, value) -> head_at root = M.MapHead key value.
Proof.
  intros root key value Hprobe. unfold source_map in Hprobe.
  destruct (head_at root) eqn:Hhead; try discriminate.
  injection Hprobe as <- <-. reflexivity.
Qed.

End SourceRoot.

Theorem a_registered_category_uses_the_existing_term_action :
  forall (State : Type) reader name (state : @B.MainState State) category,
  B.lookup (B.parameter_map (B.rule_declarations state)) (B.spelling reader name) = Some (O.Simple category) ->
  String.eqb category "Ident" = false ->
  B.mid_parameter reader name state =
    B.MainContinue false (B.append_main state [O.PParam category None] [O.ATerm category]).
Proof. intros. unfold B.mid_parameter. now rewrite H, H0. Qed.

Module Store := AuthoredRuleStoreProjection.AuthoredRuleStoreProjection.
Module Capture := AuthoredRuleCaptureProjection.AuthoredRuleCaptureProjection.

Record RefinedPayload := refined_payload {
  refined_variable : Store.Handle Store.NameTag;
  refined_base : Store.Handle Store.TypeTag;
  refined_predicate : string
}.
Definition refined_edges payload :=
  [Store.edge (refined_variable payload); Store.edge (refined_base payload)].
Definition remap_refined (resolve : Capture.Resolver) payload :=
  match resolve (Store.edge (refined_variable payload)) with
  | None => None
  | Some variable => match resolve (Store.edge (refined_base payload)) with
    | None => None
    | Some base => Some (refined_payload (Store.Ref variable) (Store.Ref base) (refined_predicate payload))
    end
  end.
Definition refined_raw_observation original (_ : RefinedPayload) := B.TypeOther original.
Definition refined_value_root payload := Store.index (refined_base payload).

Theorem refined_references_retain_their_order_and_types : forall variable base predicate,
  refined_edges (refined_payload variable base predicate) =
    [(Store.NameTag, Store.index variable); (Store.TypeTag, Store.index base)].
Proof. reflexivity. Qed.

Theorem refined_remap_retains_exact_payload_and_reference_fields : forall resolve original mapped,
  remap_refined resolve original = Some mapped ->
  resolve (Store.edge (refined_variable original)) = Some (Store.index (refined_variable mapped)) /\
  resolve (Store.edge (refined_base original)) = Some (Store.index (refined_base mapped)) /\
  refined_predicate mapped = refined_predicate original /\
  List.length (refined_edges mapped) = 2.
Proof.
  intros resolve original mapped H. unfold remap_refined in H.
  destruct (resolve (Store.edge (refined_variable original))) eqn:Hvariable; try discriminate.
  destruct (resolve (Store.edge (refined_base original))) eqn:Hbase; try discriminate.
  injection H as <-. cbn. auto.
Qed.

Theorem unresolved_refined_reference_cannot_publish_a_partial_payload : forall resolve original,
  (resolve (Store.edge (refined_variable original)) = None \/
   resolve (Store.edge (refined_base original)) = None) ->
  remap_refined resolve original = None.
Proof.
  intros resolve original [H|H]; unfold remap_refined; [now rewrite H|].
  destruct (resolve (Store.edge (refined_variable original))); [now rewrite H|reflexivity].
Qed.

Theorem refined_raw_identity_and_original_base_are_distinct_observations : forall original variable base predicate,
  refined_raw_observation original (refined_payload variable base predicate) = B.TypeOther original /\
  refined_value_root (refined_payload variable base predicate) = Store.index base.
Proof. intros; split; reflexivity. Qed.

End RewriteFunctionParameterProduction.
