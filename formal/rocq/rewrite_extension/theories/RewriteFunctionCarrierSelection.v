From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import RewriteMacroExtensionTransport.
Import ListNotations.
Module M := RewriteMacroExtensionTransport.RewriteMacroExtensionTransport.
Module Params := RewriteMacroExtensionTransport.Params.
Module Layout := RewriteVariantFieldLayout.RewriteVariantFieldLayout.

Module RewriteFunctionCarrierSelection.
Section Carrier.
Variable head_at : nat -> M.TypeHead.

Definition carrier_leaf root := match head_at root with
| M.BaseHead category => Some category | _ => None end.
Definition carrier_next root := match head_at root with
| M.ArrowHead _ codomain | M.RefinedHead _ codomain _ => Some codomain
| _ => None end.

Inductive CarrierRun : nat -> option nat -> Prop :=
| carrier_leaf_hit : forall root category,
    carrier_leaf root = Some category -> CarrierRun root (Some category)
| carrier_forward : forall root child answer,
    carrier_next root = Some child -> CarrierRun child answer -> CarrierRun root answer
| carrier_refuse : forall root,
    carrier_leaf root = None -> carrier_next root = None -> CarrierRun root None.

Lemma next_retains_an_original_child : forall root child,
  carrier_next root = Some child ->
  exists position, nth_error (M.children (head_at root)) position = Some child.
Proof.
  intros root child H. unfold carrier_next in H.
  destruct (head_at root) eqn:Hhead; try discriminate;
    injection H as <-; cbn; [exists 1|exists 0]; reflexivity.
Qed.

Theorem successful_carrier_walk_retains_its_source_category : forall root answer,
  CarrierRun root answer -> forall category, answer = Some category ->
  exists path terminal, M.DescendantAt head_at root path terminal /\
    head_at terminal = M.BaseHead category.
Proof.
  intros root answer Hrun. induction Hrun; intros selected Heq.
  - injection Heq as <-. unfold carrier_leaf in H.
    destruct (head_at root) eqn:Hhead; try discriminate.
    injection H as <-. exists [], root. split; [constructor|assumption].
  - destruct (IHHrun _ Heq) as [path [terminal [Hpath Hhead]]].
    destruct (next_retains_an_original_child _ _ H) as [position Hposition].
    exists (position :: path), terminal. split; [econstructor; eassumption|assumption].
  - discriminate.
Qed.

Theorem containers_cannot_supply_an_unnamed_function_carrier : forall root category,
  carrier_leaf root = None -> carrier_next root = None ->
  ~ CarrierRun root (Some category).
Proof. intros root category Hleaf Hnext Hrun. inversion Hrun; congruence. Qed.

Variable lookup : nat -> option nat.
Variable pairs : list (nat * nat).

Definition pair_eq_dec (first second : nat * nat) : {first = second} + {first <> second}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition domain_payload root := match head_at root with
| M.MultiHead child => child | _ => root end.
Definition multiple_domain root := match head_at root with
| M.MultiHead _ => true | _ => false end.

Record Selection := selection {
  source_type : nat;
  source_domain : nat;
  source_codomain : nat;
  domain_category : nat;
  result_category : nat;
  multiple : bool
}.

Definition select_arrow root := match head_at root with
| M.ArrowHead domain codomain =>
    match lookup (domain_payload domain), lookup codomain with
    | Some domain_cat, Some result_cat =>
        if in_dec pair_eq_dec (result_cat, domain_cat) pairs
        then Some (selection root domain codomain domain_cat result_cat (multiple_domain domain))
        else None
    | _, _ => None end
| _ => None end.

Theorem selection_keeps_the_original_type_and_exact_generated_pair : forall root selected,
  select_arrow root = Some selected ->
  source_type selected = root /\
  head_at root = M.ArrowHead (source_domain selected) (source_codomain selected) /\
  lookup (domain_payload (source_domain selected)) = Some (domain_category selected) /\
  lookup (source_codomain selected) = Some (result_category selected) /\
  In (result_category selected, domain_category selected) pairs /\
  multiple selected = multiple_domain (source_domain selected).
Proof.
  intros root selected H. unfold select_arrow in H.
  destruct (head_at root) eqn:Hhead; try discriminate.
  destruct (lookup (domain_payload domain)) eqn:Hdomain; try discriminate.
  destruct (lookup codomain) eqn:Hresult; try discriminate.
  destruct (in_dec pair_eq_dec (n0, n) pairs); try discriminate.
  injection H as <-. cbn. repeat split; assumption || reflexivity.
Qed.

Theorem selected_categories_have_their_actual_source_origins : forall root selected,
  (forall handle category, lookup handle = Some category -> CarrierRun handle (Some category)) ->
  select_arrow root = Some selected ->
  (exists path terminal,
    M.DescendantAt head_at (domain_payload (source_domain selected)) path terminal /\
    head_at terminal = M.BaseHead (domain_category selected)) /\
  (exists path terminal,
    M.DescendantAt head_at (source_codomain selected) path terminal /\
    head_at terminal = M.BaseHead (result_category selected)).
Proof.
  intros root selected Hlookup Hselect.
  destruct (selection_keeps_the_original_type_and_exact_generated_pair _ _ Hselect)
    as [_ [_ [Hdomain [Hresult _]]]].
  split; eapply successful_carrier_walk_retains_its_source_category;
    [apply Hlookup; exact Hdomain|reflexivity|apply Hlookup; exact Hresult|reflexivity].
Qed.

Variable existing_info : nat -> Layout.FieldInfo.

Inductive MetadataRun : nat -> Layout.FieldInfo -> Prop :=
| metadata_arrow : forall root domain codomain category,
    head_at root = M.ArrowHead domain codomain -> lookup codomain = Some category ->
    MetadataRun root (Layout.plain_field category)
| metadata_refined : forall root variable base predicate info,
    head_at root = M.RefinedHead variable base predicate ->
    MetadataRun base info -> MetadataRun root info
| metadata_existing : forall root,
    (forall domain codomain, head_at root <> M.ArrowHead domain codomain) ->
    (forall variable base predicate, head_at root <> M.RefinedHead variable base predicate) ->
    MetadataRun root (existing_info root).

Theorem arrow_metadata_uses_the_same_selected_carrier : forall root selected info,
  select_arrow root = Some selected -> MetadataRun root info ->
  info = Layout.plain_field (result_category selected).
Proof.
  intros root selected info Hselect Hinfo.
  destruct (selection_keeps_the_original_type_and_exact_generated_pair _ _ Hselect)
    as [_ [Hhead [_ [Hcategory _]]]].
  inversion Hinfo; subst.
  - assert (codomain = source_codomain selected) by congruence. subst codomain.
    assert (category = result_category selected) by congruence. now subst category.
  - congruence.
  - exfalso. eapply H; exact Hhead.
Qed.

Theorem refined_metadata_preserves_the_complete_inner_shape : forall root variable base predicate info,
  head_at root = M.RefinedHead variable base predicate ->
  (MetadataRun root info <-> MetadataRun base info).
Proof.
  intros root variable base predicate info Hhead. split.
  - intros Hinfo. inversion Hinfo; subst.
    + congruence.
    + assert (base0 = base) by congruence. now subst base0.
    + exfalso. eapply H0; exact Hhead.
  - intros Hinfo. econstructor; eassumption.
Qed.

Definition node_ok root := match head_at root with
| M.ArrowHead _ _ => match select_arrow root with Some _ => true | None => false end
| M.RewriteHead _ => false
| _ => true end.

Definition AllChecked roots := forall root,
  In root roots -> forall path node,
  M.DescendantAt head_at root path node -> node_ok node = true.

Lemma expanding_an_accepted_node_preserves_complete_checks : forall root rest,
  node_ok root = true ->
  (AllChecked (root :: rest) <-> AllChecked (M.children (head_at root) ++ rest)).
Proof.
  intros root rest Hroot. unfold AllChecked. split.
  - intros Hall child Hin path node Hpath.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply In_nth_error in Hin. destruct Hin as [position Hposition].
      eapply Hall with (root := root) (path := position :: path); [now left|].
      econstructor; eassumption.
    + eapply (Hall child); [now right|eassumption].
  - intros Hall child [Heq|Hin] path node Hpath.
    + subst child. inversion Hpath; subst.
      * exact Hroot.
      * eapply Hall; [apply in_or_app; left; eapply nth_error_In; eassumption|eassumption].
    + eapply (Hall child); [apply in_or_app; now right|eassumption].
Qed.

Inductive Preflight : list nat -> bool -> Prop :=
| preflight_empty : Preflight [] true
| preflight_refuse : forall root rest,
    node_ok root = false -> Preflight (root :: rest) false
| preflight_next : forall root rest answer,
    node_ok root = true ->
    Preflight (M.children (head_at root) ++ rest) answer -> Preflight (root :: rest) answer.

Theorem preflight_checks_every_nested_function_and_alias : forall roots answer,
  Preflight roots answer -> (answer = true <-> AllChecked roots).
Proof.
  intros roots answer Hrun. induction Hrun.
  - split; [intros _ root Hin; contradiction|intros _; reflexivity].
  - split; [discriminate|intros Hall].
    pose proof (Hall root (or_introl eq_refl) [] root (M.descendant_root head_at root)) as Htrue.
    congruence.
  - rewrite IHHrun. symmetry. now apply expanding_an_accepted_node_preserves_complete_checks.
Qed.

Definition validation_roots leaf := match Params.kind leaf with
| Params.LSimple _ _ ty => [ty]
| Params.LGuardBody _ _ => []
| Params.LAbstraction _ _ _ ty | Params.LMultiAbstraction _ _ _ ty =>
    match head_at ty with M.ArrowHead domain codomain => [domain; codomain] | _ => [] end
end.

Theorem authored_scope_validation_starts_at_its_original_children : forall leaf ty domain codomain,
  (exists position binder body, Params.kind leaf = Params.LAbstraction position binder body ty \/
    Params.kind leaf = Params.LMultiAbstraction position binder body ty) ->
  head_at ty = M.ArrowHead domain codomain -> validation_roots leaf = [domain; codomain].
Proof.
  intros leaf ty domain codomain [position [binder [body Hkind]]] Htype.
  unfold validation_roots. destruct Hkind as [Hkind|Hkind]; rewrite Hkind, Htype; reflexivity.
Qed.

Definition publish {Output : Type} (accepted : bool) (emit : unit -> Output) :=
  if accepted then Some (emit tt) else None.

Theorem a_failed_selection_cannot_publish_generated_output :
  forall (Output : Type) emit roots answer root path node,
  Preflight roots answer -> In root roots ->
  M.DescendantAt head_at root path node -> node_ok node = false ->
  @publish Output answer emit = None.
Proof.
  intros Output emit roots answer root path node Hrun Hin Hpath Hbad.
  destruct answer; [|reflexivity].
  pose proof (proj1 (preflight_checks_every_nested_function_and_alias _ _ Hrun) eq_refl) as Hall.
  specialize (Hall root Hin path node Hpath). congruence.
Qed.

Definition field_children head := match head with
| M.BagHead child => Some (0, [child])
| M.SetHead child => Some (1, [child])
| M.ListHead child => Some (2, [child])
| M.MapHead key value => Some (3, [key; value])
| M.PathMapHead key value => Some (4, [key; value])
| M.LegacyPathMapHead child => Some (4, [child])
| _ => None end.

Definition collection_field kind category :=
  Layout.field_info category true (Some kind) false false None.

Inductive FlatFieldRun : nat -> Layout.FieldInfo -> Prop :=
| flat_arrow : forall root selected,
    select_arrow root = Some selected ->
    FlatFieldRun root (Layout.plain_field (result_category selected))
| flat_collection : forall root kind children category,
    field_children (head_at root) = Some (kind, children) ->
    Forall (fun child => CarrierRun child (Some category)) children ->
    FlatFieldRun root (collection_field kind category)
| flat_refined : forall root variable base predicate info,
    head_at root = M.RefinedHead variable base predicate ->
    FlatFieldRun base info -> FlatFieldRun root info.

Theorem flat_fields_retain_source_shape_and_exact_child_carriers : forall root info,
  FlatFieldRun root info -> exists path source,
    M.DescendantAt head_at root path source /\
    ((exists selected, select_arrow source = Some selected /\
        info = Layout.plain_field (result_category selected)) \/
     (exists kind children category,
        field_children (head_at source) = Some (kind, children) /\
        Forall (fun child => CarrierRun child (Some category)) children /\
        info = collection_field kind category)).
Proof.
  intros root info Hrun. induction Hrun.
  - exists [], root. split; [constructor|]. left. exists selected. auto.
  - exists [], root. split; [constructor|]. right.
    exists kind, children, category. auto.
  - destruct IHHrun as [path [source [Hpath Hshape]]].
    exists (0 :: path), source. split; [|exact Hshape].
    eapply M.descendant_child; [rewrite H; reflexivity|exact Hpath].
Qed.

End Carrier.
End RewriteFunctionCarrierSelection.
