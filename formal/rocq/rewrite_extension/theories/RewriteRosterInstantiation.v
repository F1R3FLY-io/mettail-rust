From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import TypedRewriteContext RewriteObjectScopeView.
From RhoBridge Require Import MonikerScopeInstantiation DeBruijnSubstTRS.
Import ListNotations.
Module T := TypedRewriteContext.TypedRewriteContext.
Module F := TypedRewriteContext.F.
Module K := TypedRewriteContext.K.
Module G := TypedRewriteContext.G.
Module O := RewriteObjectScopeView.RewriteObjectScopeView.
Module M := MonikerScopeInstantiation.MonikerScopeInstantiation.

Module RewriteRosterInstantiation.
Import F.

Definition names roster := map binder_identity roster.
Definition frames_avoid selected frames :=
  forall frame, In frame frames -> forall name, In name (names selected) -> ~ In name (names frame).

Lemma lookup_prefix : forall inner outer name,
  T.locate_reference name (inner ++ outer) =
  match T.locate_reference name inner with
  | Some (depth, slot) => Some (depth, slot)
  | None => option_map (fun position => (length inner + fst position, snd position))
      (T.locate_reference name outer)
  end.
Proof.
  induction inner as [|frame inner IH]; intros outer name; simpl.
  - destruct (T.locate_reference name outer) as [[depth slot]|]; reflexivity.
  - destruct (K.roster_lookup name (T.moniker_roster frame)); simpl; [reflexivity|].
    rewrite IH. destruct (T.locate_reference name inner) as [[depth slot]|]; simpl; [reflexivity|].
    destruct (T.locate_reference name outer) as [[depth slot]|]; reflexivity.
Qed.

Lemma ordered_relations_have_unique_results : forall (A B : Type) (relation : A -> B -> Prop) inputs,
  Forall (fun input => forall left right, relation input left -> relation input right -> left = right) inputs ->
  forall left right, Forall2 relation inputs left -> Forall2 relation inputs right -> left = right.
Proof.
  intros A B relation inputs H. induction H; intros left right Hl Hr;
    inversion Hl; inversion Hr; subst; [reflexivity|]. f_equal; eauto.
Qed.

Lemma lookup_depth_is_in_range : forall frames name depth slot,
  T.locate_reference name frames = Some (depth, slot) -> depth < length frames.
Proof.
  induction frames as [|frame frames IH]; intros name depth slot H; simpl in H; [discriminate|].
  destruct (K.roster_lookup name (T.moniker_roster frame)).
  - inversion H; subst; simpl; lia.
  - destruct (T.locate_reference name frames) as [[d s]|] eqn:E; [|discriminate].
    inversion H; subst. specialize (IH _ _ _ E). simpl; lia.
Qed.

Lemma absent_roster_lookup : forall roster name,
  ~ In name (names roster) -> K.roster_lookup name (T.moniker_roster roster) = None.
Proof.
  intros. unfold K.roster_lookup. rewrite T.moniker_roster_keeps_lexical_identities.
  now apply T.missing_identity_is_exactly_absence.
Qed.

Lemma selected_slot_has_exact_coordinates : forall inner outer selected slot reference,
  NoDup (names selected) -> frames_avoid selected inner ->
  nth_error selected slot = Some reference ->
  T.locate_reference (binder_identity reference) (inner ++ selected :: outer) =
    Some (length inner, slot).
Proof.
  intros inner outer selected slot reference Hunique Havoid Hslot.
  assert (Hin : In (binder_identity reference) (names selected)).
  { apply in_map. now apply nth_error_In in Hslot. }
  assert (Hinner : T.locate_reference (binder_identity reference) inner = None).
  { apply T.missing_frame_reference_is_ambient. intros frame Hframe. apply Havoid; assumption. }
  rewrite lookup_prefix, Hinner. simpl. unfold K.roster_lookup.
  rewrite T.moniker_roster_keeps_lexical_identities.
  assert (Hlookup : K.first_identity (binder_identity reference) (names selected) = Some slot).
  { apply T.first_identity_preserves_exact_unique_position; [exact Hunique|].
    unfold names. rewrite nth_error_map, Hslot. reflexivity. }
  unfold names in Hlookup. rewrite Hlookup. simpl. now rewrite Nat.add_0_r.
Qed.

Lemma unselected_reference_removes_exactly_one_frame : forall inner outer selected name scope slot arity,
  ~ In name (names selected) ->
  T.locate_reference name (inner ++ selected :: outer) = Some (scope, slot) ->
  exists next, M.instantiate_leaf (length inner) scope slot arity = M.Keep next /\
    T.locate_reference name (inner ++ outer) = Some (next, slot).
Proof.
  intros inner outer selected name scope slot arity Habsent Hlookup.
  rewrite lookup_prefix in Hlookup. rewrite lookup_prefix.
  destruct (T.locate_reference name inner) as [[depth index]|] eqn:Hinner.
  - injection Hlookup as Hscope Hslot. subst scope slot. exists depth. split; [|reflexivity].
    apply M.inner_binding_is_unchanged. eapply lookup_depth_is_in_range; exact Hinner.
  - simpl in Hlookup. rewrite (absent_roster_lookup _ _ Habsent) in Hlookup.
    destruct (T.locate_reference name outer) as [[depth index]|] eqn:Houter; [|discriminate].
    injection Hlookup as Hscope Hslot. subst scope slot. exists (length inner + depth). simpl. split; [|reflexivity].
    rewrite M.outer_binding_loses_one_scope by lia. f_equal. lia.
Qed.

Lemma ambient_reference_survives_frame_removal : forall inner outer selected name,
  T.locate_reference name (inner ++ selected :: outer) = None ->
  T.locate_reference name (inner ++ outer) = None /\ ~ In name (names selected).
Proof.
  intros inner outer selected name H.
  pose proof (proj1 (T.missing_frame_reference_is_ambient _ _) H) as Hframes. clear H. rename Hframes into H. split.
  - apply T.missing_frame_reference_is_ambient. intros frame Hin. apply H.
    apply in_app_iff in Hin. apply in_app_iff. destruct Hin; auto. right; now right.
  - apply H. apply in_app_iff. right; now left.
Qed.

Lemma insertion_preserves_internal_coordinates : forall local added outer name depth slot,
  T.locate_reference name local = Some (depth, slot) ->
  T.locate_reference name (local ++ added ++ outer) = Some (depth, slot).
Proof. intros. rewrite lookup_prefix, H. reflexivity. Qed.

Lemma insertion_shifts_external_coordinates : forall local added outer name depth slot,
  T.locate_reference name local = None -> T.locate_reference name added = None ->
  T.locate_reference name outer = Some (depth, slot) ->
  T.locate_reference name (local ++ added ++ outer) =
    Some (length local + length added + depth, slot).
Proof.
  intros. rewrite lookup_prefix, H, lookup_prefix, H0, H1. simpl.
  f_equal. f_equal. lia.
Qed.

Lemma insertion_preserves_ambient_references : forall local added outer name,
  T.locate_reference name local = None -> T.locate_reference name added = None ->
  T.locate_reference name outer = None ->
  T.locate_reference name (local ++ added ++ outer) = None.
Proof. intros. rewrite lookup_prefix, H, lookup_prefix, H0, H1. reflexivity. Qed.

Definition replace_many rows body :=
  fold_left (fun value pair => T.replace_lexical (fst pair) (snd pair) value) rows body.
Definition roster_replace selected arguments body := replace_many (combine selected arguments) body.
Definition ArgumentsFresh observe selected arguments :=
  forall selected_binding argument, In selected_binding selected -> In argument arguments ->
    T.check_fresh observe (binder_identity selected_binding) argument = true.

Lemma checked_argument_freshness_excludes_every_selected_dependency : forall observe selected arguments,
  ArgumentsFresh observe selected arguments ->
  forall selected_binding argument, In selected_binding selected -> In argument arguments ->
    ~ T.FreeDependency observe (binder_identity selected_binding) argument.
Proof.
  intros observe selected arguments Hfresh selected_binding argument Hin Harg.
  exact (proj2 (proj1 (T.checked_freshness_requires_complete_observation _ _ _) (Hfresh _ _ Hin Harg))).
Qed.

Lemma replacement_fold_fixes_fresh_values : forall observe rows value,
  (forall binding argument, In (binding, argument) rows ->
    ~ T.FreeDependency observe (binder_identity binding) value) ->
  replace_many rows value = value.
Proof.
  intros observe rows. induction rows as [|[binding argument] rows IH]; intros value H; [reflexivity|].
  unfold replace_many in *. simpl. rewrite T.lexical_replacement_fixes_values_without_selected_dependency
    with (observe := observe) by (apply H with (argument := argument); now left).
  apply IH. intros. apply H with (argument := argument0); now right.
Qed.

Lemma replacement_fold_retains_atoms : forall rows literal,
  replace_many rows (Atom literal) = Atom literal.
Proof. induction rows as [|[binding argument] rows IH]; intros; simpl; auto. Qed.

Lemma replacement_fold_retains_unselected_references : forall rows reference,
  ~ In (binder_identity reference) (map (fun pair => binder_identity (fst pair)) rows) ->
  replace_many rows (Bound reference) = Bound reference.
Proof.
  induction rows as [|[binding argument] rows IH]; intros reference H; [reflexivity|].
  unfold replace_many in *. simpl. assert (E : (binder_identity reference =? binder_identity binding) = false)
    by (apply Nat.eqb_neq; simpl in H; intuition congruence).
  rewrite E. apply IH. simpl in H; tauto.
Qed.

Lemma combined_roster_keeps_all_names : forall selected (arguments : list Value),
  length selected = length arguments ->
  map (fun pair => binder_identity (fst pair)) (combine selected arguments) = names selected.
Proof.
  induction selected; intros [|argument arguments] H; simpl in *; try discriminate; auto.
  f_equal. apply IHselected. lia.
Qed.

Lemma selected_replacement_is_simultaneous : forall observe selected arguments slot reference argument actual,
  length selected = length arguments -> NoDup (names selected) ->
  ArgumentsFresh observe selected arguments ->
  nth_error selected slot = Some reference -> nth_error arguments slot = Some argument ->
  binder_identity actual = binder_identity reference ->
  roster_replace selected arguments (Bound actual) = argument.
Proof.
  intros observe selected. induction selected as [|first selected IH];
    intros arguments slot reference argument actual Hlength Hunique Hfresh Hselected Hargument Hidentity.
  { destruct slot; discriminate. }
  destruct arguments as [|first_argument arguments]; [simpl in Hlength; discriminate|].
  inversion Hunique as [|? ? Habsent Htail]; subst.
  destruct slot as [|slot].
  - simpl in Hselected, Hargument. inversion Hselected; inversion Hargument; subst.
    unfold roster_replace, replace_many. simpl. rewrite Hidentity, Nat.eqb_refl.
    apply replacement_fold_fixes_fresh_values with (observe := observe).
    intros binding replacement Hin. apply in_combine_l in Hin.
    apply (checked_argument_freshness_excludes_every_selected_dependency _ _ _ Hfresh); [now right|now left].
  - simpl in Hselected, Hargument.
    assert (E : (binder_identity actual =? binder_identity first) = false).
    { apply Nat.eqb_neq. intros E. apply Habsent. rewrite <- E, Hidentity. apply in_map.
      now apply nth_error_In in Hselected. }
    unfold roster_replace, replace_many in *. simpl. rewrite E.
    apply (IH arguments slot reference argument actual).
    + simpl in Hlength; lia.
    + exact Htail.
    + intros binding replacement Hin Harg. apply Hfresh; now right.
    + exact Hselected.
    + exact Hargument.
    + exact Hidentity.
Qed.

Lemma replacement_fold_preserves_ordered_children : forall rows label children,
  replace_many rows (Node label children) = Node label (map (replace_many rows) children).
Proof.
  induction rows as [|[binding argument] rows IH]; intros label children.
  - unfold replace_many; simpl. now rewrite map_id.
  - unfold replace_many at 1. simpl. fold (replace_many rows).
    rewrite IH, map_map. reflexivity.
Qed.

Lemma replacement_fold_crosses_one_complete_roster : forall rows roster body,
  (forall binding argument, In (binding, argument) rows -> ~ In (binder_identity binding) (names roster)) ->
  replace_many rows (Bind roster body) = Bind roster (replace_many rows body).
Proof.
  induction rows as [|[binding argument] rows IH]; intros roster body H; [reflexivity|].
  assert (E : G.ordinary_member (binder_identity binding) (names roster) = false).
  { destruct (G.ordinary_member _ _) eqn:E; [|reflexivity].
    exfalso. apply (H binding argument (or_introl eq_refl)). now apply G.ordinary_member_exact. }
  unfold replace_many at 1. simpl. change (names roster) with (map binder_identity roster) in E.
  rewrite E. fold (replace_many rows). rewrite IH; [reflexivity|].
  intros. apply H with (argument := argument0); now right.
Qed.

Inductive RosterInstantiation (outer : list (list Binding)) (selected : list Binding)
    (arguments : list Value) : list (list Binding) -> Value -> Value -> Prop :=
| InstantiateAtom : forall inner literal,
    RosterInstantiation outer selected arguments inner (Atom literal) (Atom literal)
| InstantiateAmbient : forall inner reference,
    T.locate_reference (binder_identity reference) (inner ++ selected :: outer) = None ->
    RosterInstantiation outer selected arguments inner (Bound reference) (Bound reference)
| InstantiateKeep : forall inner reference scope slot next,
    T.locate_reference (binder_identity reference) (inner ++ selected :: outer) = Some (scope, slot) ->
    M.instantiate_leaf (length inner) scope slot (length arguments) = M.Keep next ->
    RosterInstantiation outer selected arguments inner (Bound reference) (Bound reference)
| InstantiateInsert : forall inner reference scope slot selected_binding argument,
    T.locate_reference (binder_identity reference) (inner ++ selected :: outer) = Some (scope, slot) ->
    M.instantiate_leaf (length inner) scope slot (length arguments) = M.Insert slot (length inner) ->
    nth_error selected slot = Some selected_binding -> binder_identity reference = binder_identity selected_binding ->
    nth_error arguments slot = Some argument ->
    RosterInstantiation outer selected arguments inner (Bound reference) argument
| InstantiateNode : forall inner label children results,
    Forall2 (RosterInstantiation outer selected arguments inner) children results ->
    RosterInstantiation outer selected arguments inner (Node label children) (Node label results)
| InstantiateBind : forall inner roster body result,
    RosterInstantiation outer selected arguments (roster :: inner) body result ->
    RosterInstantiation outer selected arguments inner (Bind roster body) (Bind roster result).

Definition BodyCaptureSafe observe selected arguments body :=
  forall binding argument, In binding selected -> In argument arguments ->
    T.CaptureFreeReplacement observe binding argument body.

Theorem whole_value_instantiation_refines_the_existing_replacement_fold :
  forall observe body outer selected arguments inner,
  length selected = length arguments -> NoDup (names selected) -> frames_avoid selected inner ->
  ArgumentsFresh observe selected arguments -> BodyCaptureSafe observe selected arguments body ->
  RosterInstantiation outer selected arguments inner body (roster_replace selected arguments body).
Proof.
  intros observe body. induction body as [literal|reference|label children IH|roster body IH]
    using T.Value_deep_induction; intros outer selected arguments inner Hlength Hunique Havoid Hfresh Hcapture.
  - unfold roster_replace. rewrite replacement_fold_retains_atoms. constructor.
  - destruct (in_dec Nat.eq_dec (binder_identity reference) (names selected)) as [Hin|Habsent].
    + apply in_map_iff in Hin. destruct Hin as [binding [Hidentity Hin]].
      apply In_nth_error in Hin. destruct Hin as [slot Hslot].
      assert (Hbound : slot < length arguments).
      { rewrite <- Hlength. apply nth_error_Some. rewrite Hslot. discriminate. }
      destruct (nth_error arguments slot) as [argument|] eqn:Harg.
      2: { apply nth_error_None in Harg; lia. }
      assert (Hsame : roster_replace selected arguments (Bound reference) = argument).
      { eapply selected_replacement_is_simultaneous; eauto. }
      rewrite Hsame. econstructor 4 with (scope := length inner) (slot := slot) (selected_binding := binding).
      * rewrite <- Hidentity. now apply selected_slot_has_exact_coordinates.
      * now apply M.replacement_keeps_index_and_depth.
      * exact Hslot.
      * symmetry; exact Hidentity.
      * exact Harg.
    + unfold roster_replace. rewrite replacement_fold_retains_unselected_references.
      2: { rewrite combined_roster_keeps_all_names by exact Hlength. exact Habsent. }
      destruct (T.locate_reference (binder_identity reference) (inner ++ selected :: outer))
        as [[scope slot]|] eqn:Hlookup.
      * destruct (unselected_reference_removes_exactly_one_frame inner outer selected _ scope slot
          (length arguments) Habsent Hlookup) as [next [Hdecision Hafter]].
        econstructor 3; eauto.
      * now constructor 2.
  - unfold roster_replace. rewrite replacement_fold_preserves_ordered_children. constructor.
    assert (Hrows : Forall (fun child => RosterInstantiation outer selected arguments inner child
      (replace_many (combine selected arguments) child)) children).
    { apply Forall_forall. intros child Hin.
    apply (proj1 (Forall_forall _ _) IH child Hin); auto.
    intros binding argument Hb Ha. specialize (Hcapture binding argument Hb Ha). inversion Hcapture; subst.
    match goal with H : Forall _ children |- _ => exact (proj1 (Forall_forall _ _) H child Hin) end. }
    clear IH Hcapture. induction Hrows; simpl; [constructor|constructor; assumption].
  - assert (Hdisjoint : forall binding, In binding selected -> ~ In (binder_identity binding) (names roster)).
    { intros binding Hb. destruct arguments as [|argument args].
      - destruct selected; simpl in Hlength; try discriminate; contradiction.
      - specialize (Hcapture binding argument Hb (or_introl eq_refl)). inversion Hcapture; subst.
        intros Hmember. apply in_map_iff in Hmember. destruct Hmember as [local [Heq Hlocal]].
        match goal with H : Forall _ roster |- _ =>
          pose proof (proj1 (Forall_forall _ _) H local Hlocal) as Hrow end. exact (proj1 Hrow Heq). }
    unfold roster_replace. rewrite replacement_fold_crosses_one_complete_roster.
    2: { intros binding argument Hpair. apply Hdisjoint. now apply in_combine_l in Hpair. }
    constructor. apply IH; auto.
    + intros frame [<-|Hin] name Hname; [|now apply Havoid].
      apply in_map_iff in Hname. destruct Hname as [binding [<- Hb]]. now apply Hdisjoint.
    + intros binding argument Hb Ha. specialize (Hcapture binding argument Hb Ha).
      now inversion Hcapture.
Qed.
Theorem roster_instantiation_has_a_unique_result : forall body outer selected arguments inner left right,
  RosterInstantiation outer selected arguments inner body left ->
  RosterInstantiation outer selected arguments inner body right -> left = right.
Proof.
  intros body. induction body as [literal|reference|label children IH|roster body IH]
    using T.Value_deep_induction; intros outer selected arguments inner left right Hl Hr;
    inversion Hl; inversion Hr; subst; try congruence.
  - f_equal. eapply ordered_relations_have_unique_results; [|eassumption|eassumption].
    apply Forall_forall. intros child Hin. exact (proj1 (Forall_forall _ _) IH child Hin _ _ _ _).
  - f_equal. eapply IH; eassumption.
Qed.

Theorem every_admitted_result_equals_the_existing_fold : forall observe body outer selected arguments inner result,
  length selected = length arguments -> NoDup (names selected) -> frames_avoid selected inner ->
  ArgumentsFresh observe selected arguments -> BodyCaptureSafe observe selected arguments body ->
  RosterInstantiation outer selected arguments inner body result ->
  result = roster_replace selected arguments body.
Proof.
  intros. eapply roster_instantiation_has_a_unique_result; [eassumption|].
  eapply whole_value_instantiation_refines_the_existing_replacement_fold; eassumption.
Qed.

Theorem kept_reference_has_the_derived_output_coordinate : forall inner outer selected (arguments : list Value) reference scope slot next,
  NoDup (names selected) -> frames_avoid selected inner ->
  T.locate_reference (binder_identity reference) (inner ++ selected :: outer) = Some (scope, slot) ->
  M.instantiate_leaf (length inner) scope slot (length arguments) = M.Keep next ->
  T.locate_reference (binder_identity reference) (inner ++ outer) = Some (next, slot).
Proof.
  intros inner outer selected arguments reference scope slot next Hunique Havoid Hlookup Hkeep.
  assert (Habsent : ~ In (binder_identity reference) (names selected)).
  { intros Hin. apply in_map_iff in Hin. destruct Hin as [binding [Hidentity Hin]].
    apply In_nth_error in Hin. destruct Hin as [position Hposition].
    pose proof (selected_slot_has_exact_coordinates inner outer selected position binding Hunique Havoid Hposition) as E.
    rewrite Hidentity, Hlookup in E. injection E as Escope Eslot. subst scope slot.
    unfold M.instantiate_leaf in Hkeep. rewrite Nat.compare_refl in Hkeep.
    destruct (position <? length arguments); discriminate. }
  destruct (unselected_reference_removes_exactly_one_frame inner outer selected _ scope slot
    (length arguments) Habsent Hlookup) as [found [Hdecision Hafter]].
  rewrite Hkeep in Hdecision. inversion Hdecision; subst; exact Hafter.
Qed.

Definition ShiftCoordinates local added outer reference :=
  match T.locate_reference (binder_identity reference) local with
  | Some (depth, slot) =>
      T.locate_reference (binder_identity reference) (local ++ added ++ outer) = Some (depth, slot)
  | None =>
      T.locate_reference (binder_identity reference) (local ++ added ++ outer) =
        option_map (fun position => (length local + length added + fst position, snd position))
          (T.locate_reference (binder_identity reference) outer)
  end.

Inductive ArgumentShift (observe : T.AtomDependencies) added outer : list (list Binding) -> Value -> Prop :=
| ShiftAtom : forall local literal, observe literal = Some [] ->
    ArgumentShift observe added outer local (Atom literal)
| ShiftBound : forall local reference, ShiftCoordinates local added outer reference ->
    ArgumentShift observe added outer local (Bound reference)
| ShiftNode : forall local label children,
    Forall (ArgumentShift observe added outer local) children ->
    ArgumentShift observe added outer local (Node label children)
| ShiftBind : forall local roster body,
    ArgumentShift observe added outer (roster :: local) body ->
    ArgumentShift observe added outer local (Bind roster body).

Theorem complete_capture_fresh_arguments_have_whole_value_shift_correspondence :
  forall observe value added outer local,
  T.ClosedAtoms observe value ->
  (forall name, T.FreeDependency observe name value ->
    T.locate_reference name local <> None \/ T.locate_reference name added = None) ->
  ArgumentShift observe added outer local value.
Proof.
  intros observe value. induction value as [literal|reference|label children IH|roster body IH]
    using T.Value_deep_induction; intros added outer local Hclosed Hfresh; inversion Hclosed; subst; constructor.
  - assumption.
  - unfold ShiftCoordinates.
    destruct (T.locate_reference (binder_identity reference) local) as [[depth slot]|] eqn:Hlocal.
    + now apply insertion_preserves_internal_coordinates.
    + assert (Hadded : T.locate_reference (binder_identity reference) added = None).
      { destruct (Hfresh (binder_identity reference)) as [Hno|Hyes]; [constructor; reflexivity|congruence|exact Hyes]. }
      destruct (T.locate_reference (binder_identity reference) outer) as [[depth slot]|] eqn:Houter; simpl.
      * now apply insertion_shifts_external_coordinates.
      * now apply insertion_preserves_ambient_references.
  - apply Forall_forall. intros child Hin. apply (proj1 (Forall_forall _ _) IH child Hin); auto.
    + match goal with H : Forall (T.ClosedAtoms _) children |- _ => exact (proj1 (Forall_forall _ _) H child Hin) end.
    + intros name Hdependency. apply Hfresh. econstructor; eauto.
  - apply IH; [assumption|]. intros name Hdependency.
    destruct (in_dec Nat.eq_dec name (names roster)) as [Hin|Habsent].
    + left. intros Hnone. pose proof (proj1 (T.missing_frame_reference_is_ambient _ _) Hnone roster (or_introl eq_refl)).
      contradiction.
    + destruct (Hfresh name) as [Hlocal|Hadded].
      * constructor; assumption.
      * left. simpl. rewrite (absent_roster_lookup _ _ Habsent).
        destruct (T.locate_reference name local) as [[depth slot]|]; simpl; congruence.
      * now right.
Qed.

Theorem the_singleton_fragment_reuses_the_existing_moniker_bridge :
  forall observe body selected argument argument_object inner outer body_object,
  T.encode_unary observe (T.unary_frames outer) argument = Some argument_object ->
  ~ In (binder_identity selected) (names inner) ->
  (forall reference, In reference inner -> ~ T.FreeDependency observe (binder_identity reference) argument) ->
  T.CaptureFreeReplacement observe selected argument body ->
  T.encode_unary observe (T.unary_frames (inner ++ selected :: outer)) body = Some body_object ->
  T.encode_unary observe (T.unary_frames (inner ++ outer)) (roster_replace [selected] [argument] body) =
    Some (osubst (length inner) argument_object body_object).
Proof.
  intros. unfold roster_replace, replace_many. simpl.
  rewrite <- M.instantiation_is_debruijn_substitution.
  eapply T.nominal_replacement_commutes_with_existing_moniker_instantiation; eassumption.
Qed.

Fixpoint ReplacementInputs sorts contract literals rows scope body : Prop :=
  match rows with
  | [] => True
  | (selected_binding, argument) :: rest =>
      In selected_binding scope /\
      T.RegisteredTyped sorts contract literals (T.remove_binding selected_binding scope) argument (binder_category selected_binding) /\
      T.ReplacementRostersFit argument (T.remove_binding selected_binding scope) body /\
      ReplacementInputs sorts contract literals rest (T.remove_binding selected_binding scope)
        (T.replace_lexical selected_binding argument body)
  end.

Definition remove_roster (rows : list (Binding * Value)) scope := fold_left (fun scope pair => T.remove_binding (fst pair) scope) rows scope.

Theorem ordered_replacement_preserves_existing_registered_body_typing :
  forall rows sorts contract literals scope body sort,
  T.RegisteredTyped sorts contract literals scope body sort ->
  ReplacementInputs sorts contract literals rows scope body ->
  T.RegisteredTyped sorts contract literals (remove_roster rows scope) (replace_many rows body) sort.
Proof.
  induction rows as [|[binding argument] rows IH]; intros sorts contract literals scope body sort Htyped Hinputs.
  - exact Htyped.
  - destruct Hinputs as [Hin [Harg [Hfit Hrest]]]. unfold remove_roster, replace_many in *. simpl.
    apply IH; [|exact Hrest]. eapply T.registered_substitution_preserves_the_exact_result_sort; eassumption.
Qed.

Definition exact_arity (selected : list Binding) (arguments : list Value) := length selected =? length arguments.

Theorem admitted_application_checks_the_complete_roster : forall selected arguments,
  exact_arity selected arguments = true <-> length selected = length arguments.
Proof. intros. unfold exact_arity. apply Nat.eqb_eq. Qed.

Theorem admitted_scope_preserves_source_body_and_argument_count :
  forall category_sorts sorts arena schema limits frames ambient roster field body extended arguments,
  O.ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended ->
  exact_arity roster arguments = true ->
  field = RewriteObjectScopeView.C.ScopeRef (O.scope_domain schema) (length arguments) body /\
  extended = O.frame (O.scope_domain schema) roster :: frames.
Proof.
  intros. apply admitted_application_checks_the_complete_roster in H0.
  inversion H; subst; split; congruence.
Qed.

Definition checked_add maximum left right :=
  if left + right <=? maximum then Some (left + right) else None.
Definition checked_leaf maximum depth scope slot categories wanted shifted :=
  if (depth <=? maximum) && (scope <=? maximum) then
    match M.instantiate_leaf depth scope slot (length categories) with
    | M.Keep next => Some (M.Keep next)
    | M.Insert index amount =>
        match nth_error categories index with
        | Some actual => if (actual =? wanted) && shifted then Some (M.Insert index amount) else None
        | None => None
        end
    | M.MissingBinder => None
    end
  else None.
Definition finish_instantiation {A : Type} (failed : bool) (value : A) := if failed then None else Some value.

Theorem checked_depth_addition_has_exact_success_and_failure : forall maximum left right,
  (checked_add maximum left right = Some (left + right) <-> left + right <= maximum) /\
  (checked_add maximum left right = None <-> maximum < left + right).
Proof.
  intros. unfold checked_add. destruct (left + right <=? maximum) eqn:E;
    [apply Nat.leb_le in E|apply Nat.leb_gt in E]; split; intuition (congruence || lia).
Qed.

Theorem one_scope_increments_depth_once : forall maximum depth (roster : list Binding),
  checked_add maximum depth 1 = if S depth <=? maximum then Some (S depth) else None.
Proof. intros. unfold checked_add. now rewrite Nat.add_1_r. Qed.

Theorem any_failed_leaf_prevents_a_partial_result : forall (A : Type) (value : A) earlier later,
  earlier = true \/ later = true -> finish_instantiation (earlier || later) value = None.
Proof. intros A value [] [] H; simpl in *; intuition congruence. Qed.

Theorem selected_leaf_requires_the_exact_category_and_successful_shift :
  forall maximum depth slot categories wanted actual shifted,
  depth <= maximum -> nth_error categories slot = Some actual ->
  checked_leaf maximum depth depth slot categories wanted shifted = Some (M.Insert slot depth) <->
    actual = wanted /\ shifted = true.
Proof.
  intros maximum depth slot categories wanted actual shifted Hdepth Hslot.
  assert (Hbound : slot < length categories) by (apply nth_error_Some; rewrite Hslot; discriminate).
  unfold checked_leaf. apply Nat.leb_le in Hdepth. rewrite Hdepth. simpl.
  rewrite M.replacement_keeps_index_and_depth by exact Hbound. rewrite Hslot.
  destruct (actual =? wanted) eqn:E;
    [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; destruct shifted; simpl; intuition congruence.
Qed.

Theorem missing_selected_slot_refuses : forall maximum depth slot categories wanted shifted,
  length categories <= slot -> checked_leaf maximum depth depth slot categories wanted shifted = None.
Proof.
  intros. unfold checked_leaf. destruct ((depth <=? maximum) && (depth <=? maximum)); [|reflexivity].
  now rewrite M.missing_binder_is_rejected.
Qed.

Example zero_roster_removes_one_outer_frame :
  T.locate_reference 3 ([[]] ++ [] :: [[binding 3 0]]) = Some (2, 0) /\
  T.locate_reference 3 ([[]] ++ [[binding 3 0]]) = Some (1, 0) /\
  M.instantiate_leaf 1 2 0 0 = M.Keep 1.
Proof. repeat split; reflexivity. Qed.

Example three_slots_keep_their_selected_order :
  roster_replace [binding 10 0; binding 11 0; binding 12 0] [Atom 2; Atom 3; Atom 5]
    (Node 7 [Bound (binding 12 0); Bound (binding 10 0); Bound (binding 11 0)]) =
    Node 7 [Atom 5; Atom 2; Atom 3].
Proof. reflexivity. Qed.

Example a_nonzero_slot_below_an_empty_scope_is_selected :
  RosterInstantiation [] [binding 10 0; binding 11 0] [Atom 2; Atom 3] []
    (Bind [] (Bound (binding 11 0))) (Bind [] (Atom 3)).
Proof.
  constructor. econstructor 4 with (scope := 1) (slot := 1) (selected_binding := binding 11 0); reflexivity.
Qed.

Example distinct_lexical_identities_preserve_shadowing :
  roster_replace [binding 10 0] [Atom 2]
    (Bind [binding 11 0] (Node 0 [Bound (binding 11 0); Bound (binding 10 0)])) =
    Bind [binding 11 0] (Node 0 [Bound (binding 11 0); Atom 2]).
Proof. reflexivity. Qed.

Example argument_internal_bindings_and_external_slots_remain_distinct :
  ShiftCoordinates [[binding 20 0; binding 21 0]] [[]; [binding 30 0]] [[binding 40 0; binding 41 0]] (binding 21 0) /\
  ShiftCoordinates [[binding 20 0; binding 21 0]] [[]; [binding 30 0]] [[binding 40 0; binding 41 0]] (binding 41 0) /\
  T.locate_reference 41 ([[binding 20 0; binding 21 0]] ++ [[]; [binding 30 0]] ++ [[binding 40 0; binding 41 0]]) = Some (3, 1).
Proof. repeat split; reflexivity. Qed.

Example selected_argument_capture_is_excluded :
  ~ BodyCaptureSafe (fun _ => Some []) [binding 10 0] [Bound (binding 11 0)]
    (Bind [binding 11 0] (Bound (binding 10 0))).
Proof.
  intros H. specialize (H (binding 10 0) (Bound (binding 11 0)) (or_introl eq_refl) (or_introl eq_refl)).
  inversion H; subst.
  match goal with Hrows : Forall _ [binding 11 0] |- _ => inversion Hrows; subst end.
  match goal with Hrow : _ /\ _ |- _ => destruct Hrow as [_ Hfresh]; apply Hfresh end.
  constructor; reflexivity.
Qed.

Example low_level_extra_unused_replacements_do_not_fail :
  checked_leaf 99 0 1 0 [0; 0; 0] 0 false = Some (M.Keep 0) /\
  exact_arity [binding 10 0] [Atom 1; Atom 2] = false.
Proof. split; reflexivity. Qed.

Example missing_or_wrong_category_replacements_fail :
  checked_leaf 99 0 0 1 [0] 0 true = None /\
  checked_leaf 99 0 0 1 [0; 1] 0 true = None /\
  checked_leaf 99 0 0 1 [0; 0] 0 false = None.
Proof. repeat split; reflexivity. Qed.

Example symbolic_machine_depth_overflow_refuses : forall maximum,
  checked_add maximum maximum 1 = None.
Proof. intros. apply checked_depth_addition_has_exact_success_and_failure. lia. Qed.

Example unknown_argument_support_cannot_prove_capture_safety :
  ~ ArgumentsFresh (fun _ => None) [binding 10 0] [Atom 2].
Proof.
  intros H. specialize (H (binding 10 0) (Atom 2) (or_introl eq_refl) (or_introl eq_refl)).
  discriminate.
Qed.

End RewriteRosterInstantiation.
