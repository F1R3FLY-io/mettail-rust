From Stdlib Require Import List Bool PeanoNat Lia Strings.String.
From IntegratedRewrite Require Import RewriteEvidenceRepresentation TypedRewriteContext
  RewriteProjectionArena RewriteRecursiveSourceTyping RewriteEvidenceTyping.
Import List ListNotations.
Module E := RewriteEvidence.RewriteEvidence.
Module R := RewriteEvidenceRepresentation.RewriteEvidenceRepresentation.
Module S := RewriteEvidence.S.
Module G := RewriteEvidence.G.
Module T := TypedRewriteContext.TypedRewriteContext.
Module F := TypedRewriteContext.F.
Module C := S.Canon.
Module A := RewriteEvidenceRepresentation.A.
Module PE := RewriteProjectionEmission.RewriteProjectionEmission.
Module PA := RewriteProjectionArena.RewriteProjectionArena.
Module RS := IntegratedRewrite.RewriteRecursiveSourceTyping.
Module Recursive := RewriteRecursiveSourceTyping.RewriteRecursiveSourceTyping.
Module ET := RewriteEvidenceTyping.RewriteEvidenceTyping.

Module RewriteEvidenceSupport.

Inductive Context :=
| RuleContext (reference : S.RuleReference) (activation : S.Activation) (input : S.Value)
    (initial final : S.Environment) (output : S.Value) (grade : option S.Value)
| PremiseContext (reference : S.RuleReference) (rule : S.SourceRule) (activation : S.Activation)
    (premise : S.Core.PremiseId) (initial final : S.Environment)
| OrderedContext (reference : S.RuleReference) (rule : S.SourceRule) (activation : S.Activation)
    (roots : list S.Core.PremiseId) (initial final : S.Environment)
| ElementsContext (reference : S.RuleReference) (rule : S.SourceRule) (activation : S.Activation)
    (parameter : S.Core.VariableId) (body : S.Core.PremiseId) (outer : S.Environment) (elements : list S.Value)
| HornContext (judgment : nat) (arguments : list S.Value)
| GoalsContext (arena : S.Arena) (activation : S.Activation) (environment : S.Environment)
    (atoms : list S.JudgmentAtom).

Definition rule_context witness :=
  match witness with E.rule_witness _ reference activation input initial final output grade _ =>
    RuleContext reference activation input initial final output grade end.

Definition ValidLocated meaning theory context view :=
  match context, view with
  | RuleContext reference activation input initial final output grade, E.RuleView witness =>
      E.ValidRule meaning theory reference activation input initial final output grade witness
  | PremiseContext reference rule activation premise initial final, E.PremiseView witness =>
      E.ValidPremise meaning theory reference rule activation premise initial final witness
  | OrderedContext reference rule activation roots initial final, E.OrderedView witness =>
      E.ValidOrdered meaning theory reference rule activation roots initial final witness
  | ElementsContext reference rule activation parameter body outer elements, E.ElementsView witness =>
      E.ValidElements meaning theory reference rule activation parameter body outer elements witness
  | HornContext judgment arguments, E.HornView witness =>
      E.ValidHorn meaning theory judgment arguments witness
  | GoalsContext arena activation environment atoms, E.GoalsView witness =>
      E.ValidGoals meaning theory arena activation environment atoms witness
  | _, _ => False
  end.

Definition project_child theory context parent position : option (Context * E.WitnessView) :=
  match context, parent with
  | RuleContext reference activation _ initial final _ _,
      E.RuleView (E.rule_witness _ _ _ _ _ _ _ _ children) =>
      if Nat.eqb position 8 then
        match S.lookup_rule theory reference with
        | Some rule => Some (OrderedContext reference rule activation
            (S.premise_roots (S.rule_arena rule)) initial final, E.OrderedView children)
        | None => None end
      else None
  | PremiseContext _ _ _ _ _ _, E.PremiseView (E.transition_witness child) =>
      if Nat.eqb position 0 then Some (rule_context child, E.RuleView child) else None
  | PremiseContext reference rule activation premise initial _, E.PremiseView witness =>
      if Nat.eqb position 1 then
        match witness, nth_error (S.premises (S.rule_arena rule)) premise with
        | E.judgment_witness arguments child, Some (S.Judgment atom) =>
            Some (HornContext (S.judgment_id atom) arguments, E.HornView child)
        | E.forall_witness _ children, Some (S.ForAll _ parameter body) =>
            Some (ElementsContext reference rule activation parameter body initial
              (E.witness_elements children), E.ElementsView children)
        | _, _ => None end
      else None
  | OrderedContext reference rule activation (premise :: rest) initial final,
      E.OrderedView (E.ordered_cons _ _ middle child children) =>
      if Nat.eqb position 3 then
        Some (PremiseContext reference rule activation premise initial middle, E.PremiseView child)
      else if Nat.eqb position 4 then
        Some (OrderedContext reference rule activation rest middle final, E.OrderedView children)
      else None
  | ElementsContext reference rule activation parameter body outer (element :: rest),
      E.ElementsView (E.elements_cons _ private child children) =>
      if Nat.eqb position 2 then
        Some (PremiseContext reference rule activation body
          (S.K.enter_forall_scope (S.element_scope activation parameter element outer)) private,
          E.PremiseView child)
      else if Nat.eqb position 3 then
        Some (ElementsContext reference rule activation parameter body outer rest, E.ElementsView children)
      else None
  | HornContext judgment _, E.HornView (E.horn_witness _ index activation environment _ children) =>
      if Nat.eqb position 5 then
        match nth_error (S.source_judgment_clauses theory) index with
        | Some clause => if Nat.eqb judgment (S.judgment_id (S.clause_conclusion clause)) then
            Some (GoalsContext (S.clause_arena clause) activation environment (S.clause_premises clause),
              E.GoalsView children) else None
        | None => None end
      else None
  | GoalsContext arena activation environment (atom :: rest),
      E.GoalsView (E.goals_cons _ arguments child children) =>
      if Nat.eqb position 2 then Some (HornContext (S.judgment_id atom) arguments, E.HornView child)
      else if Nat.eqb position 3 then
        Some (GoalsContext arena activation environment rest, E.GoalsView children)
      else None
  | _, _ => None
  end.

Lemma valid_rule_exposes_its_existing_context :
  forall meaning theory reference activation input initial final output grade witness,
  E.ValidRule meaning theory reference activation input initial final output grade witness ->
  ValidLocated meaning theory (rule_context witness) (E.RuleView witness).
Proof. intros. inversion H; subst. exact H. Qed.

Theorem a_projected_child_retains_its_existing_validity :
  forall meaning theory context parent position child_context child,
  ValidLocated meaning theory context parent ->
  project_child theory context parent position = Some (child_context, child) ->
  ValidLocated meaning theory child_context child.
Proof.
  intros meaning theory context parent position child_context child Hvalid Hstep.
  destruct context; destruct parent; cbn in Hvalid; try contradiction;
    inversion Hvalid; subst; cbn [project_child] in Hstep;
    repeat match goal with
    | Hlookup : S.lookup_rule _ _ = Some _ |- _ => rewrite Hlookup in Hstep
    | Hlookup : nth_error _ _ = Some _ |- _ => rewrite Hlookup in Hstep
    end;
    repeat match type of Hstep with
    | context [if ?test then _ else _] => destruct test eqn:?; try discriminate
    end; try discriminate; inversion Hstep; subst; cbn; try assumption.
  - eapply valid_rule_exposes_its_existing_context; eauto.
  - match goal with H : E.ValidElements _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (E.forall_witness_retains_element_order_and_multiplicity _ _ _ _ _ _ _ _ _ _ H) as Hroster;
      rewrite Hroster; exact H end.
Qed.

Inductive LocatedPath theory : Context -> E.WitnessView -> list nat -> Context -> E.WitnessView -> Prop :=
| located_here : forall context view, LocatedPath theory context view [] context view
| located_child : forall context view position next_context next_view rest final_context final_view,
    project_child theory context view position = Some (next_context, next_view) ->
    LocatedPath theory next_context next_view rest final_context final_view ->
    LocatedPath theory context view (position :: rest) final_context final_view.

Theorem a_located_path_derives_validity_from_the_same_root :
  forall meaning theory context view path final_context final_view,
  LocatedPath theory context view path final_context final_view ->
  ValidLocated meaning theory context view ->
  ValidLocated meaning theory final_context final_view.
Proof.
  intros meaning theory context view path final_context final_view Hpath.
  induction Hpath; intros Hvalid; [exact Hvalid|].
  apply IHHpath. eapply a_projected_child_retains_its_existing_validity; eauto.
Qed.

Theorem one_witness_path_determines_one_context_and_view :
  forall theory context view path left_context left_view right_context right_view,
  LocatedPath theory context view path left_context left_view ->
  LocatedPath theory context view path right_context right_view ->
  left_context = right_context /\ left_view = right_view.
Proof.
  intros theory context view path left_context left_view right_context right_view Hleft.
  revert right_context right_view. induction Hleft; intros right_context right_view Hright.
  - inversion Hright; subst. auto.
  - inversion Hright; subst.
    match goal with Hother : project_child _ _ _ _ = Some _ |- _ =>
      rewrite H in Hother; inversion Hother; subst end.
    eapply IHHleft; eauto.
Qed.

Definition local_value_slice view field : option (nat * list S.Value) :=
  match view with
  | E.RuleView (E.rule_witness _ _ _ input initial final output grade _) =>
      match field with
      | 3 => Some (0, [input]) | 6 => Some (1, [output])
      | 4 => Some (2, E.environment_values initial)
      | 5 => Some (2 + length (E.environment_values initial), E.environment_values final)
      | 7 => Some (2 + length (E.environment_values initial) + length (E.environment_values final),
          E.grade_values grade)
      | _ => None end
  | E.PremiseView (E.freshness_witness variable target) =>
      match field with 0 => Some (0, [variable]) | 1 => Some (1, [target]) | _ => None end
  | E.PremiseView (E.judgment_witness arguments _) =>
      match field with 0 => Some (0, arguments) | _ => None end
  | E.PremiseView (E.forall_witness collection _) =>
      match field with 0 => Some (0, [collection]) | _ => None end
  | E.PremiseView (E.intrinsic_witness _ inputs outputs) =>
      match field with 1 => Some (0, inputs) | 2 => Some (length inputs, outputs) | _ => None end
  | E.OrderedView (E.ordered_nil environment) =>
      match field with 0 => Some (0, E.environment_values environment) | _ => None end
  | E.OrderedView (E.ordered_cons _ initial middle _ _) =>
      match field with
      | 1 => Some (0, E.environment_values initial)
      | 2 => Some (length (E.environment_values initial), E.environment_values middle)
      | _ => None end
  | E.ElementsView (E.elements_cons element private _ _) =>
      match field with
      | 0 => Some (0, [element]) | 1 => Some (1, E.environment_values private) | _ => None end
  | E.HornView (E.horn_witness _ _ _ environment arguments _) =>
      match field with
      | 4 => Some (0, arguments)
      | 3 => Some (length arguments, E.environment_values environment)
      | _ => None end
  | E.GoalsView (E.goals_cons _ arguments _ _) =>
      match field with 1 => Some (0, arguments) | _ => None end
  | _ => None
  end.

Definition child_value_slice view field : option (nat * E.WitnessView) :=
  match view with
  | E.RuleView (E.rule_witness _ _ _ _ initial final _ grade children) =>
      match field with
      | 8 => Some (2 + length (E.environment_values initial) + length (E.environment_values final) +
          length (E.grade_values grade), E.OrderedView children)
      | _ => None end
  | E.PremiseView (E.transition_witness child) =>
      match field with 0 => Some (0, E.RuleView child) | _ => None end
  | E.PremiseView (E.judgment_witness arguments child) =>
      match field with 1 => Some (length arguments, E.HornView child) | _ => None end
  | E.PremiseView (E.forall_witness _ children) =>
      match field with 1 => Some (1, E.ElementsView children) | _ => None end
  | E.OrderedView (E.ordered_cons _ initial middle child rest) =>
      match field with
      | 3 => Some (length (E.environment_values initial) + length (E.environment_values middle),
          E.PremiseView child)
      | 4 => Some (length (E.environment_values initial) + length (E.environment_values middle) +
          length (E.premise_values child), E.OrderedView rest)
      | _ => None end
  | E.ElementsView (E.elements_cons _ private child rest) =>
      match field with
      | 2 => Some (1 + length (E.environment_values private), E.PremiseView child)
      | 3 => Some (1 + length (E.environment_values private) + length (E.premise_values child),
          E.ElementsView rest)
      | _ => None end
  | E.HornView (E.horn_witness _ _ _ environment arguments children) =>
      match field with
      | 5 => Some (length arguments + length (E.environment_values environment), E.GoalsView children)
      | _ => None end
  | E.GoalsView (E.goals_cons _ arguments child rest) =>
      match field with
      | 2 => Some (length arguments, E.HornView child)
      | 3 => Some (length arguments + length (E.horn_values child), E.GoalsView rest)
      | _ => None end
  | _ => None
  end.

Lemma a_local_slice_selects_the_exact_retained_entry :
  forall view field offset values entry value,
  local_value_slice view field = Some (offset, values) ->
  nth_error values entry = Some value ->
  nth_error (E.retained_values view) (offset + entry) = Some value.
Proof.
  intros view field offset values entry value Hslice Hentry.
  assert (Hbound : entry < length values) by (apply nth_error_Some; rewrite Hentry; discriminate).
  destruct view as [w|w|w|w|w|w]; destruct w;
    destruct field as [|[|[|[|[|[|[|[|[|field]]]]]]]]];
    cbn [local_value_slice] in Hslice; try discriminate; inversion Hslice; subst;
    cbn [E.retained_values E.rule_values E.premise_values E.ordered_values
      E.element_values E.horn_values E.goal_values];
    repeat match goal with H : nth_error [_] ?index = Some _ |- _ =>
      destruct index as [|[|index]]; cbn in H; try discriminate; inversion H; subst end;
    cbn; repeat rewrite <- Nat.add_assoc;
    repeat first [progress cbn | rewrite nth_error_app1 by (repeat rewrite length_app; lia) |
                  rewrite nth_error_app2 by (repeat rewrite length_app; lia)];
    cbn; try reflexivity;
    try match goal with H : nth_error ?items ?index = Some ?found |-
      nth_error ?items ?actual = Some ?found => replace actual with index by lia; exact H end.
  all: repeat match goal with |- context [(?left + ?right) - ?left] =>
    replace (left + right - left) with right by lia end.
  all: rewrite nth_error_app1 by exact Hbound; exact Hentry.
Qed.

Lemma a_child_slice_selects_the_exact_retained_entry :
  forall view field offset child index value,
  child_value_slice view field = Some (offset, child) ->
  nth_error (E.retained_values child) index = Some value ->
  nth_error (E.retained_values view) (offset + index) = Some value.
Proof.
  intros view field offset child index value Hslice Hentry.
  assert (Hbound : index < length (E.retained_values child)) by
    (apply nth_error_Some; rewrite Hentry; discriminate).
  destruct view as [w|w|w|w|w|w]; destruct w;
    destruct field as [|[|[|[|[|[|[|[|[|field]]]]]]]]];
    cbn [child_value_slice] in Hslice; try discriminate; inversion Hslice; subst;
    cbn [E.retained_values E.rule_values E.premise_values E.ordered_values
      E.element_values E.horn_values E.goal_values] in *;
    cbn; repeat rewrite <- Nat.add_assoc;
    repeat first [rewrite nth_error_app1 by (repeat rewrite length_app; lia) |
                  rewrite nth_error_app2 by (repeat rewrite length_app; lia)];
    cbn; match goal with H : nth_error ?items ?entry = Some ?found |-
      nth_error ?items ?actual = Some ?found => replace actual with entry by lia; exact H end.
Qed.

Inductive ValueCoordinateAt : E.WitnessView -> nat -> list nat -> nat -> nat -> S.Value -> Prop :=
| coordinate_local : forall view field offset values entry value,
    local_value_slice view field = Some (offset, values) ->
    nth_error values entry = Some value ->
    ValueCoordinateAt view (offset + entry) [] field entry value
| coordinate_child : forall view child_field offset child index path field entry value,
    child_value_slice view child_field = Some (offset, child) ->
    ValueCoordinateAt child index path field entry value ->
    ValueCoordinateAt view (offset + index) (child_field :: path) field entry value.

Theorem each_value_coordinate_selects_its_exact_retained_index :
  forall view index path field entry value,
  ValueCoordinateAt view index path field entry value ->
  nth_error (E.retained_values view) index = Some value.
Proof.
  intros view index path field entry value Hcoordinate. induction Hcoordinate.
  - eapply a_local_slice_selects_the_exact_retained_entry; eauto.
  - eapply a_child_slice_selects_the_exact_retained_entry; eauto.
Qed.

Theorem one_value_coordinate_determines_its_index_and_source_value :
  forall view left_index path field entry left_value right_index right_value,
  ValueCoordinateAt view left_index path field entry left_value ->
  ValueCoordinateAt view right_index path field entry right_value ->
  left_index = right_index /\ left_value = right_value.
Proof.
  intros view left_index path field entry left_value right_index right_value Hleft.
  revert right_index right_value. induction Hleft; intros right_index right_value Hright.
  - inversion Hright; subst.
    match goal with Hother : local_value_slice _ _ = Some _ |- _ =>
      rewrite H in Hother; inversion Hother; subst end.
    split; [reflexivity|congruence].
  - inversion Hright; subst.
    match goal with Hother : child_value_slice _ _ = Some _ |- _ =>
      rewrite H in Hother; inversion Hother; subst end.
    destruct (IHHleft _ _ ltac:(eassumption)) as [Hindex Hvalue]. auto.
Qed.


Definition CoordinatesCover view offset values :=
  forall index value, nth_error values index = Some value ->
  exists path field entry, ValueCoordinateAt view (offset + index) path field entry value.

Lemma a_local_slice_has_complete_coordinates :
  forall view field offset values,
  local_value_slice view field = Some (offset, values) -> CoordinatesCover view offset values.
Proof.
  intros view field offset values Hslice index value Hentry.
  exists [], field, index. econstructor; eauto.
Qed.

Lemma a_child_slice_preserves_coordinate_coverage :
  forall view field offset child,
  child_value_slice view field = Some (offset, child) ->
  CoordinatesCover child 0 (E.retained_values child) ->
  CoordinatesCover view offset (E.retained_values child).
Proof.
  intros view field offset child Hslice Hchild index value Hentry.
  destruct (Hchild index value Hentry) as [path [local_field [entry Hcoordinate]]].
  exists (field :: path), local_field, entry. econstructor; eauto.
Qed.

Lemma appended_slices_preserve_coordinate_coverage :
  forall view offset left right,
  CoordinatesCover view offset left ->
  CoordinatesCover view (offset + length left) right ->
  CoordinatesCover view offset (left ++ right).
Proof.
  intros view offset left right Hleft Hright index value Hentry.
  destruct (Nat.lt_ge_cases index (length left)) as [Hbefore|Hafter].
  - rewrite nth_error_app1 in Hentry by exact Hbefore. now apply Hleft.
  - rewrite nth_error_app2 in Hentry by exact Hafter.
    destruct (Hright _ _ Hentry) as [path [field [entry Hcoordinate]]].
    exists path, field, entry. replace (offset + index) with
      (offset + length left + (index - length left)) by lia. exact Hcoordinate.
Qed.

Local Ltac cover_local field :=
  match goal with |- CoordinatesCover ?view ?offset ?values =>
    exact (a_local_slice_has_complete_coordinates view field offset values eq_refl) end.
Local Ltac cover_child field :=
  match goal with Hchild : CoordinatesCover ?child 0 _ |-
      CoordinatesCover ?view ?offset _ =>
    exact (a_child_slice_preserves_coordinate_coverage view field offset child eq_refl Hchild) end.
Local Ltac cover_retained_slices :=
  first [solve [cover_local 0] | solve [cover_local 1] | solve [cover_local 2] |
    solve [cover_local 3] | solve [cover_local 4] | solve [cover_local 5] |
    solve [cover_local 6] | solve [cover_local 7] |
    solve [cover_child 0] | solve [cover_child 1] | solve [cover_child 2] |
    solve [cover_child 3] | solve [cover_child 4] | solve [cover_child 5] |
    solve [cover_child 8] |
    solve [intros index value Hentry; destruct index; discriminate] |
    (match goal with |- CoordinatesCover _ _ (_ ++ _) =>
       apply appended_slices_preserve_coordinate_coverage end;
     cbn [length]; cover_retained_slices) |
    (match goal with |- CoordinatesCover ?view ?offset (?head :: ?tail) =>
       lazymatch tail with [] => fail | _ =>
         change (CoordinatesCover view offset ([head] ++ tail)) end end;
     apply appended_slices_preserve_coordinate_coverage; cbn [length]; cover_retained_slices)].

Theorem every_retained_value_index_has_a_coordinate :
  forall view, CoordinatesCover view 0 (E.retained_values view).
Proof.
  assert (Hall :
    (forall witness, CoordinatesCover (E.RuleView witness) 0 (E.rule_values witness)) /\
    (forall witness, CoordinatesCover (E.PremiseView witness) 0 (E.premise_values witness)) /\
    (forall witness, CoordinatesCover (E.OrderedView witness) 0 (E.ordered_values witness)) /\
    (forall witness, CoordinatesCover (E.ElementsView witness) 0 (E.element_values witness)) /\
    (forall witness, CoordinatesCover (E.HornView witness) 0 (E.horn_values witness)) /\
    (forall witness, CoordinatesCover (E.GoalsView witness) 0 (E.goal_values witness))).
  { apply E.WitnessData_mutual; intros;
      cbn [E.rule_values E.premise_values E.ordered_values E.element_values E.horn_values E.goal_values];
      cover_retained_slices. }
  destruct Hall as [Hr [Hp [Ho [He [Hh Hg]]]]]. destruct view; cbn; auto.
Qed.

Definition ReadbackAt codecs layouts arena root view :=
  match view with
  | E.RuleView witness => R.RuleAt codecs layouts arena root witness
  | E.PremiseView witness => R.PremiseAt codecs layouts arena root witness
  | E.OrderedView witness => R.OrderedAt codecs layouts arena root witness
  | E.ElementsView witness => R.ElementsAt codecs layouts arena root witness
  | E.HornView witness => R.HornAt codecs layouts arena root witness
  | E.GoalsView witness => R.GoalsAt codecs layouts arena root witness
  end.

Definition child_position parent child :=
  match parent, child with
  | E.RuleView _, E.OrderedView _ => Some 8
  | E.PremiseView (E.transition_witness _), E.RuleView _ => Some 0
  | E.PremiseView (E.judgment_witness _ _), E.HornView _ => Some 1
  | E.PremiseView (E.forall_witness _ _), E.ElementsView _ => Some 1
  | E.OrderedView _, E.PremiseView _ => Some 3
  | E.OrderedView _, E.OrderedView _ => Some 4
  | E.ElementsView _, E.PremiseView _ => Some 2
  | E.ElementsView _, E.ElementsView _ => Some 3
  | E.HornView _, E.GoalsView _ => Some 5
  | E.GoalsView _, E.HornView _ => Some 2
  | E.GoalsView _, E.GoalsView _ => Some 3
  | _, _ => None
  end.

Inductive FieldValueAt codecs layouts arena root field : nat -> nat -> S.Value -> Prop :=
| field_direct : forall tag fields value_root value,
    R.QuoteNodeAt codecs layouts arena root tag None fields ->
    nth_error fields field = Some (A.TypedChild value_root) ->
    R.LogicAt codecs layouts arena value_root value ->
    FieldValueAt codecs layouts arena root field 0 value_root value
| field_sequence : forall tag fields roots entry value_root value,
    R.QuoteNodeAt codecs layouts arena root tag None fields ->
    nth_error fields field = Some (A.TypedSequence roots) ->
    nth_error roots entry = Some value_root ->
    R.LogicAt codecs layouts arena value_root value ->
    FieldValueAt codecs layouts arena root field entry value_root value
| field_optional : forall tag fields value_root value,
    R.QuoteNodeAt codecs layouts arena root tag None fields ->
    nth_error fields field = Some (A.TypedOptional (Some value_root)) ->
    R.LogicAt codecs layouts arena value_root value ->
    FieldValueAt codecs layouts arena root field 0 value_root value
| field_environment : forall tag fields environment_root environment roots entry
    binding_root slot_root value_root slot value,
    R.QuoteNodeAt codecs layouts arena root tag None fields ->
    nth_error fields field = Some (A.TypedChild environment_root) ->
    R.EnvironmentAt codecs layouts arena environment_root environment ->
    nth_error environment entry = Some (slot, value) ->
    R.QuoteNodeAt codecs layouts arena environment_root R.EnvironmentTag None [A.TypedSequence roots] ->
    nth_error roots entry = Some binding_root ->
    R.EnvironmentEntryAt codecs layouts arena binding_root (slot, value) ->
    R.QuoteNodeAt codecs layouts arena binding_root R.EnvironmentEntryTag None
      [A.TypedChild slot_root; A.TypedChild value_root] ->
    R.LogicAt codecs layouts arena value_root value ->
    FieldValueAt codecs layouts arena root field entry value_root value.

Lemma a_sequence_entry_has_its_exact_physical_field :
  forall codecs layouts arena root field tag fields roots values entry value,
  R.QuoteNodeAt codecs layouts arena root tag None fields ->
  nth_error fields field = Some (A.TypedSequence roots) ->
  Forall2 (R.LogicAt codecs layouts arena) roots values ->
  nth_error values entry = Some value ->
  exists value_root, FieldValueAt codecs layouts arena root field entry value_root value.
Proof.
  intros codecs layouts arena root field tag fields roots values entry value Hnode Hfield Hroster Hentry.
  pose proof (PE.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hroster) as Hlength.
  assert (Hbound : entry < length values) by (apply nth_error_Some; rewrite Hentry; discriminate).
  destruct (PE.bounded_positions_select_existing_nodes _ roots entry ltac:(lia)) as [value_root Hroot].
  pose proof (PA.ordered_related_rosters_retain_both_lookups _ _ _ _ _ Hroster
    entry value_root value Hroot Hentry) as Hvalue.
  exists value_root. eapply field_sequence; eauto.
Qed.

Lemma an_environment_entry_has_its_exact_physical_field :
  forall codecs layouts arena root field tag fields environment_root environment entry value,
  R.QuoteNodeAt codecs layouts arena root tag None fields ->
  nth_error fields field = Some (A.TypedChild environment_root) ->
  R.EnvironmentAt codecs layouts arena environment_root environment ->
  nth_error (E.environment_values environment) entry = Some value ->
  exists value_root, FieldValueAt codecs layouts arena root field entry value_root value.
Proof.
  intros codecs layouts arena root field tag fields environment_root environment entry value
    Hnode Hfield Henvironment Hentry.
  unfold E.environment_values in Hentry. rewrite nth_error_map in Hentry.
  destruct (nth_error environment entry) as [[slot observed]|] eqn:Hbinding; cbn in Hentry;
    try discriminate. inversion Hentry; subst observed.
  inversion Henvironment as [found roots bindings Hshape Hroster]; subst.
  pose proof (PE.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hroster) as Hlength.
  assert (Hbound : entry < length environment) by (apply nth_error_Some; rewrite Hbinding; discriminate).
  assert (Hroots : entry < length roots) by (rewrite Hlength; exact Hbound).
  destruct (PE.bounded_positions_select_existing_nodes _ roots entry Hroots) as [binding_root Hroot].
  pose proof (PA.ordered_related_rosters_retain_both_lookups _ _ _ _ _ Hroster
    entry binding_root (slot, value) Hroot Hbinding) as Hreadback.
  inversion Hreadback; subst. eexists. eapply field_environment; eauto.
Qed.

Theorem every_local_coordinate_has_its_exact_physical_field :
  forall codecs layouts arena root view field offset values entry value,
  ReadbackAt codecs layouts arena root view ->
  local_value_slice view field = Some (offset, values) ->
  nth_error values entry = Some value ->
  exists value_root, FieldValueAt codecs layouts arena root field entry value_root value.
Proof.
  intros codecs layouts arena root view field offset values entry value Hreadback Hslice Hentry.
  destruct view as [w|w|w|w|w|w]; cbn in Hreadback; inversion Hreadback; subst;
    destruct field as [|[|[|[|[|[|[|[|[|field]]]]]]]]];
    cbn [local_value_slice] in Hslice; try discriminate; inversion Hslice; subst;
    try solve [eapply a_sequence_entry_has_its_exact_physical_field;
      [eassumption|reflexivity|eassumption|eassumption]];
    try solve [eapply an_environment_entry_has_its_exact_physical_field;
      [eassumption|reflexivity|eassumption|eassumption]];
    repeat match goal with H : nth_error [_] ?index = Some _ |- _ =>
      destruct index as [|[|index]]; cbn in H; try discriminate; inversion H; subst end;
    try solve [eexists; eapply field_direct; [eassumption|reflexivity|eassumption]].
  match goal with H : R.OptionalAt _ ?optional_root ?optional_value |- _ =>
    destruct optional_root, optional_value; cbn [R.OptionalAt] in H; try contradiction end;
    cbn [E.grade_values] in Hentry; destruct entry as [|[|entry]]; cbn in Hentry;
    try discriminate; inversion Hentry; subst;
    eexists; eapply field_optional; [eassumption|reflexivity|eassumption].
Qed.

Theorem a_physical_field_retains_its_exact_logic_readback :
  forall codecs layouts arena root field entry value_root value,
  FieldValueAt codecs layouts arena root field entry value_root value ->
  R.LogicAt codecs layouts arena value_root value.
Proof. intros. inversion H; subst; assumption. Qed.

Inductive ReadbackPath codecs layouts arena : nat -> E.WitnessView ->
    list nat -> nat -> E.WitnessView -> Prop :=
| path_here : forall root view,
    ReadbackAt codecs layouts arena root view ->
    ReadbackPath codecs layouts arena root view [] root view
| path_child : forall root view position child_root child rest target found tag fields,
    ReadbackAt codecs layouts arena root view ->
    E.ChildWitness view child -> child_position view child = Some position ->
    R.QuoteNodeAt codecs layouts arena root tag None fields ->
    nth_error fields position = Some (A.TypedChild child_root) ->
    ReadbackPath codecs layouts arena child_root child rest target found ->
    ReadbackPath codecs layouts arena root view (position :: rest) target found.

Theorem a_witness_path_retains_the_exact_final_readback :
  forall codecs layouts arena root view path target found,
  ReadbackPath codecs layouts arena root view path target found ->
  ReadbackAt codecs layouts arena target found.
Proof. intros codecs layouts arena root view path target found Hpath. induction Hpath; auto. Qed.

Definition GuardOccurrenceAt codecs layouts arena root witness path target payload commitment :=
  ReadbackPath codecs layouts arena root (E.RuleView witness) path target
    (E.PremiseView (E.guard_witness payload commitment)).

Section ReadbackObservations.
Context {Retained : Type}.

Record ValueReadback := value_readback {
  value_retained : Retained;
  value_path : list nat;
  value_root : nat;
  value_field : nat;
  value_entry : nat;
  value_location : Context;
  value_view : E.WitnessView;
  value_quote_root : nat;
  value_arena : S.Arena;
  value_activation : S.Activation;
  value_environment : S.Environment;
  value_term : option S.Core.TermId;
  value_slot : option S.K.ScopedVariable;
  value_binding_position : option nat;
  value_source : S.Value;
  value_observed : F.Value;
  value_owner : S.SourceOwner;
  value_object_root : nat;
  value_object_frames : list RS.O.Frame;
  value_expected_sort : nat;
  value_object_graph : RS.EG.EGraph;
  value_object_class : RS.EG.ClassId;
  value_source_roots : list nat;
  value_source_chunks : list RewriteInstalledValueAdoption.Arena.SourceChunk;
  value_emitted : list RewriteInstalledValueAdoption.P.MachineNode;
  value_classes : list nat;
  value_concrete : list RewriteInstalledValueAdoption.E.NodeObservation;
  value_binder_roster : nat -> list F.Binding
}.

Definition CallFrameAt (row : ValueReadback) source_arena activation environment :=
  value_arena row = source_arena /\ value_activation row = activation /\
  value_environment row = environment.

Definition TermCallAt (row : ValueReadback) source_arena activation environment term :=
  CallFrameAt row source_arena activation environment /\ value_term row = Some term /\
  value_slot row = None /\ value_binding_position row = None.

Definition StoredEntryCallAt (row : ValueReadback) source_arena activation environment position :=
  CallFrameAt row source_arena activation environment /\ value_term row = None /\
  value_binding_position row = Some position /\
  exists slot, value_slot row = Some slot /\ nth_error environment position = Some (slot, value_source row).

Definition SlotCallAt (row : ValueReadback) source_arena activation environment variable :=
  CallFrameAt row source_arena activation environment /\ value_term row = None /\
  value_slot row = Some (S.slot activation variable) /\ value_binding_position row = None /\
  S.lookup activation variable environment = Some (value_source row).

Definition ArgumentCallAt observations theory (row : ValueReadback) source_arena activation environment arguments roots :=
  exists term,
    nth_error roots (value_entry row) = Some term /\
    nth_error arguments (value_entry row) = Some (value_source row) /\
    Forall2 (fun root value => S.instantiation_observed observations theory source_arena
      activation root environment value) roots arguments /\
    TermCallAt row source_arena activation environment term.

Theorem an_argument_call_retains_the_actual_source_instantiation :
  forall observations theory row source_arena activation environment arguments roots,
  ArgumentCallAt observations theory row source_arena activation environment arguments roots ->
  exists term, nth_error roots (value_entry row) = Some term /\
    TermCallAt row source_arena activation environment term /\
    S.instantiation_observed observations theory source_arena activation term environment (value_source row).
Proof.
  intros observations theory row source_arena activation environment arguments roots
    [term [Hroot [Hvalue [Harguments Hcall]]]].
  exists term. split; [exact Hroot|]. split; [exact Hcall|].
  exact (PA.ordered_related_rosters_retain_both_lookups _ _ _ _ _ Harguments
    (value_entry row) term (value_source row) Hroot Hvalue).
Qed.

Definition LocalCallAt observations theory (row : ValueReadback) :=
  match value_location row, value_view row, value_field row with
  | RuleContext reference activation input initial final output grade, E.RuleView _, 3 =>
      value_entry row = 0 /\ value_source row = input /\
      exists rule, S.lookup_rule theory reference = Some rule /\
        TermCallAt row (S.rule_arena rule) activation initial (S.rule_left rule) /\
        S.match_observed observations theory (S.rule_arena rule) activation (S.rule_left rule) input initial
  | RuleContext reference activation _ _ final output _, E.RuleView _, 6 =>
      value_entry row = 0 /\ value_source row = output /\
      exists rule, S.lookup_rule theory reference = Some rule /\
        TermCallAt row (S.rule_arena rule) activation final (S.rule_right rule) /\
        S.instantiation_observed observations theory (S.rule_arena rule) activation (S.rule_right rule) final output
  | RuleContext reference activation _ _ final _ grade, E.RuleView _, 7 =>
      value_entry row = 0 /\ grade = Some (value_source row) /\
      exists rule term, S.lookup_rule theory reference = Some rule /\ S.rule_grade rule = Some term /\
        TermCallAt row (S.rule_arena rule) activation final term /\
        S.instantiation_observed observations theory (S.rule_arena rule) activation term final (value_source row)
  | RuleContext reference activation _ initial _ _ _, E.RuleView _, 4 =>
      exists rule, S.lookup_rule theory reference = Some rule /\
        StoredEntryCallAt row (S.rule_arena rule) activation initial (value_entry row)
  | RuleContext reference activation _ _ final _ _, E.RuleView _, 5 =>
      exists rule, S.lookup_rule theory reference = Some rule /\
        StoredEntryCallAt row (S.rule_arena rule) activation final (value_entry row)
  | PremiseContext _ rule activation premise initial _, E.PremiseView (E.freshness_witness _ _), 0 =>
      value_entry row = 0 /\
      exists variable target remainder,
        nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Freshness variable target remainder) /\
        SlotCallAt row (S.rule_arena rule) activation initial variable
  | PremiseContext _ rule activation premise initial _, E.PremiseView (E.freshness_witness _ _), 1 =>
      value_entry row = 0 /\
      exists variable target remainder,
        nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Freshness variable target remainder) /\
        SlotCallAt row (S.rule_arena rule) activation initial target
  | PremiseContext _ rule activation premise initial _, E.PremiseView (E.judgment_witness arguments _), 0 =>
      exists atom, nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Judgment atom) /\
        ArgumentCallAt observations theory row (S.rule_arena rule) activation initial arguments (S.judgment_terms atom)
  | PremiseContext _ rule activation premise initial _, E.PremiseView (E.forall_witness _ _), 0 =>
      value_entry row = 0 /\
      exists collection parameter body,
        nth_error (S.premises (S.rule_arena rule)) premise = Some (S.ForAll collection parameter body) /\
        SlotCallAt row (S.rule_arena rule) activation initial collection
  | PremiseContext _ rule activation premise initial _, E.PremiseView (E.intrinsic_witness invocation inputs _), 1 =>
      nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Intrinsic invocation) /\
      S.ReadSlots activation initial (S.Intr.invocation_inputs invocation) inputs /\
      nth_error inputs (value_entry row) = Some (value_source row) /\
      exists variable, nth_error (S.Intr.invocation_inputs invocation) (value_entry row) = Some variable /\
        SlotCallAt row (S.rule_arena rule) activation initial variable
  | PremiseContext _ rule activation premise initial final,
      E.PremiseView (E.intrinsic_witness invocation _ outputs), 2 =>
      nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Intrinsic invocation) /\
      S.FreshBindings activation initial (S.Intr.invocation_outputs invocation) outputs final /\
      nth_error outputs (value_entry row) = Some (value_source row) /\
      exists variable, nth_error (S.Intr.invocation_outputs invocation) (value_entry row) = Some variable /\
        SlotCallAt row (S.rule_arena rule) activation final variable
  | OrderedContext _ rule activation _ _ _, E.OrderedView (E.ordered_nil environment), 0 =>
      StoredEntryCallAt row (S.rule_arena rule) activation environment (value_entry row)
  | OrderedContext _ rule activation _ _ _, E.OrderedView (E.ordered_cons _ initial _ _ _), 1 =>
      StoredEntryCallAt row (S.rule_arena rule) activation initial (value_entry row)
  | OrderedContext _ rule activation _ _ _, E.OrderedView (E.ordered_cons _ _ middle _ _), 2 =>
      StoredEntryCallAt row (S.rule_arena rule) activation middle (value_entry row)
  | ElementsContext _ rule activation parameter _ outer _, E.ElementsView (E.elements_cons element _ _ _), 0 =>
      value_entry row = 0 /\ value_source row = element /\
      StoredEntryCallAt row (S.rule_arena rule) activation
        (S.K.enter_forall_scope (S.element_scope activation parameter element outer)) 0
  | ElementsContext _ rule activation _ _ _ _, E.ElementsView (E.elements_cons _ private _ _), 1 =>
      StoredEntryCallAt row (S.rule_arena rule) activation private (value_entry row)
  | HornContext judgment _, E.HornView (E.horn_witness _ index activation environment _ _), 3 =>
      exists clause, nth_error (S.source_judgment_clauses theory) index = Some clause /\
        S.judgment_id (S.clause_conclusion clause) = judgment /\
        StoredEntryCallAt row (S.clause_arena clause) activation environment (value_entry row)
  | HornContext judgment _, E.HornView (E.horn_witness _ index activation environment arguments _), 4 =>
      exists clause, nth_error (S.source_judgment_clauses theory) index = Some clause /\
        S.judgment_id (S.clause_conclusion clause) = judgment /\
        ArgumentCallAt observations theory row (S.clause_arena clause) activation environment
          arguments (S.judgment_terms (S.clause_conclusion clause))
  | GoalsContext source_arena activation environment (atom :: _),
      E.GoalsView (E.goals_cons _ arguments _ _), 1 =>
      ArgumentCallAt observations theory row source_arena activation environment arguments (S.judgment_terms atom)
  | _, _, _ => False
  end.

End ReadbackObservations.

Record GuardReadback := guard_readback {
  guard_path : list nat;
  guard_root : nat;
  guard_reference : S.RuleReference;
  guard_rule : S.SourceRule;
  guard_activation : S.Activation;
  guard_premise : S.Core.PremiseId;
  guard_environment : S.Environment;
  guard_payload : S.Bytes;
  guard_commitment : S.Bytes;
  guard_support : option (list nat)
}.

Definition composition_arena (guarded : bool) : S.Arena := {|
  S.variables := []; S.terms := [ET.control_node];
  S.premises := if guarded then [S.Guard [7] [8]] else [];
  S.premise_roots := if guarded then [0] else [] |}.
Definition composition_rule (guarded : bool) : S.SourceRule := {|
  S.rule_arena := composition_arena guarded;
  S.rule_left := 0; S.rule_right := 0; S.rule_grade := None |}.
Definition composition_theory (guarded : bool) : S.SourceTheory := {|
  S.source_owner := ET.control_owner; S.source_rewrites := [composition_rule guarded];
  S.source_equations := []; S.source_judgment_clauses := [] |}.
Definition composition_children (guarded : bool) :=
  if guarded then E.ordered_cons 0 [] [] (E.guard_witness [7] [8]) (E.ordered_nil [])
  else E.ordered_nil [].
Definition composition_witness (guarded : bool) :=
  E.rule_witness ET.control_owner (S.RewriteRef 0) 0 ET.control_value [] []
    ET.control_value None (composition_children guarded).
Definition composition_observations : S.PrimitiveObservations := {|
  S.match_observed := S.term_matches ET.control_meaning;
  S.instantiation_observed := S.term_instantiates ET.control_meaning;
  S.freshness_observed := S.freshness_true ET.control_meaning;
  S.elements_observed := S.collection_has_elements ET.control_meaning;
  S.intrinsic_observed := S.intrinsic_computes ET.control_meaning;
  S.guard_observed := S.guard_true ET.control_meaning |}.

Example composition_witnesses_use_existing_validity : forall guarded,
  ValidLocated ET.control_meaning (composition_theory guarded)
    (rule_context (composition_witness guarded)) (E.RuleView (composition_witness guarded)).
Proof.
  intros guarded. cbn [ValidLocated rule_context composition_witness].
  eapply E.valid_rule with (rule := composition_rule guarded).
  - reflexivity.
  - repeat split.
  - destruct guarded; cbn [composition_rule composition_arena S.rule_arena S.premise_roots composition_children].
    + econstructor; [eapply E.valid_guard; [reflexivity|repeat split]|constructor].
    + constructor.
  - repeat split.
  - constructor.
Qed.

Example composition_witnesses_use_the_existing_codec : forall guarded,
  exists items arena root,
    A.materialize_adapter_items ET.control_codecs items = Some arena /\
    A.adapter_run (length items) ET.control_codecs items [] = A.AdapterDone arena /\
    C.well_formed_arena arena /\
    R.RuleAt ET.control_codecs ET.control_layouts arena root (composition_witness guarded).
Proof.
  intros guarded.
  assert (Hadmitted : Forall (R.NaturalAdmitted ET.control_codecs ET.control_layouts)
    (R.rule_metadata_naturals (composition_witness guarded))).
  { apply Forall_forall. intros value _. exists (Some (C.scalar 19 [value])). reflexivity. }
  assert (Hempty : C.well_formed_arena ([] : C.CoreArena)).
  { intros [|index] fields Hnth; discriminate. }
  destruct (R.complete_rule_witness_round_trip_uses_the_existing_adapter
    ET.control_codecs ET.control_layouts [50] (composition_witness guarded) []
    ET.control_layouts_are_checked Hempty Hadmitted)
    as [items [arena [root [_ [Hmaterialize [Hrun [Hshape [_ [_ [Hread _]]]]]]]]]].
  exists items, arena, root. auto.
Qed.

Lemma an_empty_control_tail_has_no_guard : forall codecs layouts arena root path target payload commitment,
  ~ ReadbackPath codecs layouts arena root (E.OrderedView (E.ordered_nil [])) path target
    (E.PremiseView (E.guard_witness payload commitment)).
Proof.
  intros codecs layouts arena root path target payload commitment Hpath.
  inversion Hpath; subst.
  match goal with H : E.ChildWitness _ _ |- _ => inversion H end.
Qed.

Example the_no_guard_control_has_no_guard_occurrence : forall arena root path target payload commitment,
  ~ GuardOccurrenceAt ET.control_codecs ET.control_layouts arena root (composition_witness false)
    path target payload commitment.
Proof.
  intros arena root path target payload commitment Hpath. inversion Hpath; subst.
  match goal with H : E.ChildWitness _ _ |- _ => inversion H; subst end.
  eapply an_empty_control_tail_has_no_guard; eassumption.
Qed.

Example the_one_guard_control_has_one_exact_occurrence : forall arena root,
  R.RuleAt ET.control_codecs ET.control_layouts arena root (composition_witness true) ->
  exists guard_root,
    GuardOccurrenceAt ET.control_codecs ET.control_layouts arena root (composition_witness true)
      [8; 3] guard_root [7] [8] /\
    forall path target payload commitment,
      GuardOccurrenceAt ET.control_codecs ET.control_layouts arena root (composition_witness true)
        path target payload commitment ->
      path = [8; 3] /\ target = guard_root /\ payload = [7] /\ commitment = [8].
Proof.
  intros arena root Hread.
  inversion Hread; subst.
  match goal with H : R.OrderedAt _ _ _ _ _ |- _ =>
    cbn [composition_children] in H; inversion H; subst end.
  match goal with H : R.PremiseAt _ _ _ ?target (E.guard_witness [7] [8]) |- _ => exists target end.
  split.
  - eapply path_child; [exact Hread|constructor|reflexivity|eassumption|reflexivity|].
    eapply path_child; [eassumption|constructor|reflexivity|eassumption|reflexivity|].
    constructor. eassumption.
  - intros path target payload commitment Hpath.
    unfold GuardOccurrenceAt, composition_witness, composition_children in Hpath.
    repeat match goal with
    | H : E.ChildWitness _ _ |- _ => inversion H; clear H; subst
    | H : child_position _ _ = _ |- _ => cbn [child_position] in H; inversion H; clear H; subst
    | H : ReadbackPath _ _ _ _ _ _ _ _ |- _ => inversion H; clear H; subst
    end.
    repeat match goal with
    | Hleft : R.QuoteNodeAt ET.control_codecs ET.control_layouts ?a ?r _ _ _,
      Hright : R.QuoteNodeAt ET.control_codecs ET.control_layouts ?a ?r _ _ _ |- _ =>
        let Hfields := fresh "Hfields" in
        pose proof (R.checked_node_readback_determines_the_exact_tag_and_fields
          _ _ _ _ _ _ _ _ _ _ _ ET.control_layouts_are_checked Hleft Hright) as Hfields;
        clear Hright; destruct Hfields as [_ [_ Hfields]]; inversion Hfields; clear Hfields; subst
    | H : nth_error (_ :: _) _ = Some _ |- _ => cbn in H; inversion H; clear H; subst
    end.
    repeat split; reflexivity.
Qed.

Section SourceBoundary.
Context {Retained : Type}.
Context {Source Category Variant Entry Grammar Bindings Field : Type}.
Variable categories : Source -> list Category.
Variable category_name : Category -> string.
Variable category_tag : Category -> nat.
Variable roster : Source -> Category -> list Variant.
Variable layout : Source -> Category -> list Entry.
Variable source_kind : Variant -> RS.B.SourceKind.
Variable variant_label : Variant -> string.
Variable entry_variant : Entry -> Variant.
Variable constructor_tag : Entry -> nat.
Variable accepted_discriminant : Entry -> option nat.
Variable grammar_category : Source -> string -> option nat.
Variable production_lookup : Source -> string -> string -> option (nat * nat).
Variable generated_constructor : Source -> Category -> Entry -> option nat.
Variable qualified_label : Source -> Category -> Variant -> RS.Bytes.Bytes.
Variable artifact_fields : Source -> Category -> Entry -> option (list RS.Q.SchemaView).
Variable artifact_payload : Source -> Category -> Entry -> option (option nat).
Variable signature : Source -> list RS.Q.SignatureRow.
Variable source_context : Source -> RS.Q.ProjectionContext Grammar Bindings.
Variable source_nodes : Source -> list RS.Q.SourceNode.
Variable source_codecs : Source -> RS.G.CodecEnvironment.
Variable category_sort : Source -> RS.O.CategorySorts.
Variable reconstruction_plan : Source -> Category -> Entry -> option RS.R.ConstructorPlan.
Variable descriptors : Source -> list RS.R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option RS.R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option RS.Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.
Variable installed_bindings : Source -> list RS.H.ConstructorBinding.
Variable installed_signature : Source -> nat -> option RS.E.AdmittedSignature.
Variable installed_sort : Source -> nat -> option (string * RS.E.AdmittedSortShape).
Variable recorded_grammar_label : Source -> nat -> option string.
Variable parameter_store : Source -> RS.Params.SourceStore.
Variable parameter_context : Source -> Category -> Entry -> nat.
Variable source_slots : Source -> Category -> Entry -> list RS.Args.Slot.
Variable source_slot_schema : Source -> Category -> Entry -> RS.Args.Slot -> RS.Q.SchemaView.
Variable source_type : Source -> nat -> RS.Types.SourceType.
Variable source_name : Source -> nat -> string.
Variable source_type_name : Source -> nat -> string.
Variable resolve_sort : Source -> string -> option nat.
Variable theory_binders : Source -> list RS.Args.TheoryBinderObservation.
Variable native_type : Source -> Category -> option string.
Variable boolean_atom_schema : Source -> nat -> bool.
Variable source_boolean : Source -> nat -> option bool.
Variable reflected_boolean_text : Source -> nat -> option string.
Variable reflected_children : Source -> nat -> list nat.
Variable reflected_owner : Source -> nat -> option S.SourceOwner.
Variable reflected_category : Source -> nat -> option nat.
Variable reflected_constructor : Source -> nat -> string -> option nat.
Variable installed_fingerprint : Source -> string.
Variable reflected_fingerprint : Source -> nat -> option string.
Variable value_context : Source -> RS.View.SourceContext.
Variable carrier_view : Source -> nat -> option RS.Native.LiteralCarrier.
Context {State : Type}.
Variable authored : Source -> Category -> list Variant.
Variable initial : Source -> Category -> State.
Variable implicit_callback : Source -> Category -> State -> bool * State.
Variable variable_callback : Source -> Category -> State -> Variant * State.
Variable native_callback : Source -> Category -> list Variant -> State -> option Variant * State.
Variable hol_callback : Source -> Category -> State -> list Variant * State.
Variable raw_pair : Variant -> option (nat * nat).
Variable plain_field sequence_field : nat -> Field.
Variable raw_result : Source -> Category -> nat.
Variable declared_domains : Source -> list nat.
Variable admitted_domain : Source -> Category -> nat -> bool.
Variable limits : RS.O.ScopeLimits.
Variable maximum_depth : nat.
Variable ambient : list RS.F.Binding.
Variable ambient_lookup : RS.O.AmbientLookup.
Variable ambient_carriers : Source -> RS.Scope.AmbientCarriers.

Variable source : Source.
Context {Key : Type}.
Variable compare_key : Key -> Key -> comparison.
Variable canonical_class_key : RS.EG.EGraph -> RS.EG.ClassId -> Key.
Variable graph_head : RS.EG.Symbol -> option RewriteInstalledValueAdoption.B.OperatorObservation.

Definition ObservedSourceValueAt := @Recursive.SourceValueAt
  Source Category Variant Entry Grammar Bindings Field categories category_name category_tag roster layout
  source_kind variant_label entry_variant constructor_tag accepted_discriminant grammar_category
  production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature
  source_context source_nodes source_codecs category_sort reconstruction_plan descriptors raw_scope_names
  raw_prefix_fields entry_prefix_fields source_field_action source_field_schema all_fields_invertible
  installed_bindings installed_signature installed_sort recorded_grammar_label parameter_store parameter_context
  source_slots source_slot_schema source_type source_name source_type_name resolve_sort theory_binders
  native_type boolean_atom_schema source_boolean reflected_boolean_text reflected_children reflected_owner
  reflected_category reflected_constructor installed_fingerprint reflected_fingerprint value_context
  carrier_view State authored initial implicit_callback variable_callback native_callback hol_callback raw_pair
  plain_field sequence_field raw_result declared_domains admitted_domain limits maximum_depth ambient
  ambient_lookup ambient_carriers.
Section SupportBoundary.
Variable meaning : S.PrimitiveMeaning.
Variable observations : S.PrimitiveObservations.
Variable theory : S.SourceTheory.
Variable codecs : A.CodecEnvironment.
Variable layouts : R.LayoutAssignment.
Variable ordinary_discriminants : list nat.
Variable arena : C.CoreArena.
Variable root : nat.
Variable value_call : Source -> E.RuleWitness -> nat -> option (@ValueReadback Retained).
Variable retained_symbolic : Source -> Retained -> option S.Value.
Variable retained_object : Source -> Retained ->
  option (S.SourceOwner * nat * list RS.O.Frame * nat * RS.EG.EGraph * RS.EG.ClassId *
    list nat * list RewriteInstalledValueAdoption.Arena.SourceChunk *
    list RewriteInstalledValueAdoption.P.MachineNode * list nat *
    list RewriteInstalledValueAdoption.E.NodeObservation * (nat -> list F.Binding)).
Variable guard_call : E.RuleWitness -> list nat -> option GuardReadback.

Definition SupportRoot witness :=
  ValidLocated meaning theory (rule_context witness) (E.RuleView witness) /\
  R.RuleAt codecs layouts arena root witness /\
  R.CheckedLayouts ordinary_discriminants layouts /\ C.well_formed_arena arena.

Definition atom_dependencies := RS.Native.native_literal_support
  (RS.Native.projected_native_carrier (installed_sort source) (carrier_view source))
  (RS.View.context_operators (value_context source)).

Definition value_support (row : @ValueReadback Retained) := T.dependencies atom_dependencies (value_observed row).

Definition JointReadbackAt (row : @ValueReadback Retained) :=
  retained_symbolic source (value_retained row) = Some (value_source row) /\
  retained_object source (value_retained row) =
    Some (value_owner row, value_object_root row, value_object_frames row, value_expected_sort row,
      value_object_graph row, value_object_class row, value_source_roots row, value_source_chunks row,
      value_emitted row, value_classes row, value_concrete row, value_binder_roster row) /\
  match value_term row with
  | Some root => exists node, nth_error (S.terms (value_arena row)) root = Some node /\
      S.node_sort node = value_expected_sort row
  | None => True
  end.

Definition SourceReadbackAt (row : @ValueReadback Retained) :=
  value_owner row = S.source_owner theory /\
  S.source_owner theory = RS.View.context_owner (value_context source) /\
  ObservedSourceValueAt source (value_object_frames row) (value_object_root row)
    (value_observed row) (value_expected_sort row) /\
  exists canonical_source signature_row projection typed,
    @RS.Adoption.StructuralAdoptionAt S.SourceOwner Grammar Bindings Key
      compare_key canonical_class_key graph_head (value_concrete row)
      (value_owner row) (RS.View.context_owner (value_context source))
      (source_context source) (source_context source) (source_nodes source) (source_codecs source)
      (category_sort source) (RS.View.context_sorts (value_context source))
      limits (value_object_frames row) ambient (value_binder_roster row)
      (value_source_roots row) (value_source_chunks row) (value_emitted row)
      (value_object_graph row) (value_classes row) (value_object_root row)
      canonical_source signature_row projection typed (value_object_class row).

Theorem source_readback_uses_existing_registered_typing :
  forall row, SourceReadbackAt row ->
  T.RegisteredTyped (RS.View.context_sorts (value_context source))
    (RS.Typing.OperatorNodeContract (value_context source))
    (RS.View.literal_sorts (value_context source))
    (RS.O.lexical_scope (value_object_frames row) ambient)
    (value_observed row) (value_expected_sort row).
Proof.
  intros row [_ [_ [Hsource _]]].
  apply Recursive.recursive_source_observations_derive_registered_typing in Hsource. exact Hsource.
Qed.

Theorem source_readback_preserves_the_actual_source_and_class_coordinates :
  forall row, SourceReadbackAt row ->
  exists machine, nth_error (value_source_roots row) (value_object_root row) = Some machine /\
    nth_error (value_classes row) machine = Some (value_object_class row).
Proof.
  intros row [_ [_ [_ [canonical_source [signature_row [projection [typed Hadoption]]]]]]].
  eapply RS.Adoption.adoption_composes_source_machine_and_class_coordinates; exact Hadoption.
Qed.

Definition ValueReadbackAt witness position row :=
  value_call source witness position = Some row /\
  ValueCoordinateAt (E.RuleView witness) position (value_path row) (value_field row)
    (value_entry row) (value_source row) /\
  LocatedPath theory (rule_context witness) (E.RuleView witness) (value_path row)
    (value_location row) (value_view row) /\
  ReadbackPath codecs layouts arena root (E.RuleView witness) (value_path row)
    (value_root row) (value_view row) /\
  FieldValueAt codecs layouts arena (value_root row) (value_field row) (value_entry row)
    (value_quote_root row) (value_source row) /\
  (exists offset values, local_value_slice (value_view row) (value_field row) = Some (offset, values) /\
    nth_error values (value_entry row) = Some (value_source row)) /\
  LocalCallAt observations theory row /\ JointReadbackAt row /\ SourceReadbackAt row.

Theorem a_joint_readback_cannot_replace_the_selected_object_or_symbolic_value :
  forall left right, JointReadbackAt left -> JointReadbackAt right ->
  value_retained left = value_retained right ->
  value_source left = value_source right /\
  value_object_root left = value_object_root right /\
  value_object_frames left = value_object_frames right /\
  value_expected_sort left = value_expected_sort right /\
  value_object_graph left = value_object_graph right /\
  value_object_class left = value_object_class right.
Proof.
  intros left right [Hleft_symbolic [Hleft_object _]] [Hright_symbolic [Hright_object _]] Hsame.
  rewrite Hsame in Hleft_symbolic, Hleft_object.
  rewrite Hleft_symbolic in Hright_symbolic. inversion Hright_symbolic.
  rewrite Hleft_object in Hright_object. inversion Hright_object. repeat split; congruence.
Qed.

Definition ValueRosterAt witness values :=
  map value_source values = E.rule_values witness /\
  forall position row, nth_error values position = Some row -> ValueReadbackAt witness position row.

Theorem a_value_row_cannot_replace_another_occurrence_of_the_same_value :
  forall witness values left right row,
  ValueRosterAt witness values ->
  nth_error values left = Some row -> nth_error values right = Some row -> left = right.
Proof.
  intros witness values left right row [_ Hrows] Hleft Hright.
  destruct (Hrows left row Hleft) as [_ [Hleft_coordinate _]].
  destruct (Hrows right row Hright) as [_ [Hright_coordinate _]].
  exact (proj1 (one_value_coordinate_determines_its_index_and_source_value
    _ _ _ _ _ _ _ _ Hleft_coordinate Hright_coordinate)).
Qed.

Theorem each_value_row_retains_its_actual_physical_readback :
  forall witness position row,
  ValueReadbackAt witness position row ->
  ReadbackAt codecs layouts arena (value_root row) (value_view row) /\
  R.LogicAt codecs layouts arena (value_quote_root row) (value_source row).
Proof.
  intros witness position row [_ [_ [_ [Hpath [Hfield _]]]]]. split.
  - eapply a_witness_path_retains_the_exact_final_readback; exact Hpath.
  - eapply a_physical_field_retains_its_exact_logic_readback; exact Hfield.
Qed.

Definition GuardReadbackAt witness row :=
  GuardOccurrenceAt codecs layouts arena root witness (guard_path row) (guard_root row)
    (guard_payload row) (guard_commitment row) /\
  guard_call witness (guard_path row) = Some row /\
  LocatedPath theory (rule_context witness) (E.RuleView witness) (guard_path row)
    (PremiseContext (guard_reference row) (guard_rule row) (guard_activation row)
      (guard_premise row) (guard_environment row) (guard_environment row))
    (E.PremiseView (E.guard_witness (guard_payload row) (guard_commitment row))).

Definition GuardRosterAt witness guards :=
  Forall (GuardReadbackAt witness) guards /\
  forall path target payload commitment,
    GuardOccurrenceAt codecs layouts arena root witness path target payload commitment ->
    exists row, In row guards /\ guard_path row = path /\ guard_root row = target /\
      guard_payload row = payload /\ guard_commitment row = commitment.

Definition EvidenceSupportAt witness values guards names :=
  SupportRoot witness /\ ValueRosterAt witness values /\ GuardRosterAt witness guards /\
  T.collect_dependencies (map value_support values ++ map guard_support guards) = Some names.

Theorem an_unobserved_retained_value_prevents_complete_support :
  forall witness position value values guards names,
  nth_error (E.rule_values witness) position = Some value ->
  value_call source witness position = None -> ~ EvidenceSupportAt witness values guards names.
Proof.
  intros witness position value values guards names Hvalue Hmissing [_ [[Hmap Hrows] _]].
  rewrite <- Hmap, nth_error_map in Hvalue.
  destruct (nth_error values position) as [row|] eqn:Hrow; cbn in Hvalue; try discriminate.
  destruct (Hrows position row Hrow) as [Hcall _]. congruence.
Qed.

Theorem complete_support_covers_every_value_and_guard_observation :
  forall witness values guards names,
  EvidenceSupportAt witness values guards names ->
  Forall (fun row => exists dependencies, value_support row = Some dependencies) values /\
  Forall (fun row => exists dependencies, guard_support row = Some dependencies) guards /\
  forall name, In name names <->
    (exists row dependencies, In row values /\ value_support row = Some dependencies /\ In name dependencies) \/
    (exists row dependencies, In row guards /\ guard_support row = Some dependencies /\ In name dependencies).
Proof.
  intros witness values guards names [_ [_ [_ Hcollect]]].
  pose proof (proj1 (T.collection_observation_is_complete _) (ex_intro _ names Hcollect)) as Hknown.
  apply Forall_app in Hknown. destruct Hknown as [Hvalues Hguards].
  split; [rewrite Forall_forall in *; intros row Hin; apply Hvalues; now apply in_map|].
  split; [rewrite Forall_forall in *; intros row Hin; apply Hguards; now apply in_map|].
  intros name. rewrite (T.collected_dependencies_have_exact_membership _ _ Hcollect name).
    split.
    - intros [dependencies [Hin Hname]]. apply in_app_iff in Hin. destruct Hin as [Hin|Hin];
        apply in_map_iff in Hin; destruct Hin as [row [Hrow Hin]].
      + left. exists row, dependencies. auto.
      + right. exists row, dependencies. auto.
    - intros [[row [dependencies [Hin [Hrow Hname]]]]|[row [dependencies [Hin [Hrow Hname]]]]].
      + exists dependencies. split; [|exact Hname].
        apply in_or_app. left. rewrite <- Hrow. now apply in_map.
      + exists dependencies. split; [|exact Hname].
        apply in_or_app. right. rewrite <- Hrow. now apply in_map.
Qed.

Theorem complete_support_cannot_hide_an_unknown_guard :
  forall witness values guards names row,
  EvidenceSupportAt witness values guards names -> In row guards -> guard_support row <> None.
Proof.
  intros witness values guards names row Hsupport Hin Hunknown.
  destruct (complete_support_covers_every_value_and_guard_observation _ _ _ _ Hsupport)
    as [_ [Hguards _]].
  apply Forall_forall with (x := row) in Hguards; [|exact Hin].
  destruct Hguards as [dependencies Hknown]. congruence.
Qed.

Theorem a_reached_guard_cannot_be_omitted_from_complete_support :
  forall witness values guards names path target payload commitment,
  EvidenceSupportAt witness values guards names ->
  GuardOccurrenceAt codecs layouts arena root witness path target payload commitment ->
  exists row dependencies,
    In row guards /\ guard_path row = path /\ guard_root row = target /\
    guard_call witness path = Some row /\ guard_support row = Some dependencies.
Proof.
  intros witness values guards names path target payload commitment Hsupport Hoccurrence.
  destruct Hsupport as [Hsupportroot [Hvalues [[Hrows Hcoverage] Hcollect]]].
  destruct (Hcoverage _ _ _ _ Hoccurrence) as [row [Hin [Hpath [Hroot _]]]].
  pose proof (proj1 (Forall_forall _ _) Hrows row Hin) as [_ [Hcall _]].
  pose proof (proj1 (T.collection_observation_is_complete _) (ex_intro _ names Hcollect)) as Hknown.
  apply Forall_app in Hknown. destruct Hknown as [_ Hknown].
  apply Forall_forall with (x := guard_support row) in Hknown; [|now apply in_map].
  destruct Hknown as [dependencies Hdependencies]. exists row, dependencies.
  rewrite Hpath in Hcall. auto.
Qed.

Theorem a_guard_row_retains_its_actual_local_request_and_source_premise :
  forall witness row,
  SupportRoot witness ->
  GuardReadbackAt witness row ->
  guard_call witness (guard_path row) = Some row /\
  nth_error (S.premises (S.rule_arena (guard_rule row))) (guard_premise row) =
    Some (S.Guard (guard_payload row) (guard_commitment row)) /\
  S.guard_true meaning theory (S.rule_arena (guard_rule row)) (guard_activation row)
    (guard_payload row) (guard_commitment row) (guard_environment row).
Proof.
  intros witness row [Hroot _] [_ [Hcall Hpath]]. split; [exact Hcall|].
  pose proof (a_located_path_derives_validity_from_the_same_root
    _ _ _ _ _ _ _ Hpath Hroot) as Hvalid.
  pose proof (E.a_guard_receipt_requires_truth_in_its_exact_environment _ _ _ _ _ _ _ _ _ _ Hvalid)
    as [_ [Hpremise Htruth]]. auto.
Qed.

Theorem equal_guard_bytes_cannot_replace_the_reached_context :
  forall witness left right,
  GuardReadbackAt witness left -> GuardReadbackAt witness right ->
  guard_path left = guard_path right ->
  guard_reference left = guard_reference right /\
  guard_rule left = guard_rule right /\
  guard_activation left = guard_activation right /\
  guard_premise left = guard_premise right /\
  guard_environment left = guard_environment right.
Proof.
  intros witness left right [_ [_ Hleft]] [_ [_ Hright]] Hpath.
  rewrite Hpath in Hleft.
  destruct (one_witness_path_determines_one_context_and_view _ _ _ _ _ _ _ _ Hleft Hright)
    as [Hcontext _]. inversion Hcontext. auto.
Qed.
End SupportBoundary.
Section CompositionControls.
Variable symbolic : Source -> Retained -> option S.Value.
Variable object : Source -> Retained ->
  option (S.SourceOwner * nat * list RS.O.Frame * nat * RS.EG.EGraph * RS.EG.ClassId *
    list nat * list RewriteInstalledValueAdoption.Arena.SourceChunk *
    list RewriteInstalledValueAdoption.P.MachineNode * list nat *
    list RewriteInstalledValueAdoption.E.NodeObservation * (nat -> list F.Binding)).
Variable seed : @ValueReadback Retained.
Hypothesis seed_source : SourceReadbackAt (composition_theory false) seed.
Hypothesis seed_joint : JointReadbackAt symbolic object seed.
Hypothesis seed_value : value_source seed = ET.control_value.
Hypothesis seed_sort : value_expected_sort seed = 10.
Variable dependencies : list nat.
Hypothesis seed_dependencies : value_support seed = Some dependencies.

Definition endpoint_row guarded root (output : bool) quote := {|
  value_retained := value_retained seed; value_path := []; value_root := root;
  value_field := if output then 6 else 3; value_entry := 0;
  value_location := rule_context (composition_witness guarded);
  value_view := E.RuleView (composition_witness guarded); value_quote_root := quote;
  value_arena := composition_arena guarded; value_activation := 0; value_environment := [];
  value_term := Some 0; value_slot := None; value_binding_position := None;
  value_source := value_source seed; value_observed := value_observed seed;
  value_owner := value_owner seed; value_object_root := value_object_root seed;
  value_object_frames := value_object_frames seed; value_expected_sort := value_expected_sort seed;
  value_object_graph := value_object_graph seed; value_object_class := value_object_class seed;
  value_source_roots := value_source_roots seed; value_source_chunks := value_source_chunks seed;
  value_emitted := value_emitted seed; value_classes := value_classes seed;
  value_concrete := value_concrete seed; value_binder_roster := value_binder_roster seed |}.

Definition endpoint_calls guarded root input_quote output_quote (_ : Source) (_ : E.RuleWitness) position :=
  match position with
  | 0 => Some (endpoint_row guarded root false input_quote)
  | 1 => Some (endpoint_row guarded root true output_quote)
  | _ => None end.

Lemma the_control_endpoint_uses_the_same_joint_observation : forall guarded root output quote,
  JointReadbackAt symbolic object (endpoint_row guarded root output quote) /\
  SourceReadbackAt (composition_theory guarded) (endpoint_row guarded root output quote).
Proof.
  intros guarded root output quote. split.
  - destruct seed_joint as [Hsymbolic [Hobject _]].
    split; [exact Hsymbolic|]. split; [exact Hobject|].
    exists ET.control_node. split; [reflexivity|]. cbn. symmetry. exact seed_sort.
  - exact seed_source.
Qed.

Lemma the_control_endpoint_retains_its_actual_local_operation : forall guarded root output quote,
  LocalCallAt composition_observations (composition_theory guarded)
    (endpoint_row guarded root output quote).
Proof.
  intros guarded root output quote. destruct output;
    cbn [LocalCallAt endpoint_row value_location value_view value_field value_entry value_source
      rule_context composition_witness].
  all: split; [reflexivity|].
  all: split; [exact seed_value|].
  all: exists (composition_rule guarded); split; [reflexivity|].
  all: split; repeat split.
Qed.

Lemma both_control_endpoints_have_complete_readbacks : forall guarded arena root input_quote output_quote,
  R.RuleAt ET.control_codecs ET.control_layouts arena root (composition_witness guarded) ->
  FieldValueAt ET.control_codecs ET.control_layouts arena root 3 0 input_quote ET.control_value ->
  FieldValueAt ET.control_codecs ET.control_layouts arena root 6 0 output_quote ET.control_value ->
  ValueRosterAt composition_observations (composition_theory guarded)
    ET.control_codecs ET.control_layouts arena root (endpoint_calls guarded root input_quote output_quote)
    symbolic object (composition_witness guarded)
    [endpoint_row guarded root false input_quote; endpoint_row guarded root true output_quote].
Proof.
  intros guarded arena root input_quote output_quote Hread Hinput Houtput. split.
  - destruct guarded; cbn [map endpoint_row value_source composition_witness composition_children
      E.rule_values E.ordered_values E.premise_values E.environment_values E.grade_values].
    + now rewrite seed_value.
    + now rewrite seed_value.
  - intros position row Hrow.
    destruct position as [|[|position]]; cbn in Hrow; try solve [destruct position; discriminate];
      inversion Hrow; subst row;
      unfold ValueReadbackAt.
    + split; [reflexivity|]. split.
      * change (ValueCoordinateAt (E.RuleView (composition_witness guarded)) (0 + 0) [] 3 0 (value_source seed)).
        eapply coordinate_local with (values := [ET.control_value]); [reflexivity|now rewrite seed_value].
      * split; [constructor|]. split; [constructor; exact Hread|].
        split; [change (FieldValueAt ET.control_codecs ET.control_layouts arena root 3 0 input_quote
          (value_source seed)); now rewrite seed_value|].
        split; [exists 0, [ET.control_value]; split; [reflexivity|cbn [endpoint_row value_source]; now rewrite seed_value]|].
        split; [apply the_control_endpoint_retains_its_actual_local_operation|].
        apply the_control_endpoint_uses_the_same_joint_observation.
    + split; [reflexivity|]. split.
      * change (ValueCoordinateAt (E.RuleView (composition_witness guarded)) (1 + 0) [] 6 0 (value_source seed)).
        eapply coordinate_local with (values := [ET.control_value]); [reflexivity|now rewrite seed_value].
      * split; [constructor|]. split; [constructor; exact Hread|].
        split; [change (FieldValueAt ET.control_codecs ET.control_layouts arena root 6 0 output_quote
          (value_source seed)); now rewrite seed_value|].
        split; [exists 1, [ET.control_value]; split; [reflexivity|cbn [endpoint_row value_source]; now rewrite seed_value]|].
        split; [apply the_control_endpoint_retains_its_actual_local_operation|].
        apply the_control_endpoint_uses_the_same_joint_observation.
Qed.

Example the_no_guard_control_composes_complete_support :
  exists items arena root input_quote output_quote,
    A.materialize_adapter_items ET.control_codecs items = Some arena /\
    A.adapter_run (length items) ET.control_codecs items [] = A.AdapterDone arena /\
    EvidenceSupportAt ET.control_meaning composition_observations (composition_theory false)
      ET.control_codecs ET.control_layouts [50] arena root (endpoint_calls false root input_quote output_quote)
      symbolic object (fun _ _ => None) (composition_witness false)
      [endpoint_row false root false input_quote; endpoint_row false root true output_quote]
      [] (dependencies ++ dependencies).
Proof.
  destruct (composition_witnesses_use_the_existing_codec false)
    as [items [arena [root [Hmaterialize [Hrun [Hshape Hread]]]]]].
  destruct (every_local_coordinate_has_its_exact_physical_field ET.control_codecs ET.control_layouts
    arena root (E.RuleView (composition_witness false)) 3 0 [ET.control_value] 0 ET.control_value
    Hread eq_refl eq_refl) as [input_quote Hinput].
  destruct (every_local_coordinate_has_its_exact_physical_field ET.control_codecs ET.control_layouts
    arena root (E.RuleView (composition_witness false)) 6 1 [ET.control_value] 0 ET.control_value
    Hread eq_refl eq_refl) as [output_quote Houtput].
  exists items, arena, root, input_quote, output_quote. split; [exact Hmaterialize|].
  split; [exact Hrun|]. split.
  - split; [apply composition_witnesses_use_existing_validity|].
    split; [exact Hread|]. split; [apply ET.control_layouts_are_checked|exact Hshape].
  - split; [now apply both_control_endpoints_have_complete_readbacks|]. split.
    + split; [constructor|]. intros path target payload commitment Hguard.
      exfalso. exact (the_no_guard_control_has_no_guard_occurrence _ _ _ _ _ _ Hguard).
    + change (T.collect_dependencies [value_support seed; value_support seed] = Some (dependencies ++ dependencies)).
      rewrite seed_dependencies. cbn [T.collect_dependencies option_map]. now rewrite app_nil_r.
Qed.
Definition one_guard_row target support := {|
  guard_path := [8; 3]; guard_root := target; guard_reference := S.RewriteRef 0;
  guard_rule := composition_rule true; guard_activation := 0; guard_premise := 0;
  guard_environment := []; guard_payload := [7]; guard_commitment := [8]; guard_support := support |}.

Definition one_guard_call target support (_ : E.RuleWitness) path :=
  if list_eq_dec Nat.eq_dec path [8; 3] then Some (one_guard_row target support) else None.

Example the_one_guard_control_composes_complete_support : forall guard_dependencies,
  exists items arena root input_quote output_quote target,
    A.materialize_adapter_items ET.control_codecs items = Some arena /\
    A.adapter_run (length items) ET.control_codecs items [] = A.AdapterDone arena /\
    EvidenceSupportAt ET.control_meaning composition_observations (composition_theory true)
      ET.control_codecs ET.control_layouts [50] arena root (endpoint_calls true root input_quote output_quote)
      symbolic object (one_guard_call target (Some guard_dependencies)) (composition_witness true)
      [endpoint_row true root false input_quote; endpoint_row true root true output_quote]
      [one_guard_row target (Some guard_dependencies)] (dependencies ++ dependencies ++ guard_dependencies).
Proof.
  intros guard_dependencies.
  destruct (composition_witnesses_use_the_existing_codec true)
    as [items [arena [root [Hmaterialize [Hrun [Hshape Hread]]]]]].
  destruct (every_local_coordinate_has_its_exact_physical_field ET.control_codecs ET.control_layouts
    arena root (E.RuleView (composition_witness true)) 3 0 [ET.control_value] 0 ET.control_value
    Hread eq_refl eq_refl) as [input_quote Hinput].
  destruct (every_local_coordinate_has_its_exact_physical_field ET.control_codecs ET.control_layouts
    arena root (E.RuleView (composition_witness true)) 6 1 [ET.control_value] 0 ET.control_value
    Hread eq_refl eq_refl) as [output_quote Houtput].
  destruct (the_one_guard_control_has_one_exact_occurrence arena root Hread)
    as [target [Hguard Hunique]].
  exists items, arena, root, input_quote, output_quote, target. split; [exact Hmaterialize|].
  split; [exact Hrun|]. split.
  - split; [apply composition_witnesses_use_existing_validity|].
    split; [exact Hread|]. split; [apply ET.control_layouts_are_checked|exact Hshape].
  - split; [now apply both_control_endpoints_have_complete_readbacks|]. split.
    + split.
      * constructor; [|constructor]. split; [exact Hguard|]. split; [reflexivity|].
        repeat (eapply located_child; [reflexivity|]). constructor.
      * intros path found payload commitment Hoccurrence.
        destruct (Hunique _ _ _ _ Hoccurrence) as [Hpath [Htarget [Hpayload Hcommitment]]].
        subst. exists (one_guard_row target (Some guard_dependencies)). repeat split; now left.
    + change (T.collect_dependencies [value_support seed; value_support seed; Some guard_dependencies] =
        Some (dependencies ++ dependencies ++ guard_dependencies)).
      rewrite seed_dependencies. cbn [T.collect_dependencies option_map]. now rewrite app_nil_r.
Qed.

Example the_one_guard_control_retains_a_nonempty_guard_contribution :
  exists items arena root input_quote output_quote target,
    A.materialize_adapter_items ET.control_codecs items = Some arena /\
    A.adapter_run (length items) ET.control_codecs items [] = A.AdapterDone arena /\
    EvidenceSupportAt ET.control_meaning composition_observations (composition_theory true)
      ET.control_codecs ET.control_layouts [50] arena root (endpoint_calls true root input_quote output_quote)
      symbolic object (one_guard_call target (Some [99])) (composition_witness true)
      [endpoint_row true root false input_quote; endpoint_row true root true output_quote]
      [one_guard_row target (Some [99])] (dependencies ++ dependencies ++ [99]).
Proof. apply the_one_guard_control_composes_complete_support. Qed.

Example the_one_guard_control_rejects_unknown_support : forall arena root input_quote output_quote target names,
  ~ EvidenceSupportAt ET.control_meaning composition_observations (composition_theory true)
      ET.control_codecs ET.control_layouts [50] arena root (endpoint_calls true root input_quote output_quote)
      symbolic object (one_guard_call target None) (composition_witness true)
      [endpoint_row true root false input_quote; endpoint_row true root true output_quote]
      [one_guard_row target None] names.
Proof.
  intros arena root input_quote output_quote target names Hsupport.
  assert (Hknown : guard_support (one_guard_row target None) <> None).
  { eapply complete_support_cannot_hide_an_unknown_guard; [exact Hsupport|now left]. }
  exact (Hknown eq_refl).
Qed.
End CompositionControls.
End SourceBoundary.

Definition scope_owner : S.SourceOwner := {|
  S.owner_language := [1]; S.owner_theory := [2];
  S.owner_semantic_image := [3]; S.owner_cost_image := None |}.
Definition scope_collection : S.Value := S.K.LogicApplication 40 [].
Definition scope_element (index : nat) : S.Value := S.K.LogicApplication index [].
Definition scope_outer : S.Environment := [(S.slot 4 0, scope_collection)].
Definition scope_private index :=
  S.K.enter_forall_scope (S.element_scope 4 1 (scope_element index) scope_outer).
Definition scope_rule : S.SourceRule := {|
  S.rule_arena := {|
    S.variables := []; S.terms := [{| S.node_sort := 10; S.node_form := S.SourceConstructor 40 [] |}];
    S.premises := [S.ForAll 0 1 1; S.Guard [7] [8]]; S.premise_roots := [0] |};
  S.rule_left := 0; S.rule_right := 0; S.rule_grade := None |}.
Definition scope_theory : S.SourceTheory := {|
  S.source_owner := scope_owner; S.source_rewrites := [scope_rule];
  S.source_equations := []; S.source_judgment_clauses := [] |}.
Definition scope_meaning : S.PrimitiveMeaning := {|
  S.term_matches := fun _ _ _ _ value environment => value = scope_collection /\ environment = scope_outer;
  S.term_instantiates := fun _ _ _ _ environment value => value = scope_collection /\ environment = scope_outer;
  S.freshness_true := fun _ _ _ => False;
  S.collection_has_elements := fun collection elements =>
    collection = scope_collection /\ elements = [scope_element 61; scope_element 62];
  S.intrinsic_computes := fun _ _ _ => False;
  S.guard_true := fun _ _ _ payload commitment _ => payload = [7] /\ commitment = [8] |}.
Definition scope_guard := E.guard_witness [7] [8].
Definition scope_children := E.elements_cons (scope_element 61) (scope_private 61) scope_guard
  (E.elements_cons (scope_element 62) (scope_private 62) scope_guard E.elements_nil).
Definition scope_witness := E.rule_witness scope_owner (S.RewriteRef 0) 4 scope_collection
  scope_outer scope_outer scope_collection None
  (E.ordered_cons 0 scope_outer scope_outer (E.forall_witness scope_collection scope_children)
    (E.ordered_nil scope_outer)).
Definition scope_guard_context index := PremiseContext (S.RewriteRef 0) scope_rule 4 1
  (scope_private index) (scope_private index).

Example both_private_guards_belong_to_one_valid_root :
  ValidLocated scope_meaning scope_theory (rule_context scope_witness) (E.RuleView scope_witness).
Proof.
  cbn [ValidLocated rule_context scope_witness]. eapply E.valid_rule with (rule := scope_rule).
  - reflexivity.
  - repeat split.
  - econstructor.
    + eapply E.valid_forall with (elements := [scope_element 61; scope_element 62]).
      * reflexivity.
      * reflexivity.
      * repeat split.
      * econstructor; [eapply E.valid_guard; [reflexivity|repeat split]|].
        econstructor; [eapply E.valid_guard; [reflexivity|repeat split]|constructor].
    + constructor.
  - repeat split.
  - constructor.
Qed.

Example the_first_guard_path_keeps_its_private_environment :
  LocatedPath scope_theory (rule_context scope_witness) (E.RuleView scope_witness)
    [8; 3; 1; 2] (scope_guard_context 61) (E.PremiseView scope_guard).
Proof. repeat (eapply located_child; [reflexivity|]). constructor. Qed.

Example the_second_guard_path_restores_the_saved_outer_environment :
  LocatedPath scope_theory (rule_context scope_witness) (E.RuleView scope_witness)
    [8; 3; 1; 3; 2] (scope_guard_context 62) (E.PremiseView scope_guard).
Proof. repeat (eapply located_child; [reflexivity|]). constructor. Qed.

Example equal_guard_bytes_do_not_allow_the_first_private_context_at_the_second_path :
  ~ LocatedPath scope_theory (rule_context scope_witness) (E.RuleView scope_witness)
    [8; 3; 1; 3; 2] (scope_guard_context 61) (E.PremiseView scope_guard).
Proof.
  intros Hwrong.
  destruct (one_witness_path_determines_one_context_and_view _ _ _ _ _ _ _ _
    Hwrong the_second_guard_path_restores_the_saved_outer_environment) as [Hcontext _].
  discriminate Hcontext.
Qed.

Definition repeated_entry_view := E.OrderedView (E.ordered_nil
  [(S.slot 4 0, scope_collection); (S.slot 4 0, scope_collection)]).

Example equal_environment_entries_keep_both_coordinates :
  ValueCoordinateAt repeated_entry_view 0 [] 0 0 scope_collection /\
  ValueCoordinateAt repeated_entry_view 1 [] 0 1 scope_collection.
Proof.
  split.
  - change (ValueCoordinateAt repeated_entry_view (0 + 0) [] 0 0 scope_collection).
    eapply coordinate_local; reflexivity.
  - change (ValueCoordinateAt repeated_entry_view (0 + 1) [] 0 1 scope_collection).
    eapply coordinate_local; reflexivity.
Qed.

Example a_repeated_value_cannot_reuse_the_first_environment_entry :
  ~ ValueCoordinateAt repeated_entry_view 1 [] 0 0 scope_collection.
Proof.
  intros Hwrong.
  destruct (one_value_coordinate_determines_its_index_and_source_value _ _ _ _ _ _ _ _
    (proj1 equal_environment_entries_keep_both_coordinates) Hwrong) as [Hindex _]. discriminate.
Qed.

Definition argument_atom : S.JudgmentAtom := {| S.judgment_id := 0; S.judgment_terms := [0] |}.
Definition argument_horn := E.horn_witness scope_owner 0 9 [(S.slot 9 0, scope_collection)]
  [scope_collection; scope_collection]
  (E.goals_cons argument_atom [scope_collection]
    (E.horn_witness scope_owner 0 10 [] [scope_collection] E.goals_nil) E.goals_nil).

Example horn_and_goal_values_keep_their_nested_coordinates :
  ValueCoordinateAt (E.HornView argument_horn) 2 [] 3 0 scope_collection /\
  ValueCoordinateAt (E.HornView argument_horn) 3 [5] 1 0 scope_collection /\
  ValueCoordinateAt (E.HornView argument_horn) 4 [5; 2] 4 0 scope_collection.
Proof.
  split.
  - change (ValueCoordinateAt (E.HornView argument_horn) (2 + 0) [] 3 0 scope_collection).
    eapply coordinate_local; reflexivity.
  - split.
    + change (ValueCoordinateAt (E.HornView argument_horn) (3 + 0) [5] 1 0 scope_collection).
      eapply coordinate_child; [reflexivity|].
      eapply coordinate_local with (offset := 0); reflexivity.
    + change (ValueCoordinateAt (E.HornView argument_horn) (3 + 1) [5; 2] 4 0 scope_collection).
      eapply coordinate_child; [reflexivity|].
      eapply coordinate_child with (offset := 1) (index := 0); [reflexivity|].
      eapply coordinate_local with (offset := 0); reflexivity.
Qed.

End RewriteEvidenceSupport.
