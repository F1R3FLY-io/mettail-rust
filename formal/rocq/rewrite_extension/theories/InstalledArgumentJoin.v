From Stdlib Require Import List Bool Arith Strings.String.
From PrattailWpdaRuntime Require Import AuthoredActionOccurrenceRetention.
From IntegratedRewrite Require Import RewriteFieldProvenance.
Import ListNotations.
Module O := AuthoredActionOccurrenceRetention.AuthoredActionOccurrenceRetention.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module P := RewriteConstructorArguments.Params.
Module F := RewriteFieldProvenance.RewriteFieldProvenance.

Module InstalledArgumentJoin.

Definition optional_nat_dec (x y : option nat) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.
Definition production_dec (x y : option (option nat)) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.
Definition origin_dec (x y : option (nat * option nat)) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Inductive SourceMode := TypedSource (context : nat) | LegacySource (original : option nat).

Section SourceAuthority.
Context {Rule : Type} (rule_dec : forall x y : Rule, {x = y} + {x <> y}).
Variable context_of : Rule -> option nat.
Record SourceContext := source_context {
  original_store : list Rule;
  observed_store : list Rule;
  production_rules : list (option nat);
  origin_roster : list (nat * option nat);
  admitted_owner : nat -> bool
}.

Definition check_source source owner roster original selected :=
  if admitted_owner source owner then
    if list_eq_dec rule_dec
      (firstn (List.length (original_store source)) (observed_store source))
      (original_store source) then
      if production_dec (nth_error (production_rules source) owner) (Some original) then
        if origin_dec (nth_error (origin_roster source) roster) (Some (owner, original)) then
          match original with
          | None => Some (LegacySource None)
          | Some id => match nth_error (original_store source) id with
            | None => None
            | Some rule => match context_of rule with
              | None => Some (LegacySource (Some id))
              | Some context => if Nat.eq_dec selected id then Some (TypedSource context) else None
              end
            end
          end
        else None
      else None
    else None
  else None.

Theorem typed_source_retains_checked_original_authority : forall source owner roster original selected context,
  check_source source owner roster original selected = Some (TypedSource context) ->
  admitted_owner source owner = true /\
  firstn (List.length (original_store source)) (observed_store source) = original_store source /\
  nth_error (production_rules source) owner = Some original /\
  nth_error (origin_roster source) roster = Some (owner, original) /\
  exists id rule, original = Some id /\ selected = id /\
    nth_error (original_store source) id = Some rule /\ context_of rule = Some context.
Proof.
  intros source owner roster original selected context H. unfold check_source in H.
  destruct (admitted_owner source owner) eqn:Howner; try discriminate.
  destruct (list_eq_dec rule_dec _ _) as [Hprefix|]; try discriminate.
  destruct (production_dec _ _) as [Hproduction|]; try discriminate.
  destruct (origin_dec _ _) as [Horigin|]; try discriminate.
  destruct original as [id|]; try discriminate.
  destruct (nth_error (original_store source) id) as [rule|] eqn:Hrule; try discriminate.
  destruct (context_of rule) as [root|] eqn:Hcontext; try discriminate.
  destruct (Nat.eq_dec selected id) as [Hselected|]; try discriminate.
  inversion H; subst root. repeat split; try assumption.
  exists id, rule. repeat split; assumption || reflexivity.
Qed.

Theorem matching_handles_cannot_replace_source_prefix : forall source owner roster original selected,
  firstn (List.length (original_store source)) (observed_store source) <> original_store source ->
  check_source source owner roster original selected = None.
Proof.
  intros source owner roster original selected H. unfold check_source.
  destruct (admitted_owner source owner); [|reflexivity].
  destruct (list_eq_dec rule_dec _ _); [contradiction|reflexivity].
Qed.

Theorem untyped_original_cannot_acquire_typed_authority : forall source owner roster id selected rule context,
  nth_error (original_store source) id = Some rule -> context_of rule = None ->
  check_source source owner roster (Some id) selected <> Some (TypedSource context).
Proof.
  intros source owner roster id selected rule context Hrule Hnone Htyped.
  apply typed_source_retains_checked_original_authority in Htyped.
  destruct Htyped as [_ [_ [_ [_ [other [payload [Hid [_ [Hpayload Hcontext]]]]]]]]].
  inversion Hid; subst other. rewrite Hrule in Hpayload. inversion Hpayload; subst payload. congruence.
Qed.
End SourceAuthority.

Inductive ActionWitness :=
| BinderParameter (path : list nat)
| BinderCapture (path : list nat)
| FlatOccurrence (occurrence : O.Occurrence).

Definition witness_path witness := match witness with
  | BinderParameter path | BinderCapture path => path
  | FlatOccurrence occurrence => [O.input_index occurrence]
  end.
Definition belongs_to input witness := match witness_path witness with
  | head :: _ => Nat.eqb head input
  | [] => false end.
Definition is_parameter witness := match witness with
  | BinderParameter _ => true
  | FlatOccurrence occurrence => match O.source occurrence with O.ParamSource _ _ => true | _ => false end
  | _ => false end.
Definition is_capture witness := match witness with
  | BinderCapture _ => true
  | FlatOccurrence occurrence => match O.source occurrence with O.CaptureSource _ => true | _ => false end
  | _ => false end.

Inductive ComponentRole := Whole | Nested | BinderPart | BodyPart.
Record Selection := selection { slot_index : nat; component_role : ComponentRole; carrier_role : nat }.
Definition slot_source_dec (x y : A.SlotSource) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.
Definition same_source (original selected : A.Slot) :=
  if slot_source_dec (A.slot_source original) (A.slot_source selected)
  then Bool.eqb (A.slot_optional original) (A.slot_optional selected) else false.

Inductive JoinedComponent :=
| ParameterComponent (witness : ActionWitness) (selected : Selection) (ordinal : nat) (leaf : P.Leaf) (expected : nat)
| AuxiliaryComponent (witness : ActionWitness) (selected : Selection) (kind : A.SlotSource) (optional : bool).

Definition join_component leaves slots (domain : list nat)
    (lookup : ActionWitness -> option A.Slot)
    (resolve : ActionWitness -> option Selection) input witness :=
  if belongs_to input witness then
    match resolve witness with
    | None => None
    | Some selected => match lookup witness, nth_error slots (slot_index selected) with
      | Some original, Some slot => if same_source original slot then match A.slot_source slot with
        | A.ParameterSlot _ => if is_parameter witness then
          match F.attach leaves slot with
          | None => None
          | Some (ordinal, leaf) => match nth_error domain ordinal with
            | None => None
            | Some expected => Some (ParameterComponent witness selected ordinal leaf expected)
            end
          end else None
        | A.TokenTextSlot _ | A.GuestBodySlot _ _ _ => if is_capture witness
          then Some (AuxiliaryComponent witness selected (A.slot_source slot) (A.slot_optional slot)) else None
        end else None
      | _, _ => None end
    end
  else None.

Theorem parameter_join_derives_exact_association_and_domain : forall leaves slots domain lookup resolve input witness selected ordinal leaf expected,
  join_component leaves slots domain lookup resolve input witness = Some (ParameterComponent witness selected ordinal leaf expected) ->
  belongs_to input witness = true /\ resolve witness = Some selected /\
  A.ArgumentAssociation leaves slots ordinal (slot_index selected) /\
  nth_error domain ordinal = Some expected /\ nth_error leaves ordinal = Some leaf /\
  exists original slot, lookup witness = Some original /\
    nth_error slots (slot_index selected) = Some slot /\
    A.slot_source original = A.slot_source slot /\
    A.slot_optional original = A.slot_optional slot.
Proof.
  intros leaves slots domain lookup resolve input witness selected ordinal leaf expected H.
  unfold join_component in H. destruct (belongs_to input witness) eqn:Hbelongs; try discriminate.
  destruct (resolve witness) as [found|] eqn:Hresolve; try discriminate.
  destruct (lookup witness) as [origin|] eqn:Hlookup; try discriminate.
  destruct (nth_error slots (slot_index found)) as [slot|] eqn:Hslot; try discriminate.
  destruct (same_source origin slot) eqn:Hsame; try discriminate.
  destruct (A.slot_source slot); try (destruct (is_capture witness); discriminate).
  destruct (is_parameter witness) eqn:Hparameter; try discriminate.
  destruct (F.attach leaves slot) as [[argument found_leaf]|] eqn:Hattach; try discriminate.
  destruct (nth_error domain argument) as [sort|] eqn:Hdomain; try discriminate.
  inversion H; subst found argument found_leaf sort. repeat split; try assumption.
  - eapply F.attached_field_uses_the_existing_argument_association; eauto.
  - exact (proj1 (F.attached_parameter_has_exact_identity_and_optionality _ _ _ _ Hattach)).
  - unfold same_source in Hsame.
    destruct (slot_source_dec _ _) as [Hsource|]; try discriminate.
    exists origin, slot. repeat split; try assumption.
    destruct (A.slot_optional origin), (A.slot_optional slot); simpl in Hsame; congruence.
Qed.

Theorem joined_parameter_retains_full_selected_path : forall leaves slots domain lookup resolve input witness selected ordinal leaf expected,
  join_component leaves slots domain lookup resolve input witness = Some (ParameterComponent witness selected ordinal leaf expected) ->
  exists tail, witness_path witness = input :: tail.
Proof.
  intros. apply parameter_join_derives_exact_association_and_domain in H.
  destruct H as [H _]. unfold belongs_to in H. destruct (witness_path witness) as [|head tail]; try discriminate.
  apply Nat.eqb_eq in H. subst head. exists tail. reflexivity.
Qed.

Theorem captures_never_acquire_semantic_ordinals : forall leaves slots domain lookup resolve input witness selected ordinal leaf expected,
  is_parameter witness = false ->
  join_component leaves slots domain lookup resolve input witness <> Some (ParameterComponent witness selected ordinal leaf expected).
Proof.
  intros leaves slots domain lookup resolve input witness selected ordinal leaf expected Hparameter H.
  unfold join_component in H. destruct (belongs_to input witness); try discriminate.
  destruct (resolve witness) as [found|]; try discriminate.
  destruct (lookup witness) as [origin|]; try discriminate.
  destruct (nth_error slots (slot_index found)) as [slot|]; try discriminate.
  destruct (same_source origin slot); try discriminate.
  destruct (A.slot_source slot); rewrite ?Hparameter in H;
    try (destruct (is_capture witness)); discriminate.
Qed.

Theorem legacy_occurrences_never_enter_typed_join : forall leaves slots domain lookup resolve input index item,
  join_component leaves slots domain lookup resolve input (FlatOccurrence (O.occurrence index (O.LegacySource item))) = None.
Proof.
  intros. unfold join_component. destruct (belongs_to input _); [|reflexivity].
  destruct (resolve _) as [selected|]; [|reflexivity].
  destruct (lookup _) as [origin|]; [|reflexivity].
  destruct (nth_error slots (slot_index selected)) as [slot|]; [|reflexivity].
  destruct (same_source origin slot); [|reflexivity].
  destruct (A.slot_source slot); reflexivity.
Qed.

Section OrderedTraversal.
Context {X Y : Type}.
Fixpoint traverse (step : X -> option Y) items := match items with
  | [] => Some []
  | item :: rest => match step item, traverse step rest with
    | Some output, Some outputs => Some (output :: outputs)
    | _, _ => None end end.
Theorem successful_traversal_keeps_every_row : forall step items outputs,
  traverse step items = Some outputs -> Forall2 (fun item output => step item = Some output) items outputs.
Proof.
  intros step items. induction items as [|item rest IH]; intros outputs H; simpl in H.
  - inversion H; constructor.
  - destruct (step item) as [output|] eqn:Hstep; try discriminate.
    destruct (traverse step rest) as [tail|] eqn:Htail; try discriminate.
    inversion H; subst outputs. constructor; auto.
Qed.
End OrderedTraversal.

Inductive ReductionField := Input (index : nat) | Text (index : nat) | EmptySequence | Unit.
Inductive JoinedField :=
| InputField (physical input : nat) (components : list JoinedComponent)
| TextField (physical index : nat)
| EmptyField (physical : nat)
| UnitField (physical : nat).

Definition join_field leaves slots domain lookup resolve (actions : list (list ActionWitness)) physical field :=
  match field with
  | Input input => match nth_error actions input with
    | Some (head :: tail) =>
      option_map (InputField physical input) (traverse (join_component leaves slots domain lookup resolve input) (head :: tail))
    | _ => None end
  | Text value => Some (TextField physical value)
  | EmptySequence => Some (EmptyField physical)
  | Unit => Some (UnitField physical)
  end.

Theorem input_join_retains_complete_top_level_group : forall leaves slots domain lookup resolve actions physical input components,
  join_field leaves slots domain lookup resolve actions physical (Input input) = Some (InputField physical input components) ->
  exists witnesses, nth_error actions input = Some witnesses /\ witnesses <> [] /\
    Forall2 (fun witness component => join_component leaves slots domain lookup resolve input witness = Some component) witnesses components.
Proof.
  intros leaves slots domain lookup resolve actions physical input components H. unfold join_field in H.
  destruct (nth_error actions input) as [[|head tail]|] eqn:Hactions; try discriminate.
  destruct (traverse (join_component leaves slots domain lookup resolve input) (head :: tail)) as [rows|] eqn:Hrows; try discriminate.
  inversion H; subst rows. exists (head :: tail). split; [reflexivity|]. split; [discriminate|].
  now apply successful_traversal_keeps_every_row.
Qed.

Theorem non_input_outputs_preserve_distinct_kinds : forall leaves slots domain lookup resolve actions physical value,
  join_field leaves slots domain lookup resolve actions physical (Text value) = Some (TextField physical value) /\
  join_field leaves slots domain lookup resolve actions physical EmptySequence = Some (EmptyField physical) /\
  join_field leaves slots domain lookup resolve actions physical Unit = Some (UnitField physical).
Proof. intros; repeat split; reflexivity. Qed.

Section InstalledSourceJoin.
Context {Rule Legacy : Type} (rule_dec : forall x y : Rule, {x = y} + {x <> y}).
Variable context_of : Rule -> option nat.
Variable leaves_of : nat -> list P.Leaf.
Variable slots_of : nat -> list A.Slot.
Variable lookup_of : nat -> ActionWitness -> option A.Slot.
Variable resolve_of : nat -> ActionWitness -> option Selection.
Variable legacy : option nat -> ReductionField -> option Legacy.
Inductive SourceResult := TypedResult (field : JoinedField) | LegacyResult (value : Legacy).
Definition installed_join source owner roster original selected domain actions physical field :=
  match check_source rule_dec context_of source owner roster original selected with
  | None => None
  | Some (TypedSource context) => option_map TypedResult
      (join_field (leaves_of context) (slots_of context) domain (lookup_of context) (resolve_of context) actions physical field)
  | Some (LegacySource rule) => option_map LegacyResult (legacy rule field)
  end.

Theorem typed_failure_never_retries_legacy : forall source owner roster original selected domain actions physical field context,
  check_source rule_dec context_of source owner roster original selected = Some (TypedSource context) ->
  join_field (leaves_of context) (slots_of context) domain (lookup_of context) (resolve_of context) actions physical field = None ->
  installed_join source owner roster original selected domain actions physical field = None.
Proof. intros. unfold installed_join. now rewrite H, H0. Qed.

Theorem installed_typed_rows_use_checked_original_context : forall source owner roster original selected domain actions physical field output,
  installed_join source owner roster original selected domain actions physical field = Some (TypedResult output) ->
  exists context,
    check_source rule_dec context_of source owner roster original selected = Some (TypedSource context) /\
    join_field (leaves_of context) (slots_of context) domain (lookup_of context) (resolve_of context) actions physical field = Some output.
Proof.
  intros source owner roster original selected domain actions physical field output H.
  unfold installed_join in H.
  destruct (check_source rule_dec context_of source owner roster original selected) as [[context|rule]|] eqn:Hsource; try discriminate.
  - destruct (join_field (leaves_of context) (slots_of context) domain (lookup_of context) (resolve_of context) actions physical field) as [row|] eqn:Hjoin; try discriminate.
    inversion H; subst row. exists context. auto.
  - destruct (legacy rule field); discriminate.
Qed.
End InstalledSourceJoin.

Inductive UsableComponent :=
| Semantic (ordinal expected : nat) (optional : bool) (role : ComponentRole) (carrier : nat)
| Auxiliary (kind : A.SlotSource) (optional : bool) (role : ComponentRole) (carrier : nat).
Definition usable_component component := match component with
  | ParameterComponent _ selected ordinal leaf expected =>
    Semantic ordinal expected (P.is_optional leaf) (component_role selected) (carrier_role selected)
  | AuxiliaryComponent _ selected kind optional =>
    Auxiliary kind optional (component_role selected) (carrier_role selected) end.
Inductive UsableField :=
| UsableInput (components : list UsableComponent)
| UsableText (index : nat)
| UsableEmpty
| UsableUnit.
Definition usable_field field := match field with
  | InputField _ _ components => UsableInput (map usable_component components)
  | TextField _ value => UsableText value
  | EmptyField _ => UsableEmpty
  | UnitField _ => UsableUnit end.
Definition usable_mapping fields := (List.length fields, map usable_field fields).

Theorem usable_parameter_mapping_keeps_semantic_coordinates : forall witness selected ordinal leaf expected,
  usable_component (ParameterComponent witness selected ordinal leaf expected) =
    Semantic ordinal expected (P.is_optional leaf) (component_role selected) (carrier_role selected).
Proof. reflexivity. Qed.

Section CompleteAlternatives.
Context {Alternative Witness Key : Type}.
Variable build : Alternative -> option Witness.
Variable key : Witness -> Key.
Variable key_dec : forall x y : Key, {x = y} + {x <> y}.
Fixpoint agree_all expected alternatives := match alternatives with
  | [] => Some []
  | alternative :: rest => match build alternative with
    | None => None
    | Some witness => if key_dec (key witness) expected then
      match agree_all expected rest with
      | Some witnesses => Some (witness :: witnesses)
      | None => None end
      else None end end.
Definition publish alternatives := match alternatives with
  | [] => None
  | first :: rest => match build first with
    | None => None
    | Some witness => option_map (fun witnesses => (key witness, witness :: witnesses))
      (agree_all (key witness) rest)
    end end.

Theorem agreement_keeps_every_alternative_and_mapping : forall alternatives expected witnesses,
  agree_all expected alternatives = Some witnesses ->
  Forall2 (fun alternative witness => build alternative = Some witness /\ key witness = expected) alternatives witnesses.
Proof.
  induction alternatives as [|alternative rest IH]; intros expected witnesses H; simpl in H.
  - inversion H; constructor.
  - destruct (build alternative) as [witness|] eqn:Hbuild; try discriminate.
    destruct (key_dec (key witness) expected) as [Heq|]; try discriminate.
    destruct (agree_all expected rest) as [tail|] eqn:Htail; try discriminate.
    inversion H; subst witnesses. constructor; [auto|]. now apply IH.
Qed.

Theorem equal_alternatives_retain_order_and_multiplicity : forall alternatives expected witnesses,
  Forall2 (fun alternative witness => build alternative = Some witness /\ key witness = expected) alternatives witnesses ->
  agree_all expected alternatives = Some witnesses.
Proof.
  intros alternatives expected witnesses H. induction H; [reflexivity|].
  destruct H as [Hbuild Hkey]. simpl. rewrite Hbuild.
  destruct (key_dec (key y) expected); [now rewrite IHForall2|contradiction].
Qed.

Theorem a_late_conflict_prevents_publication : forall prefix alternative suffix expected witness,
  build alternative = Some witness -> key witness <> expected ->
  agree_all expected (prefix ++ alternative :: suffix) = None.
Proof.
  induction prefix as [|head prefix IH]; intros alternative suffix expected witness Hbuild Hkey; simpl.
  - rewrite Hbuild. destruct (key_dec (key witness) expected); [contradiction|reflexivity].
  - destruct (build head) as [first|]; [|reflexivity].
    destruct (key_dec (key first) expected); [|reflexivity]. now rewrite (IH alternative suffix expected witness Hbuild Hkey).
Qed.

Theorem a_late_refusal_prevents_publication : forall prefix alternative suffix expected,
  build alternative = None -> agree_all expected (prefix ++ alternative :: suffix) = None.
Proof.
  induction prefix as [|head prefix IH]; intros alternative suffix expected Hbuild; simpl.
  - now rewrite Hbuild.
  - destruct (build head) as [first|]; [|reflexivity].
    destruct (key_dec (key first) expected); [|reflexivity]. now rewrite (IH alternative suffix expected Hbuild).
Qed.

Theorem publication_retains_the_complete_roster : forall alternatives expected witnesses,
  publish alternatives = Some (expected, witnesses) ->
  Forall2 (fun alternative witness => build alternative = Some witness /\ key witness = expected) alternatives witnesses /\
  List.length alternatives = List.length witnesses.
Proof.
  intros alternatives expected witnesses H. destruct alternatives as [|first rest]; simpl in H; try discriminate.
  destruct (build first) as [witness|] eqn:Hbuild; try discriminate.
  destruct (agree_all (key witness) rest) as [tail|] eqn:Htail; try discriminate.
  inversion H; subst expected witnesses.
  assert (Hall : Forall2 (fun alternative observed => build alternative = Some observed /\ key observed = key witness)
    (first :: rest) (witness :: tail)).
  { constructor; [auto|]. now apply agreement_keeps_every_alternative_and_mapping. }
  split; [exact Hall|]. now apply Forall2_length in Hall.
Qed.
End CompleteAlternatives.

End InstalledArgumentJoin.
