From Stdlib Require Import List Bool PeanoNat Lia Strings.String.
From IntegratedRewrite Require Import RewriteProjectionRows RewriteSourceValueView.
From RuntimeGrammar Require Import OwnedSemanticVisitor TaggedReconstructionMachine InstalledFltHeadCodec InstalledFltBindingEnrollment.
Import ListNotations.
Module Q := RewriteProjectionRows.RewriteProjectionRows.
Module A := RewriteProjectionRows.A.
Module B := RewriteProjectionRows.B.
Module V := OwnedSemanticVisitor.OwnedSemanticVisitor.
Module R := TaggedReconstructionMachine.TaggedReconstructionMachine.
Module H := InstalledFltHeadCodec.InstalledFltHeadCodec.
Module E := InstalledFltBindingEnrollment.InstalledFltBindingEnrollment.
Module D := RewriteSourceValueView.D.

Module RewriteProducerBinding.

Inductive SourceKind :=
| Refused | Var | Literal | Nullary | Regular | Collection
| CollectionLiteral | RecursiveNativeLiteral | Binder | MultiBinder.

Definition kind_is_var kind := match kind with Var => true | _ => false end.

Section Roster.
Context {Variant State : Type}.
Variable kind : Variant -> SourceKind.
Variable implicit_var : State -> bool * State.
Variable make_var : State -> Variant * State.
Variable native_literal : list Variant -> State -> option Variant * State.
Variable hol_variants : State -> list Variant * State.

Definition source_is_var variant := kind_is_var (kind variant).

Inductive VariableStep (authored : list Variant) (initial : State) : list Variant -> State -> Prop :=
| existing_variable : existsb source_is_var authored = true ->
    VariableStep authored initial authored initial
| disabled_variable : forall next,
    existsb source_is_var authored = false -> implicit_var initial = (false, next) ->
    VariableStep authored initial authored next
| added_variable : forall probed variant next,
    existsb source_is_var authored = false -> implicit_var initial = (true, probed) ->
    make_var probed = (variant, next) ->
    VariableStep authored initial (authored ++ [variant]) next.

Definition RosterTrace authored initial prefix hol final :=
  exists after_var var_state native hol_state,
    VariableStep authored initial after_var var_state /\
    native_literal after_var var_state = (native, hol_state) /\
    prefix = (match native with Some variant => after_var ++ [variant] | None => after_var end) /\
    hol_variants hol_state = (hol, final).

Theorem the_existing_roster_has_its_exact_callback_trace : forall authored initial roster final,
  V.original_roster source_is_var implicit_var make_var native_literal hol_variants authored initial = (roster, final) ->
  exists prefix hol, roster = prefix ++ hol /\ RosterTrace authored initial prefix hol final.
Proof.
  intros authored initial roster final Hrun. unfold V.original_roster in Hrun.
  destruct (existsb source_is_var authored) eqn:Hhas.
  - destruct (native_literal authored initial) as [native next] eqn:Hnative.
    destruct (hol_variants next) as [hol last] eqn:Hhol.
    injection Hrun as Hroster Hfinal. subst roster final.
    eexists; exists hol. split; [reflexivity|].
    exists authored, initial, native, next. split; [now constructor|].
    split; [exact Hnative|]. split; [reflexivity|exact Hhol].
  - destruct (implicit_var initial) as [enabled probed] eqn:Hprobe.
    destruct enabled.
    + destruct (make_var probed) as [variant after] eqn:Hmake.
      destruct (native_literal (authored ++ [variant]) after) as [native next] eqn:Hnative.
      destruct (hol_variants next) as [hol last] eqn:Hhol.
      injection Hrun as Hroster Hfinal. subst roster final.
      eexists; exists hol. split; [reflexivity|].
      exists (authored ++ [variant]), after, native, next.
      split; [eapply added_variable; eauto|].
      split; [exact Hnative|]. split; [reflexivity|exact Hhol].
    + destruct (native_literal authored probed) as [native next] eqn:Hnative.
      destruct (hol_variants next) as [hol last] eqn:Hhol.
      injection Hrun as Hroster Hfinal. subst roster final.
      eexists; exists hol. split; [reflexivity|].
      exists authored, probed, native, next.
      split; [eapply disabled_variable; eauto|].
      split; [exact Hnative|]. split; [reflexivity|exact Hhol].
Qed.

Theorem callback_trace_reconstructs_the_existing_roster : forall authored initial prefix hol final,
  RosterTrace authored initial prefix hol final ->
  V.shared_roster source_is_var implicit_var make_var native_literal hol_variants authored initial =
    (prefix ++ hol, final).
Proof.
  intros authored initial prefix hol final [after_var [var_state [native [hol_state [Hvar [Hnative [Hprefix Hhol]]]]]]].
  unfold V.shared_roster, V.original_roster. subst prefix.
  destruct Hvar.
  - now rewrite H, Hnative, Hhol.
  - now rewrite H, H0, Hnative, Hhol.
  - now rewrite H, H0, H1, Hnative, Hhol.
Qed.

Theorem callback_trace_retains_the_complete_authored_prefix : forall authored initial prefix hol final,
  RosterTrace authored initial prefix hol final -> exists extra, prefix = authored ++ extra.
Proof.
  intros authored initial prefix hol final [after_var [var_state [native [hol_state [Hvar [Hnative [Hprefix Hhol]]]]]]].
  subst prefix. destruct Hvar; destruct native as [literal|].
  - exists [literal]. reflexivity.
  - exists []. now rewrite app_nil_r.
  - exists [literal]. reflexivity.
  - exists []. now rewrite app_nil_r.
  - exists [variant; literal]. rewrite <- app_assoc. reflexivity.
  - exists [variant]. reflexivity.
Qed.

End Roster.

Definition SuffixAt {Variant : Type} (prefix hol : list Variant) ordinal variant :=
  exists index, ordinal = List.length prefix + index /\ nth_error hol index = Some variant.

Theorem exact_suffix_positions_select_the_same_complete_roster_entry : forall (Variant : Type)
    (prefix hol : list Variant) ordinal variant,
  SuffixAt prefix hol ordinal variant -> nth_error (prefix ++ hol) ordinal = Some variant.
Proof.
  intros Variant prefix hol ordinal variant [index [-> Hnth]].
  rewrite nth_error_app2 by lia. replace (List.length prefix + index - List.length prefix) with index by lia.
  exact Hnth.
Qed.

Theorem an_earlier_equal_variant_does_not_acquire_suffix_provenance : forall (Variant : Type)
    (prefix hol : list Variant) ordinal variant,
  ordinal < List.length prefix -> ~ SuffixAt prefix hol ordinal variant.
Proof. intros Variant prefix hol ordinal variant Hearlier [index [Hindex Hnth]]. lia. Qed.

Section HolBlocks.
Context {Variant Field : Type}.
Variable kind : Variant -> SourceKind.
Variable fields : Variant -> list Field.
Variable binder_pair : Variant -> option (nat * nat).
Variable plain sequence : nat -> Field.

Definition RawHolBlock result domain lam mlam apply mapply :=
  kind lam = Binder /\ fields lam = [] /\ binder_pair lam = Some (domain, result) /\
  kind mlam = MultiBinder /\ fields mlam = [] /\ binder_pair mlam = Some (domain, result) /\
  kind apply = Regular /\ fields apply = [plain result; plain domain] /\
  kind mapply = Regular /\ fields mapply = [plain result; sequence domain].

Inductive HolBlocks (result : nat) : list nat -> list Variant -> Prop :=
| hol_blocks_nil : HolBlocks result [] []
| hol_blocks_cons : forall domain domains lam mlam apply mapply rest,
    RawHolBlock result domain lam mlam apply mapply -> HolBlocks result domains rest ->
    HolBlocks result (domain :: domains) (lam :: mlam :: apply :: mapply :: rest).

Theorem checked_hol_callback_has_exactly_four_entries_per_admitted_pair : forall result domains hol,
  HolBlocks result domains hol -> List.length hol = 4 * List.length domains.
Proof. intros result domains hol Hblocks. induction Hblocks; cbn; lia. Qed.

Theorem checked_hol_callback_preserves_pair_order_and_all_four_branch_positions : forall result domains hol,
  HolBlocks result domains hol -> forall pair_index domain,
  nth_error domains pair_index = Some domain ->
  exists lam mlam apply mapply,
    RawHolBlock result domain lam mlam apply mapply /\
    nth_error hol (4 * pair_index) = Some lam /\
    nth_error hol (4 * pair_index + 1) = Some mlam /\
    nth_error hol (4 * pair_index + 2) = Some apply /\
    nth_error hol (4 * pair_index + 3) = Some mapply.
Proof.
  intros result domains hol Hblocks. induction Hblocks as [|d ds lam mlam apply mapply rest Hblock Hrest IH];
    intros [|index] domain Hnth; try discriminate.
  - cbn in Hnth. injection Hnth as ->. exists lam, mlam, apply, mapply.
    split; [exact Hblock|]. cbn. auto.
  - cbn in Hnth. destruct (IH index domain Hnth) as [l [m [a [ma [Hb [Hl [Hm [Ha Hma]]]]]]]].
    exists l, m, a, ma. split; [exact Hb|].
    replace (4 * S index) with (4 + 4 * index) by lia.
    replace (4 + 4 * index + 1) with (4 + (4 * index + 1)) by lia.
    replace (4 + 4 * index + 2) with (4 + (4 * index + 2)) by lia.
    replace (4 + 4 * index + 3) with (4 + (4 * index + 3)) by lia.
    cbn [nth_error]. auto.
Qed.

Theorem admitted_unary_branch_retains_its_exact_domain_and_roster_position : forall result declared admitted hol prefix pair_index domain,
  HolBlocks result (filter admitted declared) hol ->
  nth_error (filter admitted declared) pair_index = Some domain ->
  exists lam,
    admitted domain = true /\ In domain declared /\
    SuffixAt prefix hol (List.length prefix + 4 * pair_index) lam /\
    kind lam = Binder /\ fields lam = [] /\ binder_pair lam = Some (domain, result).
Proof.
  intros result declared admitted hol prefix pair_index domain Hblocks Hnth.
  destruct (checked_hol_callback_preserves_pair_order_and_all_four_branch_positions _ _ _ Hblocks _ _ Hnth)
    as [lam [mlam [apply [mapply [Hraw [Hlam Hrest]]]]]].
  pose proof (nth_error_In _ _ Hnth) as Hin. apply filter_In in Hin.
  destruct Hin as [Hdeclared Hadmitted]. destruct Hraw as [Hkind [Hfields [Hpair Hraw]]].
  exists lam. split; [exact Hadmitted|]. split; [exact Hdeclared|].
  split; [exists (4 * pair_index); auto|]. auto.
Qed.

End HolBlocks.

Definition family_name kind : string :=
  match kind with
  | Var => "implicit-variable"%string
  | Literal => "implicit-literal"%string
  | CollectionLiteral => "implicit-collection-literal"%string
  | RecursiveNativeLiteral => "implicit-recursive-native-literal"%string
  | _ => "generated-constructor"%string
  end.

Section Binding.
Context {Source Category Variant Entry : Type}.
Variable categories : Source -> list Category.
Variable category_name : Category -> string.
Variable category_tag : Category -> nat.
Variable roster : Source -> Category -> list Variant.
Variable layout : Source -> Category -> list Entry.
Variable source_kind : Variant -> SourceKind.
Variable variant_label : Variant -> string.
Variable entry_variant : Entry -> Variant.
Variable constructor_tag : Entry -> nat.
Variable accepted_discriminant : Entry -> option nat.
Variable grammar_category : Source -> string -> option nat.
Variable production_lookup : Source -> string -> string -> option (nat * nat).
Variable generated_constructor : Source -> Category -> Entry -> option nat.
Variable qualified_label : Source -> Category -> Variant -> B.Bytes.
Variable artifact_fields : Source -> Category -> Entry -> option (list Q.SchemaView).
Variable artifact_payload : Source -> Category -> Entry -> option (option nat).
Variable reconstruction_plan : Source -> Category -> Entry -> option R.ConstructorPlan.
Variable signature : Source -> list Q.SignatureRow.
Variable descriptors : Source -> list R.DispatchSlot.

Definition OriginMatches source category variant entry row :=
  match production_lookup source (category_name category) (variant_label variant) with
  | Some (production, constructor) =>
      Q.signature_origin row = inl production /\
      A.layout_constructor (Q.signature_layout row) = constructor
  | None =>
      Q.signature_origin row = inr (list_ascii_of_string (family_name (source_kind variant)), constructor_tag entry) /\
      generated_constructor source category entry = Some (A.layout_constructor (Q.signature_layout row))
  end.

Record BoundRow source category_index ordinal row_index category variant entry row : Prop := {
  bound_category : nth_error (categories source) category_index = Some category;
  bound_category_tag : category_tag category = category_index;
  bound_roster : nth_error (roster source category) ordinal = Some variant;
  bound_layout : nth_error (layout source category) ordinal = Some entry;
  bound_variant : entry_variant entry = variant;
  bound_constructor_tag : constructor_tag entry = ordinal;
  bound_not_refused : source_kind variant <> Refused;
  bound_discriminant : accepted_discriminant entry = Some (A.layout_discriminant (Q.signature_layout row));
  bound_grammar_category : grammar_category source (category_name category) = Some (A.layout_category (Q.signature_layout row));
  bound_signature : nth_error (signature source) row_index = Some row;
  bound_operator_id : Q.signature_operator_id row = row_index;
  bound_label : Q.signature_label row = qualified_label source category variant;
  bound_fields : artifact_fields source category entry = Some (Q.signature_fields row);
  bound_payload : artifact_payload source category entry = Some (Q.signature_payload_schema row);
  bound_origin : OriginMatches source category variant entry row
}.

Record BoundDescriptor source category_index ordinal row_index category variant entry row descriptor : Prop := {
  descriptor_row : BoundRow source category_index ordinal row_index category variant entry row;
  descriptor_index : nth_error (descriptors source) (A.layout_discriminant (Q.signature_layout row)) = Some (R.ConstructorSlot descriptor);
  descriptor_category : R.descriptor_category descriptor = category_index;
  descriptor_constructor : R.descriptor_constructor descriptor = ordinal;
  descriptor_discriminant : R.descriptor_discriminant descriptor = A.layout_discriminant (Q.signature_layout row);
  descriptor_shape : reconstruction_plan source category entry = Some (R.descriptor_plan descriptor)
}.

Theorem one_source_and_fixed_coordinates_select_one_complete_binding : forall source category_index ordinal row_index
    category variant entry row category' variant' entry' row',
  BoundRow source category_index ordinal row_index category variant entry row ->
  BoundRow source category_index ordinal row_index category' variant' entry' row' ->
  category = category' /\ variant = variant' /\ entry = entry' /\ row = row'.
Proof.
  intros source ci ordinal ri c v e r c' v' e' r' Hleft Hright.
  destruct Hleft. destruct Hright.
  assert (c = c') by congruence. subst c'.
  repeat split; congruence.
Qed.

Theorem one_source_and_fixed_coordinates_select_one_reconstruction_descriptor : forall source category_index ordinal row_index
    category variant entry row descriptor category' variant' entry' row' descriptor',
  BoundDescriptor source category_index ordinal row_index category variant entry row descriptor ->
  BoundDescriptor source category_index ordinal row_index category' variant' entry' row' descriptor' ->
  descriptor = descriptor'.
Proof.
  intros source ci ordinal ri c v e r d c' v' e' r' d' Hleft Hright.
  destruct Hleft as [Hrow Hindex Hcat Hctor Hdisc Hshape].
  destruct Hright as [Hrow' Hindex' Hcat' Hctor' Hdisc' Hshape'].
  destruct (one_source_and_fixed_coordinates_select_one_complete_binding _ _ _ _ _ _ _ _ _ _ _ _ Hrow Hrow')
    as [-> [-> [-> ->]]]. congruence.
Qed.

Theorem refused_variants_have_no_bound_signature_row : forall source ci ordinal ri c v e row,
  source_kind v = Refused -> ~ BoundRow source ci ordinal ri c v e row.
Proof. intros source ci ordinal ri c v e row Hrefused Hbound. destruct Hbound. contradiction. Qed.

Theorem a_changed_raw_kind_cannot_bind_to_the_same_layout_entry : forall source ci ordinal ri c v e row,
  source_kind v <> source_kind (entry_variant e) -> ~ BoundRow source ci ordinal ri c v e row.
Proof. intros source ci ordinal ri c v e row Hkind Hbound. destruct Hbound. congruence. Qed.

Theorem a_bound_row_retains_raw_kind_complete_fields_payload_and_separate_coordinates : forall source ci ordinal ri c v e row,
  BoundRow source ci ordinal ri c v e row ->
  source_kind (entry_variant e) = source_kind v /\ constructor_tag e = ordinal /\
  category_tag c = ci /\ Q.signature_operator_id row = ri /\
  accepted_discriminant e = Some (A.layout_discriminant (Q.signature_layout row)) /\
  artifact_fields source c e = Some (Q.signature_fields row) /\
  artifact_payload source c e = Some (Q.signature_payload_schema row).
Proof. intros source ci ordinal ri c v e row Hbound. destruct Hbound. subst. repeat split; try assumption; reflexivity. Qed.

Theorem changed_field_order_or_payload_cannot_bind_to_the_same_source_entry : forall source ci ordinal ri c v e row fields payload,
  artifact_fields source c e = Some fields -> artifact_payload source c e = Some payload ->
  (Q.signature_fields row <> fields \/ Q.signature_payload_schema row <> payload) ->
  ~ BoundRow source ci ordinal ri c v e row.
Proof.
  intros source ci ordinal ri c v e row fields payload Hfields Hpayload Hdifferent Hbound.
  destruct Hbound. destruct Hdifferent; congruence.
Qed.

Theorem the_bound_descriptor_joins_generated_tags_to_canonical_coordinates : forall source ci ordinal ri c v e row descriptor,
  BoundDescriptor source ci ordinal ri c v e row descriptor ->
  R.descriptor_category descriptor = category_tag c /\
  R.descriptor_constructor descriptor = constructor_tag e /\
  grammar_category source (category_name c) = Some (A.layout_category (Q.signature_layout row)) /\
  OriginMatches source c v e row /\
  R.descriptor_discriminant descriptor = A.layout_discriminant (Q.signature_layout row) /\
  reconstruction_plan source c e = Some (R.descriptor_plan descriptor).
Proof.
  intros source ci ordinal ri c v e row descriptor Hbound.
  destruct Hbound as [Hrow Hindex Hcat Hctor Hdisc Hshape]. destruct Hrow.
  repeat split; try assumption; congruence.
Qed.

Theorem a_bound_hol_entry_uses_its_actual_suffix_ordinal : forall source ci ordinal ri c v e row prefix hol,
  BoundRow source ci ordinal ri c v e row ->
  roster source c = prefix ++ hol -> SuffixAt prefix hol ordinal v ->
  nth_error (roster source c) (constructor_tag e) = Some v /\
  List.length prefix <= constructor_tag e.
Proof.
  intros source ci ordinal ri c v e row prefix hol Hrow Hroster Hsuffix.
  destruct Hrow. split; [congruence|]. destruct Hsuffix as [index [Hordinal Hnth]]. lia.
Qed.

Theorem an_authored_binder_row_is_not_the_generated_function_entry : forall source ci ordinal ri c v e row prefix hol,
  BoundRow source ci ordinal ri c v e row -> source_kind v = Binder ->
  ordinal < List.length prefix -> ~ SuffixAt prefix hol ordinal v.
Proof. intros. now apply an_earlier_equal_variant_does_not_acquire_suffix_provenance. Qed.

Context {State Field : Type}.
Variable authored : Source -> Category -> list Variant.
Variable initial : Source -> Category -> State.
Variable implicit_callback : Source -> Category -> State -> bool * State.
Variable variable_callback : Source -> Category -> State -> Variant * State.
Variable native_callback : Source -> Category -> list Variant -> State -> option Variant * State.
Variable hol_callback : Source -> Category -> State -> list Variant * State.
Variable raw_fields : Variant -> list Field.
Variable raw_pair : Variant -> option (nat * nat).
Variable plain_field sequence_field : nat -> Field.
Variable raw_result : Source -> Category -> nat.
Variable declared_domains : Source -> list nat.
Variable admitted_domain : Source -> Category -> nat -> bool.

Record BoundHolUnary source ci ordinal ri c v e row prefix hol final pair_index domain : Prop := {
  hol_bound_row : BoundRow source ci ordinal ri c v e row;
  hol_actual_trace : RosterTrace source_kind (implicit_callback source c) (variable_callback source c)
    (native_callback source c) (hol_callback source c) (authored source c) (initial source c) prefix hol final;
  hol_complete_roster : roster source c = prefix ++ hol;
  hol_checked_blocks : HolBlocks source_kind raw_fields raw_pair plain_field sequence_field
    (raw_result source c) (filter (admitted_domain source c) (declared_domains source)) hol;
  hol_selected_pair : nth_error (filter (admitted_domain source c) (declared_domains source)) pair_index = Some domain;
  hol_selected_ordinal : ordinal = List.length prefix + 4 * pair_index
}.

Theorem actual_callback_provenance_derives_the_selected_unary_shape : forall source ci ordinal ri c v e row prefix hol final pair_index domain,
  BoundHolUnary source ci ordinal ri c v e row prefix hol final pair_index domain ->
  source_kind v = Binder /\ raw_fields v = [] /\ raw_pair v = Some (domain, raw_result source c) /\
  admitted_domain source c domain = true /\ In domain (declared_domains source) /\
  SuffixAt prefix hol ordinal v /\
  V.shared_roster (source_is_var source_kind) (implicit_callback source c) (variable_callback source c)
    (native_callback source c) (hol_callback source c) (authored source c) (initial source c) =
    (roster source c, final).
Proof.
  intros source ci ordinal ri c v e row prefix hol final pair_index domain
    [Hrow Htrace Hroster Hblocks Hpair Hordinal].
  destruct (admitted_unary_branch_retains_its_exact_domain_and_roster_position source_kind raw_fields raw_pair
    plain_field sequence_field _ _ _ _ prefix _ _ Hblocks Hpair)
    as [lam [Hadmitted [Hdeclared [Hsuffix [Hkind [Hfields Hrawpair]]]]]].
  pose proof (exact_suffix_positions_select_the_same_complete_roster_entry _ _ _ _ _ Hsuffix) as Hlam.
  assert (lam = v).
  { destruct Hrow. rewrite <- Hroster, <- Hordinal in Hlam. congruence. }
  subst lam. split; [exact Hkind|]. split; [exact Hfields|]. split; [exact Hrawpair|].
  split; [exact Hadmitted|]. split; [exact Hdeclared|]. split; [now rewrite Hordinal|].
  rewrite Hroster. now apply callback_trace_reconstructs_the_existing_roster.
Qed.

Theorem no_authored_position_can_be_reclassified_by_an_arbitrary_suffix_split : forall source ci ordinal ri c v e row prefix hol final pair_index domain,
  ordinal < List.length (authored source c) ->
  ~ BoundHolUnary source ci ordinal ri c v e row prefix hol final pair_index domain.
Proof.
  intros source ci ordinal ri c v e row prefix hol final pair_index domain Hearlier
    [Hrow Htrace Hroster Hblocks Hpair Hordinal].
  destruct (callback_trace_retains_the_complete_authored_prefix _ _ _ _ _ _ _ _ _ _ Htrace) as [extra Hprefix].
  rewrite Hprefix, app_length in Hordinal. lia.
Qed.

Variable installed_bindings : Source -> list H.ConstructorBinding.
Variable installed_constructors : Source -> D.Constructors.
Variable installed_signature : Source -> nat -> option E.AdmittedSignature.
Variable installed_sort : Source -> nat -> option (string * E.AdmittedSortShape).
Variable recorded_grammar_label : Source -> nat -> option string.
Variable category_sort : Source -> nat -> option nat.

Definition BoundConstructor source ci ordinal ri c v e row binding :=
  BoundRow source ci ordinal ri c v e row /\
  category_sort source (A.layout_category (Q.signature_layout row)) = Some (H.semantic_result binding) /\
  exists sig sort_name sort_shape joined production recorded_label,
    installed_signature source (H.semantic_constructor binding) = Some sig /\
    installed_sort source (E.image_result sig) = Some (sort_name, sort_shape) /\
    E.join_named_sort (A.layout_category (Q.signature_layout row)) (category_name c)
      (E.image_result sig) sort_name sort_shape = Some joined /\
    production_lookup source (category_name c) (variant_label v) = Some (production, E.image_grammar_constructor sig) /\
    recorded_grammar_label source (E.image_grammar_constructor sig) = Some recorded_label /\
    E.assemble_entry sig joined (variant_label v) recorded_label = Some binding /\
    H.check_bindings (installed_bindings source) = true /\ In binding (installed_bindings source) /\
    D.constructor_view (installed_constructors source) (H.semantic_constructor binding)
      (List.length (H.semantic_domain binding)) None = Some (H.semantic_domain binding, H.semantic_result binding).

Theorem source_bound_constructor_joins_the_actual_label_result_and_complete_signature : forall source ci ordinal ri c v e row binding,
  BoundConstructor source ci ordinal ri c v e row binding ->
  H.grammar_category binding = A.layout_category (Q.signature_layout row) /\
  H.grammar_constructor binding = A.layout_constructor (Q.signature_layout row) /\
  H.reflected_label binding = variant_label v /\
  H.reflected_lookup (installed_bindings source) (H.semantic_result binding) (variant_label v) = Some binding /\
  H.semantic_lookup (installed_bindings source) (H.semantic_constructor binding) = Some binding /\
  D.constructor_view (installed_constructors source) (H.semantic_constructor binding)
    (List.length (H.semantic_domain binding)) None = Some (H.semantic_domain binding, H.semantic_result binding).
Proof.
  intros source ci ordinal ri c v e row binding
    [Hrow [Hcategory_sort [sig [sort_name [shape [joined [production [recorded [Hsig [Hsort [Hjoin [Hproduction [Hrecorded [Hassembly [Hchecked [Hin Hview]]]]]]]]]]]]]]]].
  pose proof (E.named_join_retains_both_coordinates_and_exact_carrier _ _ _ _ _ _ Hjoin)
    as [Hname [Hcategory [Hresult Hshape]]].
  pose proof (E.assembly_uses_same_join_label_and_complete_signature _ _ _ _ _ Hassembly)
    as [Hcategory' [Hresult' [Hlabel Hbinding]]].
  destruct (H.checked_entry_has_exact_inverses _ _ Hchecked Hin) as [Hforward Hreverse].
  assert (Hgrammar : A.layout_constructor (Q.signature_layout row) = E.image_grammar_constructor sig).
  { destruct Hrow. unfold OriginMatches in bound_origin0. rewrite Hproduction in bound_origin0. tauto. }
  subst binding. cbn in *. split; [congruence|]. split; [congruence|].
  split; [reflexivity|]. split; [exact Hforward|]. split; assumption.
Qed.

Theorem fixed_source_coordinates_determine_the_complete_installed_constructor_binding : forall source ci ordinal ri
    c v e row binding c' v' e' row' binding',
  BoundConstructor source ci ordinal ri c v e row binding ->
  BoundConstructor source ci ordinal ri c' v' e' row' binding' -> binding = binding'.
Proof.
  intros source ci ordinal ri c v e row binding c' v' e' row' binding' Hleft Hright.
  pose proof (source_bound_constructor_joins_the_actual_label_result_and_complete_signature _ _ _ _ _ _ _ _ _ Hleft)
    as [_ [_ [_ [Hlookup _]]]].
  pose proof (source_bound_constructor_joins_the_actual_label_result_and_complete_signature _ _ _ _ _ _ _ _ _ Hright)
    as [_ [_ [_ [Hlookup' _]]]].
  destruct Hleft as [Hrow [Hsort Hleft]]. destruct Hright as [Hrow' [Hsort' Hright]].
  destruct (one_source_and_fixed_coordinates_select_one_complete_binding _ _ _ _ _ _ _ _ _ _ _ _ Hrow Hrow')
    as [-> [-> [-> ->]]].
  assert (H.semantic_result binding = H.semantic_result binding') as Hsame by congruence.
  rewrite Hsame in Hlookup. congruence.
Qed.

Theorem source_bound_constructor_retains_its_actual_named_syntax_sort : forall source ci ordinal ri c v e row binding,
  BoundConstructor source ci ordinal ri c v e row binding ->
  category_sort source (A.layout_category (Q.signature_layout row)) = Some (H.semantic_result binding) /\
  exists carrier, installed_sort source (H.semantic_result binding) = Some (category_name c, E.SyntaxShape carrier).
Proof.
  intros source ci ordinal ri c v e row binding
    [Hrow [Hcategory_sort [sig [sort_name [shape [joined [production [recorded [Hsig [Hsort [Hjoin [Hproduction [Hrecorded [Hassembly Hrest]]]]]]]]]]]]]].
  split; [exact Hcategory_sort|].
  pose proof (E.named_join_retains_both_coordinates_and_exact_carrier _ _ _ _ _ _ Hjoin)
    as [Hname [Hcategory [Hresult Hshape]]].
  pose proof (E.assembly_uses_same_join_label_and_complete_signature _ _ _ _ _ Hassembly)
    as [Hcategory' [Hresult' [Hlabel Hbinding]]].
  exists (E.bound_literal joined). subst binding. cbn. now rewrite <- Hname, Hshape in Hsort.
Qed.

End Binding.

Definition ConstructorRowBinding table constructors row binding :=
  H.check_bindings table = true /\ In binding table /\
  H.grammar_category binding = A.layout_category (Q.signature_layout row) /\
  H.grammar_constructor binding = A.layout_constructor (Q.signature_layout row) /\
  D.constructor_view constructors (H.semantic_constructor binding) (List.length (H.semantic_domain binding)) None =
    Some (H.semantic_domain binding, H.semantic_result binding).

Theorem installed_constructor_binding_retains_exact_identity_domain_and_result : forall table constructors row binding,
  ConstructorRowBinding table constructors row binding ->
  H.reflected_lookup table (H.semantic_result binding) (H.reflected_label binding) = Some binding /\
  H.semantic_lookup table (H.semantic_constructor binding) = Some binding /\
  H.grammar_category binding = A.layout_category (Q.signature_layout row) /\
  H.grammar_constructor binding = A.layout_constructor (Q.signature_layout row) /\
  D.constructor_view constructors (H.semantic_constructor binding) (List.length (H.semantic_domain binding)) None =
    Some (H.semantic_domain binding, H.semantic_result binding).
Proof.
  intros table constructors row binding [Hchecked [Hin [Hcat [Hctor Hsignature]]]].
  destruct (H.checked_entry_has_exact_inverses _ _ Hchecked Hin) as [Hforward Hreverse]. auto 8.
Qed.

Definition fixture_kind entry :=
  match entry with 0 | 4 => Binder | 1 => Refused | 2 => Var | 3 => Literal | 5 => MultiBinder | _ => Regular end.
Definition fixture_raw_fields entry : list (nat * bool) :=
  match entry with
  | 0 => [(8, false)]
  | 6 => [(7, false); (8, false)]
  | 7 => [(7, false); (8, true)]
  | _ => []
  end.
Definition fixture_pair entry := match entry with 0 | 4 | 5 => Some (8, 7) | _ => None end.
Definition fixture_plain (category : nat) := (category, false).
Definition fixture_sequence (category : nat) := (category, true).
Definition fixture_roster := [0; 1; 2; 3; 4; 5; 6; 7].
Definition fixture_prefix := [0; 1; 2; 3].
Definition fixture_hol := [4; 5; 6; 7].
Definition fixture_accepted := [0; 2; 3; 4; 5; 6; 7].
Definition fixture_label entry :=
  match entry with
  | 0 => "Ordinary"%string | 1 => "Refused"%string | 2 => "Var"%string | 3 => "Literal"%string
  | 4 => "LamName"%string | 5 => "MLamName"%string | 6 => "ApplyName"%string | _ => "MApplyName"%string
  end.
Definition fixture_scope minimum maximum :=
  Q.SchemaScope (RewriteProjectionRows.O.scope_schema 8 7 minimum maximum).
Definition fixture_fields entry :=
  match entry with
  | 0 => [Q.SchemaChild 8; fixture_scope 1 (Some 1)]
  | 2 => [Q.SchemaVariable 7]
  | 4 => [fixture_scope 1 (Some 1)]
  | 5 => [fixture_scope 0 None]
  | 6 => [Q.SchemaChild 7; Q.SchemaChild 8]
  | 7 => [Q.SchemaChild 7; Q.SchemaSequence 8]
  | _ => []
  end.
Definition fixture_payload entry := match entry with 3 => Some 0 | _ => None end.
Definition fixture_stable entry := entry - 1.
Definition fixture_discriminant entry := match entry with 1 => None | _ => Some (fixture_stable entry) end.
Definition fixture_qualified entry := list_ascii_of_string (String.append "Fixture::Proc::"%string (fixture_label entry)).
Definition fixture_row entry :=
  Q.signature_row (fixture_stable entry) (A.operator_layout 7 (41 + entry) (fixture_stable entry) (fixture_payload entry))
    (fixture_qualified entry)
    (match entry with 0 => inl 11 | _ => inr (list_ascii_of_string (family_name (fixture_kind entry)), entry) end)
    (fixture_payload entry) (fixture_fields entry).
Definition fixture_plan entry :=
  match entry with
  | 0 => R.BinderPlan [R.CategoryField 1 R.Required] 0 R.SingleBinder
  | 1 => R.RejectPlan
  | 2 | 3 => R.DirectLeafPlan
  | 4 => R.BinderPlan [] 0 R.SingleBinder
  | 5 => R.BinderPlan [] 0 (R.MultiBinder 0)
  | 6 => R.FixedPlan [R.CategoryField 0 R.Required; R.CategoryField 1 R.Required]
  | _ => R.FixedPlan [R.CategoryField 0 R.Required; R.ProjectedField (R.SequenceProjection 1) R.Required]
  end.
Definition fixture_descriptor entry := R.descriptor 0 entry (fixture_stable entry) (fixture_plan entry).
Definition fixture_category_name category := match category with 0 => "Proc"%string | _ => "Name"%string end.
Definition fixture_grammar_category (_ : unit) name :=
  if String.eqb name "Proc"%string then Some 7 else if String.eqb name "Name"%string then Some 8 else None.
Definition fixture_production (_ : unit) (category : string) label :=
  if String.eqb category "Proc"%string && String.eqb label "Ordinary"%string then Some (11, 41) else None.

Definition FixtureBound := @BoundRow unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted).

Definition FixtureDescriptorBound := @BoundDescriptor unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ _ entry => Some (fixture_plan entry)) (fun _ => map fixture_row fixture_accepted)
  (fun _ => map (fun entry => R.ConstructorSlot (fixture_descriptor entry)) fixture_accepted).

Definition FixtureHolBound := @BoundHolUnary unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted) nat (nat * bool)%type
  (fun _ _ => [0; 1]) (fun _ _ => 0)
  (fun _ _ state => (true, S state)) (fun _ _ state => (2, S state))
  (fun _ _ _ state => (Some 3, S state)) (fun _ _ state => (fixture_hol, S state))
  fixture_raw_fields fixture_pair fixture_plain fixture_sequence
  (fun _ _ => 7) (fun _ => [8]) (fun _ _ domain => Nat.eqb domain 8).

Definition fixture_installed_binding := H.binding 7 41 "Ordinary"%string 99 10 [20; 30].
Definition fixture_installed_signature := E.signature 99 [20; 30] 10 7 41.
Definition fixture_category_sort (_ : unit) category := if Nat.eqb category 7 then Some 10 else None.
Definition FixtureConstructorBound category_lookup := @BoundConstructor unit nat nat nat
  (fun _ => [0; 1]) fixture_category_name (fun category => category)
  (fun _ _ => fixture_roster) (fun _ _ => fixture_roster) fixture_kind fixture_label
  (fun entry => entry) (fun entry => entry) fixture_discriminant fixture_grammar_category fixture_production
  (fun _ _ entry => Some (41 + entry)) (fun _ _ entry => fixture_qualified entry)
  (fun _ _ entry => Some (fixture_fields entry)) (fun _ _ entry => Some (fixture_payload entry))
  (fun _ => map fixture_row fixture_accepted)
  (fun _ => [fixture_installed_binding]) (fun _ => [(99, ([20; 30], 10))])
  (fun _ constructor => if Nat.eqb constructor 99 then Some fixture_installed_signature else None)
  (fun _ sort => if Nat.eqb sort 10 then Some ("Proc"%string, E.SyntaxShape None) else None)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None) category_lookup.

Example the_fixture_reuses_the_actual_roster_callbacks_and_retains_the_refused_slot :
  V.shared_roster (fun entry => kind_is_var (fixture_kind entry))
    (fun state : nat => (true, S state)) (fun state => (2, S state))
    (fun _ state => (Some 3, S state)) (fun state => (fixture_hol, S state))
    [0; 1] 0 = (fixture_roster, 4).
Proof. reflexivity. Qed.

Example the_fixture_checks_all_four_hol_entries_with_the_actual_domain :
  HolBlocks fixture_kind fixture_raw_fields fixture_pair fixture_plain fixture_sequence 7 [8] fixture_hol.
Proof. constructor; [repeat split; reflexivity|constructor]. Qed.

Example ordinary_binder_and_generated_unary_entry_keep_their_distinct_positions_and_headers :
  fixture_kind 0 = Binder /\ fixture_kind 4 = Binder /\
  FixtureDescriptorBound tt 0 0 0 0 0 0 (fixture_row 0) (fixture_descriptor 0) /\
  FixtureDescriptorBound tt 0 4 3 0 4 4 (fixture_row 4) (fixture_descriptor 4) /\
  SuffixAt fixture_prefix fixture_hol 4 4 /\ ~ SuffixAt fixture_prefix fixture_hol 0 0 /\
  R.descriptor_category (fixture_descriptor 4) <> A.layout_category (Q.signature_layout (fixture_row 4)) /\
  R.descriptor_constructor (fixture_descriptor 4) <> A.layout_constructor (Q.signature_layout (fixture_row 4)).
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  split.
  - constructor; try reflexivity. constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
  - split.
    + constructor; try reflexivity. constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
    + split; [exists 0; split; reflexivity|].
      split; [apply an_earlier_equal_variant_does_not_acquire_suffix_provenance; cbn; lia|].
      split; discriminate.
Qed.

Example generated_variable_and_literal_are_selected_by_their_raw_kinds :
  FixtureBound tt 0 2 1 0 2 2 (fixture_row 2) /\ fixture_kind 2 = Var /\
  Q.signature_fields (fixture_row 2) = [Q.SchemaVariable 7] /\
  FixtureBound tt 0 3 2 0 3 3 (fixture_row 3) /\ fixture_kind 3 = Literal /\
  Q.signature_payload_schema (fixture_row 3) = Some 0.
Proof.
  split; [constructor; cbn; try reflexivity; try discriminate; split; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [constructor; cbn; try reflexivity; try discriminate; split; reflexivity|].
  split; reflexivity.
Qed.

Example the_generated_unary_fixture_is_bound_to_its_actual_callbacks_and_signature_row :
  FixtureHolBound tt 0 4 3 0 4 4 (fixture_row 4) fixture_prefix fixture_hol 4 0 8.
Proof.
  constructor.
  - constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
  - exists [0; 1; 2], 2, (Some 3), 3.
    split.
    + apply added_variable with (probed := 1) (variant := 2); reflexivity.
    + split; [reflexivity|]. split; reflexivity.
  - reflexivity.
  - exact the_fixture_checks_all_four_hol_entries_with_the_actual_domain.
  - reflexivity.
  - reflexivity.
Qed.

Example an_empty_prefix_cannot_relabel_the_authored_binder_as_a_generated_function :
  forall final pair_index domain,
  ~ FixtureHolBound tt 0 0 0 0 0 0 (fixture_row 0) [] fixture_roster final pair_index domain.
Proof.
  intros final pair_index domain.
  apply no_authored_position_can_be_reclassified_by_an_arbitrary_suffix_split. cbn. lia.
Qed.

Example a_wrong_roster_index_cannot_select_the_generated_unary_entry :
  ~ FixtureBound tt 0 3 3 0 4 4 (fixture_row 4).
Proof. intros Hbound. destruct Hbound as [_ _ Hroster]. discriminate Hroster. Qed.

Example changing_the_hol_domain_does_not_preserve_the_callback_refinement :
  ~ RawHolBlock fixture_kind fixture_raw_fields fixture_pair fixture_plain fixture_sequence 7 9 4 5 6 7.
Proof. intros [_ [_ [Hpair _]]]. discriminate Hpair. Qed.

Definition reordered_fixture_row :=
  Q.signature_row 0 (A.operator_layout 7 41 0 None) (fixture_qualified 0) (inl 11) None
    [fixture_scope 1 (Some 1); Q.SchemaChild 8].

Example a_reordered_binder_prefix_cannot_bind_to_the_original_layout :
  ~ FixtureBound tt 0 0 0 0 0 0 reordered_fixture_row.
Proof. intros Hbound. destruct Hbound as [_ _ _ _ _ _ _ _ _ _ _ _ Hfields]. discriminate Hfields. Qed.

Example the_installed_constructor_fixture_joins_the_same_source_row_label_sort_and_domain :
  FixtureConstructorBound fixture_category_sort tt 0 0 0 0 0 0 (fixture_row 0) fixture_installed_binding.
Proof.
  split.
  - constructor; cbn; try reflexivity; try discriminate. split; reflexivity.
  - split; [reflexivity|].
    exists fixture_installed_signature, "Proc"%string, (E.SyntaxShape None),
      (E.sort_binding 7 10 None), 11, "Ordinary"%string.
    repeat split; try reflexivity. now left.
Qed.

Example a_wrong_category_to_sort_result_cannot_admit_the_installed_constructor :
  ~ FixtureConstructorBound (fun _ _ => Some 11) tt 0 0 0 0 0 0 (fixture_row 0) fixture_installed_binding.
Proof. intros [_ [Hsort _]]. discriminate Hsort. Qed.

End RewriteProducerBinding.
