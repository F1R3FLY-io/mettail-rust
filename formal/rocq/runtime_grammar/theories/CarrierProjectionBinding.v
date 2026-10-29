From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From RuntimeGrammar Require Import CarrierProjection TypedProjectionRelation
  HostProfileLifecycle InstalledLanguageAuthority CapabilitySeparation.
Import ListNotations.

Module CarrierProjectionBinding.
Module C := CarrierProjection.CarrierProjection.
Module P := TypedProjectionRelation.TypedProjectionRelation.
Module A := TypedProjectionRelation.InstalledProjectionAdapter.
Module H := HostProfileLifecycle.HostProfileLifecycle.

Inductive Route := ClosedData (category : nat)
                 | SemanticTransit (category constructor operator : nat).

Record ScalarEntry := scalar_entry {
  entry_sort : nat;
  entry_route : Route;
  entry_key_abi : option nat;
  entry_descriptor : C.Descriptor
}.

Record CompiledProfile := compiled_profile {
  profile_identity : nat;
  signature_identity : nat;
  codec_identity : nat;
  compiled_provider : H.CodecProvider;
  complete_profile_record : list nat;
  complete_manifest : list nat;
  scalar_entries : list ScalarEntry
}.

Record Declaration := declaration {
  declaration_id : nat;
  declaration_signature : P.Signature;
  declaration_directions : list P.Direction;
  declaration_carrier : bool;
  declaration_guest_kind : nat;
  declaration_host_kind : nat;
  declaration_host_signature : nat;
  declaration_host_codec : nat
}.

Record Source := source {
  source_owner : nat;
  source_projected : nat;
  source_base : nat;
  source_execution : nat;
  source_declarations : list Declaration
}.

Record Header := header {
  header_projected : nat;
  header_base : nat;
  header_execution : nat;
  header_host_signature : nat;
  header_host_codec : nat
}.

Record Relation := relation {
  relation_id : nat;
  relation_direction : P.Direction;
  relation_input : P.Endpoint;
  relation_output : P.Endpoint;
  relation_carrier : bool;
  relation_dispatch : option nat
}.

Record Image := image {
  image_header : Header;
  image_relations : list Relation;
  image_remaining_fields : list nat
}.

Definition route_eq_dec : forall x y : Route, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition entry_eq_dec : forall x y : ScalarEntry, {x = y} + {x <> y}.
Proof.
  decide equality; try apply C.descriptor_eq_dec; try apply route_eq_dec;
    try apply Nat.eq_dec. decide equality; apply Nat.eq_dec.
Defined.

Definition profile_eq_dec : forall x y : CompiledProfile, {x = y} + {x <> y}.
Proof.
  decide equality; try apply H.provider_eq_dec; try apply Nat.eq_dec;
    apply list_eq_dec; try apply entry_eq_dec; apply Nat.eq_dec.
Defined.

Definition header_eq_dec : forall x y : Header, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition relation_eq_dec : forall x y : Relation, {x = y} + {x <> y}.
Proof.
  decide equality; try apply A.endpoint_eq_dec; try apply A.direction_eq_dec;
    try apply Bool.bool_dec; try apply Nat.eq_dec.
  decide equality; apply Nat.eq_dec.
Defined.

Definition only {T : Type} (xs : list T) : option T :=
  match xs with [x] => Some x | _ => None end.

Lemma only_exact : forall T (xs : list T) x,
  only xs = Some x <-> xs = [x].
Proof.
  intros T xs x. destruct xs as [|a [|b rest]]; cbn; split;
    intros Eq; try discriminate; inversion Eq; reflexivity.
Qed.

Definition select_declaration src id :=
  only (filter (fun d => Nat.eqb (declaration_id d) id)
    (source_declarations src)).

Definition select_entry profile sort :=
  only (filter (fun e => Nat.eqb (entry_sort e) sort) (scalar_entries profile)).

Definition select_relation img id direction :=
  only (filter (fun r => Nat.eqb (relation_id r) id &&
    H.equalb A.direction_eq_dec (relation_direction r) direction)
    (image_relations img)).

Definition expected_header src profile :=
  header (source_projected src) (source_base src) (source_execution src)
    (signature_identity profile) (codec_identity profile).

Definition header_commitments h :=
  [header_projected h; header_base h; header_execution h;
   header_host_signature h; header_host_codec h].

Definition source_binding src profile d direction entry :=
  C.binding (declaration_signature d) (declaration_id d) direction
    (declaration_guest_kind d) (declaration_host_kind d)
    (entry_descriptor entry) (header_commitments (expected_header src profile)).

Definition expected_relation src profile d direction entry :=
  let b := source_binding src profile d direction entry in
  relation (declaration_id d) direction (C.input_endpoint b) (C.output_endpoint b)
    true None.

Definition scalar_supportedb entry :=
  match entry_route entry with
  | ClosedData _ => false
  | SemanticTransit _ _ _ =>
      let d := entry_descriptor entry in
      Nat.eqb (C.descriptor_domain d) 0 &&
      ((Nat.eqb (C.descriptor_kind d) 0 && Nat.eqb (C.descriptor_native_type d) 0) ||
       (Nat.eqb (C.descriptor_kind d) 5 && Nat.eqb (C.descriptor_native_type d) 1))
  end.

Definition selection_check src profile d direction entry :=
  declaration_carrier d &&
  existsb (fun other => H.equalb A.direction_eq_dec other direction)
    (declaration_directions d) &&
  Nat.eqb (P.guest_owner (declaration_signature d)) (source_owner src) &&
  Nat.eqb (P.host_profile (declaration_signature d)) (profile_identity profile) &&
  Nat.eqb (declaration_host_signature d) (signature_identity profile) &&
  Nat.eqb (declaration_host_codec d) (codec_identity profile) &&
  H.equalb H.codec_identity_eq_dec
    (C.descriptor_codec (entry_descriptor entry))
    (H.provider_contract (compiled_provider profile)) &&
  C.carrier_kinds_match (source_binding src profile d direction entry) &&
  scalar_supportedb entry.

Definition source_selection src profile id direction :=
  match select_declaration src id with
  | None => None
  | Some d =>
      match select_entry profile (P.host_sort (declaration_signature d)) with
      | None => None
      | Some entry =>
          if selection_check src profile d direction entry then Some (d, entry) else None
      end
  end.

Definition expected_binding src profile id direction :=
  option_map (fun selected => source_binding src profile (fst selected) direction
    (snd selected)) (source_selection src profile id direction).

Theorem selected_source_has_complete_evidence : forall src profile id direction d entry,
  source_selection src profile id direction = Some (d, entry) ->
  select_declaration src id = Some d /\
  select_entry profile (P.host_sort (declaration_signature d)) = Some entry /\
  selection_check src profile d direction entry = true.
Proof.
  intros src profile id direction d entry Found. unfold source_selection in Found.
  destruct (select_declaration src id) as [selected|] eqn:Decl; try discriminate.
  destruct (select_entry profile (P.host_sort (declaration_signature selected)))
    as [chosen|] eqn:Entry; try discriminate.
  destruct (selection_check src profile selected direction chosen) eqn:Checks;
    try discriminate.
  inversion Found; subst. auto.
Qed.

Theorem selected_full_descriptor_is_unique : forall profile sort entry,
  select_entry profile sort = Some entry ->
  filter (fun e => Nat.eqb (entry_sort e) sort) (scalar_entries profile) = [entry].
Proof. intros. now apply only_exact. Qed.

Theorem selected_authored_declaration_is_unique : forall src id d,
  select_declaration src id = Some d ->
  filter (fun d => Nat.eqb (declaration_id d) id) (source_declarations src) = [d].
Proof. intros. now apply only_exact. Qed.

Section ImmutableInstallation.
Variable Allocation : Type.
Variable allocation_eq_dec : forall x y : Allocation, {x = y} + {x <> y}.
Variable image_at : Allocation -> Image.

Definition checked_binding src compiled installed supplied observed id direction :=
  if allocation_eq_dec supplied installed then
    if profile_eq_dec observed compiled then
      if header_eq_dec (image_header (image_at supplied)) (expected_header src compiled) then
        match source_selection src compiled id direction with
        | None => None
        | Some (d, entry) =>
            match select_relation (image_at supplied) id direction with
            | None => None
            | Some actual =>
                if relation_eq_dec actual (expected_relation src compiled d direction entry)
                then Some (source_binding src compiled d direction entry) else None
            end
        end
      else None
    else None
  else None.

Theorem constructed_binding_has_exact_sources :
  forall src compiled installed supplied observed id direction result,
  checked_binding src compiled installed supplied observed id direction = Some result ->
  supplied = installed /\ observed = compiled /\
  image_header (image_at supplied) = expected_header src compiled /\
  exists d entry,
    source_selection src compiled id direction = Some (d, entry) /\
    select_relation (image_at supplied) id direction =
      Some (expected_relation src compiled d direction entry) /\
    result = source_binding src compiled d direction entry.
Proof.
  intros src compiled installed supplied observed id direction result Made.
  unfold checked_binding in Made.
  destruct (allocation_eq_dec supplied installed) as [Same|Different]; try discriminate.
  destruct (profile_eq_dec observed compiled) as [Profile|Other]; try discriminate.
  destruct (header_eq_dec (image_header (image_at supplied)) (expected_header src compiled))
    as [HeaderEq|WrongHeader]; try discriminate.
  destruct (source_selection src compiled id direction) as [[d entry]|] eqn:Selected;
    try discriminate.
  destruct (select_relation (image_at supplied) id direction) as [actual|] eqn:Relation;
    try discriminate.
  destruct (relation_eq_dec actual (expected_relation src compiled d direction entry))
    as [Exact|Wrong]; try discriminate.
  inversion Made; subst result. split; [exact Same|]. split; [exact Profile|].
  split; [exact HeaderEq|]. exists d, entry. split; [reflexivity|].
  split; [now rewrite <- Exact|reflexivity].
Qed.

Theorem constructed_binding_is_expected :
  forall src compiled installed supplied observed id direction result,
  checked_binding src compiled installed supplied observed id direction = Some result ->
  expected_binding src compiled id direction = Some result.
Proof.
  intros src compiled installed supplied observed id direction result Made.
  apply constructed_binding_has_exact_sources in Made as [_ [_ [_ [d [entry [Selected [_ Eq]]]]]]].
  unfold expected_binding. rewrite Selected. cbn. now rewrite Eq.
Qed.

Theorem exact_allocation_retains_complete_image :
  forall src compiled installed supplied observed id direction result,
  checked_binding src compiled installed supplied observed id direction = Some result ->
  image_at supplied = image_at installed.
Proof.
  intros src compiled installed supplied observed id direction result Made.
  apply constructed_binding_has_exact_sources in Made as [Same _]. now rewrite Same.
Qed.

Theorem foreign_allocation_refuses :
  forall src compiled installed supplied observed id direction,
  supplied <> installed ->
  checked_binding src compiled installed supplied observed id direction = None.
Proof.
  intros. unfold checked_binding. destruct (allocation_eq_dec supplied installed);
    [contradiction|reflexivity].
Qed.

Theorem changed_image_metadata_refuses :
  forall src compiled installed supplied observed id direction,
  image_at supplied <> image_at installed ->
  checked_binding src compiled installed supplied observed id direction = None.
Proof.
  intros src compiled installed supplied observed id direction Different.
  apply foreign_allocation_refuses. intros Same. apply Different. now rewrite Same.
Qed.

Theorem equal_execution_fingerprint_does_not_admit_changed_metadata :
  forall src compiled installed supplied observed id direction,
  header_execution (image_header (image_at supplied)) =
    header_execution (image_header (image_at installed)) ->
  image_at supplied <> image_at installed ->
  checked_binding src compiled installed supplied observed id direction = None.
Proof. intros. now apply changed_image_metadata_refuses. Qed.

Theorem changed_full_provider_profile_refuses :
  forall src compiled installed supplied observed id direction,
  observed <> compiled ->
  checked_binding src compiled installed supplied observed id direction = None.
Proof.
  intros. unfold checked_binding. destruct (allocation_eq_dec supplied installed);
    [|reflexivity]. destruct (profile_eq_dec observed compiled); [contradiction|reflexivity].
Qed.

Theorem construction_is_complete_for_exact_selection :
  forall src compiled installed id direction d entry,
  image_header (image_at installed) = expected_header src compiled ->
  source_selection src compiled id direction = Some (d, entry) ->
  select_relation (image_at installed) id direction =
    Some (expected_relation src compiled d direction entry) ->
  checked_binding src compiled installed installed compiled id direction =
    Some (source_binding src compiled d direction entry).
Proof.
  intros src compiled installed id direction d entry HeaderEq Selected Relation.
  unfold checked_binding. destruct (allocation_eq_dec installed installed); [|contradiction].
  destruct (profile_eq_dec compiled compiled); [|contradiction].
  rewrite HeaderEq. destruct (header_eq_dec (expected_header src compiled)
    (expected_header src compiled)); [|contradiction].
  rewrite Selected, Relation. destruct (relation_eq_dec
    (expected_relation src compiled d direction entry)
    (expected_relation src compiled d direction entry)); [reflexivity|contradiction].
Qed.

Theorem constructed_binding_refines_existing_transport :
  forall in_domain src compiled installed supplied observed id direction result input output,
  checked_binding src compiled installed supplied observed id direction = Some result ->
  C.transport in_domain result result input = Some output ->
  expected_binding src compiled id direction = Some result /\
  C.native_endpoint input = C.input_endpoint result /\
  C.native_endpoint output = C.output_endpoint result /\
  C.native_body output = C.native_body input.
Proof.
  intros in_domain src compiled installed supplied observed id direction result input output Made Run.
  split; [eapply constructed_binding_is_expected; exact Made|].
  pose proof (C.transport_has_exact_endpoints in_domain _ _ _ _ Run) as [Input Output].
  split; [exact Input|]. split; [exact Output|].
  eapply C.transport_preserves_literal_payload; exact Run.
Qed.

Variable Installation : Type.
Variable source_at : Installation -> Source.
Variable allocation_at : Installation -> Allocation.

Record RetainedBinding := retained_binding {
  retained_image : Allocation;
  retained_value : C.Binding
}.

Definition checked_installed_binding compiled owner supplied observed id direction :=
  option_map (retained_binding (allocation_at owner))
    (checked_binding (source_at owner) compiled (allocation_at owner) supplied observed id direction).

Theorem installed_construction_retains_exact_sources :
  forall compiled owner supplied observed id direction result,
  checked_installed_binding compiled owner supplied observed id direction = Some result ->
  retained_image result = allocation_at owner /\
  expected_binding (source_at owner) compiled id direction = Some (retained_value result) /\
  supplied = allocation_at owner /\ observed = compiled /\
  image_at supplied = image_at (retained_image result).
Proof.
  intros compiled owner supplied observed id direction result Made.
  unfold checked_installed_binding in Made.
  destruct (checked_binding (source_at owner) compiled (allocation_at owner) supplied observed id direction)
    as [value|] eqn:Checked; cbn in Made; try discriminate.
  inversion Made; subst result. cbn.
  pose proof (constructed_binding_has_exact_sources _ _ _ _ _ _ _ _ Checked)
    as [Same [Profile _]].
  split; [reflexivity|]. split.
  - eapply constructed_binding_is_expected; exact Checked.
  - split; [exact Same|]. split; [exact Profile|]. now rewrite Same.
Qed.

End ImmutableInstallation.

Definition carrier_guest_rights := [Match; Construct].

Section AuthorityBoundary.
Variable Seal : Type.
Variable seal_eq_dec : forall x y : Seal, {x = y} + {x <> y}.
Variable bridge_right : nat.

Definition carrier_authorized guest_entry guest_handle host_binding host_handle : Prop :=
  InstalledLanguageAuthority.authorize_all guest_entry guest_handle carrier_guest_rights /\
  H.binding_authorizedb Seal seal_eq_dec host_binding host_handle [bridge_right] = true.

Theorem carrier_use_requires_match_construct_and_bridge :
  forall guest_entry guest_handle host_binding host_handle,
  carrier_authorized guest_entry guest_handle host_binding host_handle ->
  In Match (InstalledLanguageAuthority.handle_rights guest_handle) /\
  In Construct (InstalledLanguageAuthority.handle_rights guest_handle) /\
  H.binding_authorizedb Seal seal_eq_dec host_binding host_handle [bridge_right] = true.
Proof.
  intros guest_entry guest_handle host_binding host_handle [Guest Host].
  destruct Guest as [Valid Rights]. split; [apply Rights; now left|].
  split; [apply Rights; right; now left|exact Host].
Qed.

Theorem metadata_result_does_not_replace_guest_authority :
  forall (metadata_result : option C.Binding) guest_entry guest_handle host_binding host_handle,
  (exists result, metadata_result = Some result) ->
  ~ InstalledLanguageAuthority.authorize_all guest_entry guest_handle carrier_guest_rights ->
  ~ carrier_authorized guest_entry guest_handle host_binding host_handle.
Proof. intros metadata_result ge gh hb hh _ Refused [Allowed _]. contradiction. Qed.

Theorem metadata_result_does_not_replace_host_authority :
  forall (metadata_result : option C.Binding) guest_entry guest_handle host_binding host_handle,
  (exists result, metadata_result = Some result) ->
  H.binding_authorizedb Seal seal_eq_dec host_binding host_handle [bridge_right] = false ->
  ~ carrier_authorized guest_entry guest_handle host_binding host_handle.
Proof. intros metadata_result ge gh hb hh _ Refused [_ Allowed]. congruence. Qed.

End AuthorityBoundary.
End CarrierProjectionBinding.
