(** * Typed, selected guest-host projection relations

    This is a category-parametric boundary model for the projection DDL.  A
    projection declaration contributes directional rules to the same rule-image
    selection mechanism used by ordinary transitions.  Selection is explicit:
    dormant projection rules cannot become ordinary guest rewrites, and asking
    for one direction cannot execute its converse.  The model represents a
    rule's structural matcher by equality of admitted endpoint terms; the Rust
    implementation must separately establish that its full matcher refines
    this relation and preserves every source occurrence.

    Bidirectional source rows expand to two directional rules.  This proves
    relational reversal, not unique invertibility: a unique-value round trip
    additionally needs both functional and injective evidence.  The lemmas
    state those obligations explicitly rather than treating a pair of arrows
    as an unconditional isomorphism.
*)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.

Module TypedProjectionRelation.

Inductive Endpoint := Guest (owner sort : nat) | Host (profile sort : nat).

Record Term := term {
  endpoint : Endpoint;
  payload : nat
}.

Inductive Direction := GuestToHost | HostToGuest.

Inductive Selector := Ordinary (guest_sort : nat)
                    | Projection (projection_id : nat) (direction : Direction).

Record Row := row {
  row_selector : Selector;
  row_origin : nat;
  row_input : Term;
  row_output : Term
}.

Record Signature := signature {
  guest_owner : nat;
  guest_sort : nat;
  host_profile : nat;
  host_sort : nat
}.

Definition direction_typed (sig : Signature) (dir : Direction)
           (input output : Term) : Prop :=
  match dir with
  | GuestToHost => endpoint input = Guest (guest_owner sig) (guest_sort sig) /\
                   endpoint output = Host (host_profile sig) (host_sort sig)
  | HostToGuest => endpoint input = Host (host_profile sig) (host_sort sig) /\
                   endpoint output = Guest (guest_owner sig) (guest_sort sig)
  end.

Definition selected (selector : Selector) (image : list Row) : list Row :=
  filter (fun rule =>
    match selector, row_selector rule with
    | Ordinary lhs_sort, Ordinary rhs_sort => Nat.eqb lhs_sort rhs_sort
    | Projection lhs_id left_dir, Projection rhs_id right_dir =>
        Nat.eqb lhs_id rhs_id &&
        match left_dir, right_dir with
        | GuestToHost, GuestToHost | HostToGuest, HostToGuest => true
        | _, _ => false
        end
    | _, _ => false
    end) image.

Definition applies (selector : Selector) (image : list Row)
           (input output : Term) (origin : nat) : Prop :=
  exists rule, In rule (selected selector image) /\
               row_input rule = input /\ row_output rule = output /\
               row_origin rule = origin.

Lemma selected_source_correspondence : forall selector image rule,
  In rule (selected selector image) <->
  In rule image /\ row_selector rule = selector.
Proof.
  intros selector image rule; unfold selected.
  rewrite filter_In. split.
  - intros [Member Eq]. split; [assumption|].
    destruct selector as [s|p d], (row_selector rule) as [s'|p' d'];
      simpl in Eq; try discriminate.
    + apply Nat.eqb_eq in Eq. now subst.
    + apply andb_true_iff in Eq as [P D].
      apply Nat.eqb_eq in P. subst p'.
      destruct d, d'; simpl in D; try discriminate; reflexivity.
  - intros [Member Eq]; split; [assumption|].
    rewrite Eq. destruct selector as [s|p d]; simpl.
    + apply Nat.eqb_refl.
    + rewrite Nat.eqb_refl. now destruct d.
Qed.

(** A compiler may keep independently authored projection groups in one flat
    image. Concatenation neither drops source occurrences nor changes their
    order within a selected relation. This is the layout obligation for the
    shared set-automaton input, not a permission to truncate its candidates. *)
Lemma selected_group_append : forall selector first second,
  selected selector (first ++ second) =
  selected selector first ++ selected selector second.
Proof.
  intros selector first second. unfold selected. now rewrite filter_app.
Qed.

Lemma selected_group_origins_append : forall selector first second,
  map row_origin (selected selector (first ++ second)) =
  map row_origin (selected selector first) ++
  map row_origin (selected selector second).
Proof.
  intros selector first second.
  rewrite selected_group_append. now rewrite map_app.
Qed.

Lemma absent_selector_has_no_candidates : forall selector image,
  (forall rule, In rule image -> row_selector rule <> selector) ->
  selected selector image = [].
Proof.
  intros selector image Absent.
  destruct (selected selector image) as [|rule rest] eqn:Selected;
    [reflexivity|].
  exfalso.
  assert (Member : In rule (selected selector image)).
  { rewrite Selected. now left. }
  apply selected_source_correspondence in Member as [Source Equal].
  exact (Absent rule Source Equal).
Qed.

Lemma ordinary_projection_separation : forall image sort projection dir input output origin,
  applies (Ordinary sort) image input output origin ->
  ~ (exists rule, In rule (selected (Projection projection dir) image) /\
                  row_origin rule = origin /\ row_selector rule = Ordinary sort).
Proof.
  intros image sort projection dir input output origin _ [rule [Selected [_ Wrong]]].
  apply selected_source_correspondence in Selected as [_ Eq].
  rewrite Wrong in Eq. discriminate.
Qed.

Lemma projection_direction_separation : forall image id input output origin,
  applies (Projection id GuestToHost) image input output origin ->
  forall rule, In rule (selected (Projection id HostToGuest) image) ->
               row_selector rule <> Projection id GuestToHost.
Proof.
  intros image id input output origin _ rule Selected.
  apply selected_source_correspondence in Selected as [_ Eq].
  now rewrite Eq.
Qed.

(** A separately added projection relation cannot change the candidate set
    selected for an ordinary guest rewrite.  This is stronger than checking a
    single projection row: it covers any finite projection image extension. *)
Definition only_projection_rows (rows : list Row) : Prop :=
  forall rule, In rule rows ->
    exists id direction, row_selector rule = Projection id direction.

Lemma ordinary_selection_conservative : forall image extension sort,
  only_projection_rows extension ->
  selected (Ordinary sort) (image ++ extension) = selected (Ordinary sort) image.
Proof.
  intros image extension sort Only.
  unfold selected. rewrite filter_app.
  assert (Empty : filter (fun rule : Row =>
      match row_selector rule with
      | Ordinary rhs_sort => Nat.eqb sort rhs_sort
      | Projection _ _ => false
      end) extension = []).
  { revert Only. induction extension as [|rule rest IH]; intros Only; simpl.
    - reflexivity.
    - destruct (Only rule (or_introl eq_refl)) as [id [direction Eq]].
      rewrite Eq. apply IH. intros candidate Member.
      apply Only. now right. }
  now rewrite Empty, app_nil_r.
Qed.

(** The executable image retains ordinary programs as a dense prefix and
    appends directional projection programs. A nested ordinary-transition
    premise is restricted to that prefix, even though the matcher was restored
    from the complete positional automaton. Thus its candidate set is exactly
    the old guest relation, independently of the projection rows' patterns. *)
Lemma ordinary_program_prefix : forall (ordinary projections : list Row),
  firstn (length ordinary) (ordinary ++ projections) = ordinary.
Proof.
  intros ordinary projections.
  rewrite firstn_app, firstn_all, Nat.sub_diag.
  simpl. now rewrite app_nil_r.
Qed.

Lemma bounded_ordinary_selection_exact : forall ordinary projections sort,
  selected (Ordinary sort)
    (firstn (length ordinary) (ordinary ++ projections)) =
  selected (Ordinary sort) ordinary.
Proof.
  intros ordinary projections sort.
  now rewrite ordinary_program_prefix.
Qed.

Definition typed_image (id : nat) (sig : Signature) (image : list Row) : Prop :=
  forall rule dir, In rule image ->
    row_selector rule = Projection id dir ->
    direction_typed sig dir (row_input rule) (row_output rule).

Lemma selected_result_typed : forall id dir sig image input output origin,
  typed_image id sig image ->
  applies (Projection id dir) image input output origin ->
  direction_typed sig dir input output.
Proof.
  intros id dir sig image input output origin Typed
         [rule [Selected [Input [Output _]]]].
  apply selected_source_correspondence in Selected as [Member Selector].
  specialize (Typed rule dir Member Selector).
  now rewrite <- Input, <- Output.
Qed.

Definition forward_row (id origin : nat) (guest host : Term) : Row :=
  row (Projection id GuestToHost) origin guest host.
Definition reverse_row (id origin : nat) (guest host : Term) : Row :=
  row (Projection id HostToGuest) origin host guest.

Inductive SurfaceArrow := ForwardArrow | BackwardArrow | BothArrows.

(** The compiler stores only directed rules.  The surface arrow changes which
    endpoint is the input; it does not introduce a second execution engine. *)
Definition lower_surface_row (id origin : nat) (guest host : Term)
           (arrow : SurfaceArrow) : list Row :=
  match arrow with
  | ForwardArrow => [forward_row id origin guest host]
  | BackwardArrow => [reverse_row id origin guest host]
  | BothArrows => [forward_row id origin guest host;
                   reverse_row id origin guest host]
  end.

Lemma backward_is_directed_host_input : forall id origin guest host,
  lower_surface_row id origin guest host BackwardArrow =
  [row (Projection id HostToGuest) origin host guest].
Proof. reflexivity. Qed.

Lemma both_are_two_directed_rules : forall id origin guest host,
  lower_surface_row id origin guest host BothArrows =
  lower_surface_row id origin guest host ForwardArrow ++
  lower_surface_row id origin guest host BackwardArrow.
Proof. reflexivity. Qed.

Definition expand_bidirectional (id : nat)
           (pairs : list (nat * Term * Term)) : list Row :=
  flat_map (fun '(origin, guest, host) =>
              lower_surface_row id origin guest host BothArrows) pairs.

Lemma bidirectional_forward_source : forall id pairs origin guest host,
  In (origin, guest, host) pairs ->
  applies (Projection id GuestToHost) (expand_bidirectional id pairs)
          guest host origin.
Proof.
  intros id pairs origin guest host Member.
  unfold applies, expand_bidirectional.
  exists (forward_row id origin guest host).
  split.
  - apply selected_source_correspondence. split; [|reflexivity].
    apply in_flat_map. exists (origin, guest, host). split; [assumption|].
    simpl. now left.
  - repeat split; reflexivity.
Qed.

Lemma bidirectional_reverse_source : forall id pairs origin guest host,
  In (origin, guest, host) pairs ->
  applies (Projection id HostToGuest) (expand_bidirectional id pairs)
          host guest origin.
Proof.
  intros id pairs origin guest host Member.
  unfold applies, expand_bidirectional.
  exists (reverse_row id origin guest host).
  split.
  - apply selected_source_correspondence. split; [|reflexivity].
    apply in_flat_map. exists (origin, guest, host). split; [assumption|].
    simpl. now right; left.
  - repeat split; reflexivity.
Qed.

Lemma bidirectional_forward_complete : forall id pairs origin guest host,
  applies (Projection id GuestToHost) (expand_bidirectional id pairs)
          guest host origin -> In (origin, guest, host) pairs.
Proof.
  intros id pairs origin guest host [rule [Selected [Input [Output Origin]]]].
  apply selected_source_correspondence in Selected as [Member Selector].
  unfold expand_bidirectional in Member.
  apply in_flat_map in Member as [source [Pair Row]].
  destruct source as [[source_origin source_guest] source_host].
  simpl in Row. destruct Row as [Forward|[Reverse|[]]].
  - subst rule. simpl in *. now subst.
  - subst rule. simpl in Selector. discriminate.
Qed.

Lemma bidirectional_reverse_complete : forall id pairs origin guest host,
  applies (Projection id HostToGuest) (expand_bidirectional id pairs)
          host guest origin -> In (origin, guest, host) pairs.
Proof.
  intros id pairs origin guest host [rule [Selected [Input [Output Origin]]]].
  apply selected_source_correspondence in Selected as [Member Selector].
  unfold expand_bidirectional in Member.
  apply in_flat_map in Member as [source [Pair Row]].
  destruct source as [[source_origin source_guest] source_host].
  simpl in Row. destruct Row as [Forward|[Reverse|[]]].
  - subst rule. simpl in Selector. discriminate.
  - subst rule. simpl in *. now subst.
Qed.

Definition functional_forward (pairs : list (nat * Term * Term)) : Prop :=
  forall o1 o2 g h1 h2, In (o1, g, h1) pairs -> In (o2, g, h2) pairs -> h1 = h2.

Definition functional_reverse (pairs : list (nat * Term * Term)) : Prop :=
  forall o1 o2 g1 g2 h, In (o1, g1, h) pairs -> In (o2, g2, h) pairs -> g1 = g2.

Lemma checked_round_trip_guest : forall id pairs o guest host returned o',
  functional_reverse pairs ->
  applies (Projection id GuestToHost) (expand_bidirectional id pairs)
          guest host o ->
  applies (Projection id HostToGuest) (expand_bidirectional id pairs)
          host returned o' -> returned = guest.
Proof.
  intros id pairs o guest host returned o' Reverse Forward Backward.
  apply bidirectional_forward_complete in Forward.
  apply bidirectional_reverse_complete in Backward.
  eapply Reverse; eassumption.
Qed.

Lemma checked_round_trip_host : forall id pairs o guest host returned o',
  functional_forward pairs ->
  applies (Projection id HostToGuest) (expand_bidirectional id pairs)
          host guest o ->
  applies (Projection id GuestToHost) (expand_bidirectional id pairs)
          guest returned o' -> returned = host.
Proof.
  intros id pairs o guest host returned o' Forward Backward Again.
  apply bidirectional_reverse_complete in Backward.
  apply bidirectional_forward_complete in Again.
  eapply Forward; eassumption.
Qed.

Definition compose_via_host (first second : list Row) (first_id second_id : nat)
           (guest1 guest2 : Term) : Prop :=
  exists host first_origin second_origin,
    applies (Projection first_id GuestToHost) first guest1 host first_origin /\
    applies (Projection second_id HostToGuest) second host guest2 second_origin.

Lemma composition_requires_both_legs : forall first second first_id second_id guest1 guest2,
  compose_via_host first second first_id second_id guest1 guest2 ->
  exists host first_origin second_origin,
    applies (Projection first_id GuestToHost) first guest1 host first_origin /\
    applies (Projection second_id HostToGuest) second host guest2 second_origin.
Proof. intros; exact H. Qed.

(** A source declaration may request a host endpoint, but cannot populate the
    trusted host registry.  The signature and codec identifiers below model
    already checked commitments, not user-chosen display names or a claim that
    natural-number equality proves cryptographic collision resistance.  A
    successful binding must be unique: source order must not elect one of two
    registered profiles that satisfy the same request. *)
Record HostProfile := registered_host_profile {
  host_signature_id : nat;
  host_codec_id : nat;
  host_category_ids : list nat
}.

Record HostRequest := host_request {
  requested_signature : nat;
  requested_codec : nat;
  requested_category : nat
}.

Definition host_request_matches (request : HostRequest)
           (profile : HostProfile) : bool :=
  Nat.eqb (requested_signature request) (host_signature_id profile) &&
  Nat.eqb (requested_codec request) (host_codec_id profile) &&
  existsb (Nat.eqb (requested_category request))
          (host_category_ids profile).

Definition bind_registered_host (registry : list HostProfile)
           (request : HostRequest) : option HostProfile :=
  match filter (host_request_matches request) registry with
  | [profile] => Some profile
  | _ => None
  end.

Lemma bound_host_is_registered : forall registry request profile,
  bind_registered_host registry request = Some profile -> In profile registry.
Proof.
  intros registry request profile Bound.
  unfold bind_registered_host in Bound.
  destruct (filter (host_request_matches request) registry) as
    [|candidate remainder] eqn:Filtered; try discriminate.
  destruct remainder; try discriminate.
  inversion Bound; subst candidate.
  assert (Member : In profile
    (filter (host_request_matches request) registry)).
  { rewrite Filtered. now left. }
  apply filter_In in Member.
  exact (proj1 Member).
Qed.

Lemma bound_host_has_exact_commitments : forall registry request profile,
  bind_registered_host registry request = Some profile ->
  requested_signature request = host_signature_id profile /\
  requested_codec request = host_codec_id profile /\
  In (requested_category request) (host_category_ids profile).
Proof.
  intros registry request profile Bound.
  unfold bind_registered_host in Bound.
  destruct (filter (host_request_matches request) registry) as
    [|candidate remainder] eqn:Filtered; try discriminate.
  destruct remainder; try discriminate.
  inversion Bound; subst candidate.
  assert (Member : In profile
    (filter (host_request_matches request) registry)).
  { rewrite Filtered. now left. }
  apply filter_In in Member.
  destruct Member as [_ Matches].
  unfold host_request_matches in Matches.
  repeat rewrite andb_true_iff in Matches.
  destruct Matches as [[Signature Codec] Category].
  apply Nat.eqb_eq in Signature.
  apply Nat.eqb_eq in Codec.
  apply existsb_exists in Category as [category [Member Equal]].
  apply Nat.eqb_eq in Equal. subst category.
  now repeat split.
Qed.

Lemma duplicate_matching_host_is_refused : forall registry request profile,
  host_request_matches request profile = true ->
  bind_registered_host (profile :: profile :: registry) request = None.
Proof.
  intros registry request profile Matches.
  unfold bind_registered_host. cbn [filter].
  rewrite Matches.
  destruct (filter (host_request_matches request) registry); reflexivity.
Qed.

(** A where guard chooses from already checked guest-to-host Boolean relations.
    The carrier flag records only whether the old direct-native route is
    available; it cannot override an authored relation.  Admission, rights,
    exhaustive normalization, and host-profile validity are independent
    premises checked before the resulting route may publish evidence. *)
Inductive GuardProjectionBody := GuardRules | GuardCarrier.

Record GuardProjection := guard_projection {
  guard_projection_id : nat;
  guard_projection_body : GuardProjectionBody
}.

Inductive GuardBooleanRoute :=
| UseGuardRules (projection_id : nat)
| UseGuardCarrier (projection_id : nat)
| UseLegacyNative
| RefuseMissingRelation
| RefuseAmbiguousRelation.

Definition choose_guard_boolean_route (candidates : list GuardProjection)
           (legacy_native_exact : bool) : GuardBooleanRoute :=
  match candidates with
  | [] => if legacy_native_exact then UseLegacyNative else RefuseMissingRelation
  | [candidate] =>
      match guard_projection_body candidate with
      | GuardRules => UseGuardRules (guard_projection_id candidate)
      | GuardCarrier => UseGuardCarrier (guard_projection_id candidate)
      end
  | _ :: _ :: _ => RefuseAmbiguousRelation
  end.

Theorem authored_rules_precede_legacy_native : forall id native_exact,
  choose_guard_boolean_route [guard_projection id GuardRules] native_exact =
  UseGuardRules id.
Proof. reflexivity. Qed.

Theorem authored_carrier_precedes_legacy_native : forall id native_exact,
  choose_guard_boolean_route [guard_projection id GuardCarrier] native_exact =
  UseGuardCarrier id.
Proof. reflexivity. Qed.

Theorem legacy_native_is_used_only_without_an_authored_relation :
  forall candidates native_exact,
    choose_guard_boolean_route candidates native_exact = UseLegacyNative ->
    candidates = [] /\ native_exact = true.
Proof.
  intros candidates native_exact Selected.
  destruct candidates as [|first [|second rest]]; simpl in Selected;
    try discriminate.
  - destruct native_exact; [now split|discriminate].
  - destruct first as [id [|]]; discriminate.
Qed.

Theorem overlapping_authored_relations_never_fall_back :
  forall first second rest native_exact,
    choose_guard_boolean_route (first :: second :: rest) native_exact =
    RefuseAmbiguousRelation.
Proof. reflexivity. Qed.

Print Assumptions authored_rules_precede_legacy_native.
Print Assumptions authored_carrier_precedes_legacy_native.
Print Assumptions legacy_native_is_used_only_without_an_authored_relation.
Print Assumptions overlapping_authored_relations_never_fall_back.

End TypedProjectionRelation.

(** The generated DDL grammar admits a remainder only as the final direct
    element of a collection: `{...rest}` or `{term, ..., ...rest}`.  The
    standalone author's iterative parser carries the term-frame context in
    each pending job, then checks the completed collection.  This model is
    deliberately about that control invariant, not about the structural
    matcher or the meaning of a remainder after elaboration. *)
Module ProjectionRemainderSurface.

Inductive TermFrame := Root | AbstractionBody | SubstitutionLeft
                    | SubstitutionRight | ConstructorArgument | CollectionElement.

Definition remainder_allowed (frame : TermFrame) : bool :=
  match frame with CollectionElement => true | _ => false end.

Lemma only_collection_elements_admit_remainders : forall frame,
  remainder_allowed frame = true -> frame = CollectionElement.
Proof.
  intros frame Allowed. destruct frame; simpl in Allowed;
    try discriminate; reflexivity.
Qed.

Lemma collection_elements_admit_remainders :
  remainder_allowed CollectionElement = true.
Proof. reflexivity. Qed.

Inductive DirectElement := OrdinaryElement | RemainderElement.

(** This is the parser's closing check after it has admitted direct elements
    in CollectionElement frames.  Seeing a remainder while there is any later
    element refuses the collection, irrespective of that later element's kind. *)
Fixpoint close_collection (elements : list DirectElement) : bool :=
  match elements with
  | [] => true
  | OrdinaryElement :: tail => close_collection tail
  | [RemainderElement] => true
  | RemainderElement :: _ :: _ => false
  end.

(** The corresponding generated grammar shape: ordinary direct elements may
    precede one final remainder; there is no constructor that can put a
    remainder before another element or outside a collection. *)
Inductive CollectionGrammar : list DirectElement -> Prop :=
| CollectionEmpty : CollectionGrammar []
| CollectionOrdinary : forall tail,
    CollectionGrammar tail -> CollectionGrammar (OrdinaryElement :: tail)
| CollectionFinalRemainder : CollectionGrammar [RemainderElement].

Theorem collection_close_exactly_matches_grammar : forall elements,
  close_collection elements = true <-> CollectionGrammar elements.
Proof.
  intro elements. split.
  - induction elements as [|head tail IH]; intro Closed.
    + constructor.
    + destruct head.
      * apply CollectionOrdinary. apply IH. exact Closed.
      * destruct tail as [|later rest].
        -- constructor.
        -- discriminate Closed.
  - intro Grammar. induction Grammar; simpl; try reflexivity.
    exact IHGrammar.
Qed.

End ProjectionRemainderSurface.

(** Native byte and floating-point projection atoms use distinct typed wire
    constructors.  The generated lexer has already produced bytes and a
    canonical Float value before this boundary; this model covers the
    structural transport and admission of those values, not decimal parsing
    or IEEE-754 canonicalization.  The Rust differential/property tests carry
    those latter obligations.  [finite_float_bits] is the checked admission
    predicate for a Float payload; it is deliberately not silently assumed of
    every possible 64-bit pattern. *)
From Stdlib Require Import NArith.NArith.

Module ProjectionNativeScalarWire.

Open Scope N_scope.

Inductive Scalar := ByteSequence (value : list N) | FiniteFloat (bits : N).
Inductive Wire := BytesNode (value : list N) | FloatNode (bits : N).

Definition byte_in_range (byte : N) : bool := byte <? 256.

Section Transport.
Variable finite_float_bits : N -> bool.

Definition encode (scalar : Scalar) : Wire :=
  match scalar with
  | ByteSequence bytes => BytesNode bytes
  | FiniteFloat bits => FloatNode bits
  end.

Definition decode (wire : Wire) : option Scalar :=
  match wire with
  | BytesNode bytes =>
      if forallb byte_in_range bytes then Some (ByteSequence bytes) else None
  | FloatNode bits =>
      if finite_float_bits bits then Some (FiniteFloat bits) else None
  end.

Theorem admitted_bytes_round_trip : forall bytes,
  forallb byte_in_range bytes = true ->
  decode (encode (ByteSequence bytes)) = Some (ByteSequence bytes).
Proof. intros bytes Valid. cbn [encode decode]. now rewrite Valid. Qed.

Theorem admitted_float_round_trip : forall bits,
  finite_float_bits bits = true ->
  decode (encode (FiniteFloat bits)) = Some (FiniteFloat bits).
Proof. intros bits Valid. cbn [encode decode]. now rewrite Valid. Qed.

Theorem accepted_wire_is_reconstructible : forall wire scalar,
  decode wire = Some scalar -> encode scalar = wire.
Proof.
  intros [bytes|bits] scalar Accepted; cbn [decode] in Accepted.
  - destruct (forallb byte_in_range bytes); inversion Accepted; reflexivity.
  - destruct (finite_float_bits bits); inversion Accepted; reflexivity.
Qed.

Theorem byte_and_float_tags_are_disjoint : forall bytes bits,
  encode (ByteSequence bytes) <> encode (FiniteFloat bits).
Proof. intros bytes bits Wrong. discriminate Wrong. Qed.

End Transport.
End ProjectionNativeScalarWire.

(** A where-query may use an endpoint pair only when it determines exactly
    one installed, directed projection.  Results are consumed as a complete
    occurrence roster; an unknown or conflicting candidate is sticky.  This
    abstracts source-coordinate and host-profile checks, which are separately
    modeled above and by HostProfileLifecycle. *)
Module ProjectedWhereConsensus.

(** [None] is a wildcard/non-constructor entry root: it remains a possible
    candidate rather than being silently ignored.  The full automaton still
    decides applicability after this conservative action dispatch. *)
Definition entry_may_match (root : option nat) (input_head : nat) : bool :=
  match root with
  | None => true
  | Some constructor => Nat.eqb constructor input_head
  end.

Definition entry_actually_matches (root : option nat) (input_head : nat) : Prop :=
  match root with
  | None => True
  | Some constructor => constructor = input_head
  end.

Lemma actual_entry_match_is_never_pruned : forall root input_head,
  entry_actually_matches root input_head -> entry_may_match root input_head = true.
Proof.
  intros [constructor|] input_head Match; cbn; [apply Nat.eqb_eq; exact Match|reflexivity].
Qed.

Theorem no_possible_entry_excludes_every_actual_entry :
  forall roots input_head,
  existsb (fun root => entry_may_match root input_head) roots = false ->
  forall root, In root roots -> ~ entry_actually_matches root input_head.
Proof.
  intros roots input_head NonePossible root Member Actual.
  apply actual_entry_match_is_never_pruned in Actual.
  assert (Possible : existsb (fun candidate => entry_may_match candidate input_head) roots = true).
  { apply existsb_exists. exists root. now split. }
  now rewrite Possible in NonePossible.
Qed.

Record DirectedRelation := directed_relation {
  relation_id : nat;
  guest_sort : nat;
  host_sort : nat
}.

Definition endpoint_candidates (guest host : nat) (relations : list DirectedRelation) :=
  filter (fun relation =>
    Nat.eqb (guest_sort relation) guest && Nat.eqb (host_sort relation) host)
    relations.

Definition unique_endpoint_relation (guest host : nat)
    (relations : list DirectedRelation) : option DirectedRelation :=
  match endpoint_candidates guest host relations with
  | [relation] => Some relation
  | _ => None
  end.

Theorem selected_where_relation_is_unique : forall guest host relations selected,
  unique_endpoint_relation guest host relations = Some selected ->
  endpoint_candidates guest host relations = [selected].
Proof.
  intros guest host relations selected Selection.
  unfold unique_endpoint_relation in Selection.
  destruct (endpoint_candidates guest host relations) as [|first [|second rest]];
    inversion Selection; reflexivity.
Qed.

Inductive Verdict := Accept | Reject | Unknown.

Definition meet_candidate (previous : option Verdict) (current : Verdict)
    : option Verdict :=
  match previous with
  | None => Some current
  | Some earlier =>
      match earlier, current with
      | Accept, Accept => Some Accept
      | Reject, Reject => Some Reject
      | _, _ => Some Unknown
      end
  end.

Fixpoint consume_candidates (previous : option Verdict) (results : list Verdict)
    : option Verdict :=
  match results with
  | [] => previous
  | current :: rest => consume_candidates (meet_candidate previous current) rest
  end.

Theorem unknown_remains_unknown_for_every_later_candidate :
  forall results, consume_candidates (Some Unknown) results = Some Unknown.
Proof.
  induction results as [|current rest IH]; simpl; [reflexivity|].
  destruct current; exact IH.
Qed.

Theorem opposing_candidates_cannot_publish_a_boolean :
  forall rest,
  consume_candidates None (Accept :: Reject :: rest) = Some Unknown /\
  consume_candidates None (Reject :: Accept :: rest) = Some Unknown.
Proof.
  intro rest; simpl; split; apply unknown_remains_unknown_for_every_later_candidate.
Qed.

End ProjectedWhereConsensus.

From Stdlib Require Import Sorting.Permutation.
From RuntimeGrammar Require Import StructuralConstructMatch
  GuardedReplyPublication HostProfileLifecycle.

Module InstalledProjectionAdapter.
Module Projection := TypedProjectionRelation.
Module Hole := StructuralConstructMatch.StructuralConstructMatch.
Module Publication := GuardedReplyPublication.GuardedReplyPublication.
Module Profile := HostProfileLifecycle.HostProfileLifecycle.

Record NamedDeclaration := named_declaration {
  declaration_name : nat;
  declaration_signature : Projection.Signature;
  declaration_program : nat
}.

Definition named_match (owner name : nat) (declaration : NamedDeclaration) : bool :=
  Nat.eqb owner (Projection.guest_owner (declaration_signature declaration)) &&
  Nat.eqb name (declaration_name declaration).

Definition named_candidates (owner name : nat) (declarations : list NamedDeclaration) :=
  filter (named_match owner name) declarations.

Definition select_named (owner name : nat) (declarations : list NamedDeclaration) :=
  match named_candidates owner name declarations with
  | [declaration] => Some declaration
  | _ => None
  end.

Lemma named_selection_exact_roster : forall owner name declarations declaration,
  select_named owner name declarations = Some declaration <->
  named_candidates owner name declarations = [declaration].
Proof.
  intros owner name declarations declaration. unfold select_named.
  destruct (named_candidates owner name declarations) as [|first [|second rest]];
    split; intro H; inversion H; reflexivity.
Qed.

Theorem named_selection_is_owner_local : forall owner name declarations declaration,
  select_named owner name declarations = Some declaration ->
  In declaration declarations /\
  Projection.guest_owner (declaration_signature declaration) = owner /\
  declaration_name declaration = name.
Proof.
  intros owner name declarations declaration Selected.
  apply named_selection_exact_roster in Selected.
  assert (Member : In declaration (named_candidates owner name declarations)).
  { rewrite Selected. now left. }
  apply filter_In in Member as [Member Match].
  unfold named_match in Match. apply andb_true_iff in Match as [Owner Name].
  apply Nat.eqb_eq in Owner. apply Nat.eqb_eq in Name. auto.
Qed.

Theorem missing_name_refuses : forall owner name declarations,
  named_candidates owner name declarations = [] ->
  select_named owner name declarations = None.
Proof. intros owner name declarations Empty. unfold select_named. now rewrite Empty. Qed.

Theorem duplicate_name_refuses : forall owner name declarations first second rest,
  named_candidates owner name declarations = first :: second :: rest ->
  select_named owner name declarations = None.
Proof. intros owner name declarations first second rest Many. unfold select_named. now rewrite Many. Qed.

Theorem unrelated_declarations_preserve_selection : forall owner name declarations extension,
  named_candidates owner name extension = [] ->
  select_named owner name (declarations ++ extension) = select_named owner name declarations.
Proof.
  intros owner name declarations extension Empty.
  unfold select_named, named_candidates in *. rewrite filter_app, Empty, app_nil_r.
  reflexivity.
Qed.

Lemma permutation_singleton : forall (A : Type) (value : A) values,
  Permutation [value] values -> values = [value].
Proof.
  intros A value values Perm.
  pose proof (Permutation_length Perm) as Length.
  assert (Member : In value values).
  { eapply Permutation_in; [exact Perm|now left]. }
  destruct values as [|first [|second rest]]; simpl in Length; try discriminate.
  simpl in Member. destruct Member as [Equal|Impossible]; [now subst|contradiction].
Qed.

Theorem named_selection_roster_permutation : forall owner name before after,
  Permutation before after ->
  select_named owner name before = select_named owner name after.
Proof.
  intros owner name before after Perm.
  assert (Filtered : Permutation (named_candidates owner name before)
                                  (named_candidates owner name after)).
  { unfold named_candidates. induction Perm as
      [|first before after Perm IH|first second rest|before middle after P1 IH1 P2 IH2].
    - constructor.
    - simpl. destruct (named_match owner name first); [constructor|]; exact IH.
    - simpl. destruct (named_match owner name first), (named_match owner name second);
        auto using perm_swap, Permutation_refl.
    - eapply Permutation_trans; eassumption. }
  destruct (select_named owner name before) as [declaration|] eqn:Before.
  - apply named_selection_exact_roster in Before.
    rewrite Before in Filtered. apply permutation_singleton in Filtered.
    symmetry. now apply named_selection_exact_roster.
  - destruct (select_named owner name after) as [declaration|] eqn:After;
      [|reflexivity].
    apply named_selection_exact_roster in After. rewrite After in Filtered.
    apply Permutation_sym, permutation_singleton in Filtered.
    apply named_selection_exact_roster in Filtered. congruence.
Qed.

Fixpoint find_named_index (owner name : nat) (declarations : list NamedDeclaration)
    : option nat :=
  match declarations with
  | [] => None
  | declaration :: rest =>
      if named_match owner name declaration then Some 0
      else option_map S (find_named_index owner name rest)
  end.

Lemma named_index_sound : forall owner name declarations index,
  find_named_index owner name declarations = Some index ->
  exists declaration, nth_error declarations index = Some declaration /\
    named_match owner name declaration = true.
Proof.
  intros owner name declarations. induction declarations as [|declaration rest IH];
    intros index Found; simpl in Found; [discriminate|].
  destruct (named_match owner name declaration) eqn:Match.
  - inversion Found; subst. exists declaration. auto.
  - destruct (find_named_index owner name rest) as [next|] eqn:Next;
      simpl in Found; try discriminate. inversion Found; subst.
    destruct (IH next eq_refl) as [selected [At Matches]].
    exists selected. auto.
Qed.

Theorem named_index_selection_correspondence : forall owner name declarations declaration,
  select_named owner name declarations = Some declaration ->
  exists index, find_named_index owner name declarations = Some index /\
    nth_error declarations index = Some declaration.
Proof.
  intros owner name declarations. induction declarations as [|first rest IH];
    intros declaration Selected.
  - discriminate.
  - apply named_selection_exact_roster in Selected.
    unfold named_candidates in Selected. simpl in Selected.
    simpl. destruct (named_match owner name first) eqn:Match.
    + inversion Selected; subst. exists 0. auto.
    + assert (Tail : select_named owner name rest = Some declaration).
      { apply named_selection_exact_roster. exact Selected. }
      destruct (IH declaration Tail) as [index [Found At]].
      rewrite Found. exists (S index). auto.
Qed.

Definition endpoint_eq_dec : forall x y : Projection.Endpoint, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Section HostAdmission.
Variable Raw : Type.
Variable decode : Raw -> option Projection.Term.

Definition admit_host_input (signature : Projection.Signature) (raw : Raw)
    : option Projection.Term :=
  match decode raw with
  | None => None
  | Some input =>
      if endpoint_eq_dec (Projection.endpoint input)
          (Projection.Host (Projection.host_profile signature) (Projection.host_sort signature))
      then Some input else None
  end.

Theorem admitted_host_input_has_exact_endpoint : forall signature raw input,
  admit_host_input signature raw = Some input ->
  decode raw = Some input /\
  Projection.endpoint input =
    Projection.Host (Projection.host_profile signature) (Projection.host_sort signature).
Proof.
  intros signature raw input Admitted. unfold admit_host_input in Admitted.
  destruct (decode raw) as [decoded|] eqn:Decoded; try discriminate.
  destruct (endpoint_eq_dec _ _) as [Endpoint|Wrong]; try discriminate.
  inversion Admitted; subst. auto.
Qed.

Theorem malformed_host_input_refuses : forall signature raw,
  decode raw = None -> admit_host_input signature raw = None.
Proof. intros signature raw Refused. unfold admit_host_input. now rewrite Refused. Qed.

Theorem wrong_host_endpoint_refuses : forall signature raw input,
  decode raw = Some input ->
  Projection.endpoint input <>
    Projection.Host (Projection.host_profile signature) (Projection.host_sort signature) ->
  admit_host_input signature raw = None.
Proof.
  intros signature raw input Decoded Wrong. unfold admit_host_input. rewrite Decoded.
  destruct (endpoint_eq_dec _ _); [contradiction|reflexivity].
Qed.

End HostAdmission.

Record ReceiptHeader := receipt_header {
  receipt_commitments : list nat;
  receipt_selector : Projection.Selector;
  receipt_input_sort : nat;
  receipt_output_sort : nat;
  receipt_input_key : list nat;
  receipt_output_key : list nat;
  receipt_work : nat
}.

Record OutputReceipt := output_receipt {
  output_header : ReceiptHeader;
  output_rule : nat;
  output_source_occurrence : nat;
  output_evidence : list nat
}.

Record ReceiptContext := receipt_context {
  context_header : ReceiptHeader;
  context_rule_occurrences : list (nat * nat)
}.

Definition direction_eq_dec : forall x y : Projection.Direction, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition selector_eq_dec : forall x y : Projection.Selector, {x = y} + {x <> y}.
Proof. decide equality; try apply direction_eq_dec; apply Nat.eq_dec. Defined.

Definition receipt_header_eq_dec : forall x y : ReceiptHeader, {x = y} + {x <> y}.
Proof.
  decide equality; try apply selector_eq_dec; try apply Nat.eq_dec;
    apply list_eq_dec; apply Nat.eq_dec.
Defined.

Definition occurrence_eq_dec : forall x y : nat * nat, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition header_for_output (header : ReceiptHeader) (key : list nat) : ReceiptHeader :=
  receipt_header (receipt_commitments header) (receipt_selector header)
    (receipt_input_sort header) (receipt_output_sort header)
    (receipt_input_key header) key (receipt_work header).

Definition check_occurrence_receipt (context : ReceiptContext) (sort : nat)
    (root_key : list nat) (receipt : OutputReceipt) : option OutputReceipt :=
  if receipt_header_eq_dec (output_header receipt)
      (header_for_output (context_header context) root_key)
  then if Nat.eq_dec sort (receipt_output_sort (context_header context))
    then if in_dec occurrence_eq_dec
        (output_rule receipt, output_source_occurrence receipt)
        (context_rule_occurrences context)
      then Some receipt else None
    else None
  else None.

Theorem checked_occurrence_binds_its_own_root_and_selected_coordinates :
  forall context sort root_key receipt checked,
  check_occurrence_receipt context sort root_key receipt = Some checked ->
  output_header receipt = header_for_output (context_header context) root_key /\
  sort = receipt_output_sort (context_header context) /\
  In (output_rule receipt, output_source_occurrence receipt)
    (context_rule_occurrences context) /\ checked = receipt.
Proof.
  intros context sort root_key receipt checked Checked.
  unfold check_occurrence_receipt in Checked.
  destruct (receipt_header_eq_dec _ _) as [Header|]; try discriminate.
  destruct (Nat.eq_dec _ _) as [Sort|]; try discriminate.
  destruct (in_dec _ _ _) as [Occurrence|]; try discriminate.
  inversion Checked; subst. auto.
Qed.

Theorem checked_occurrence_has_exact_selected_direction :
  forall context sort root_key receipt checked id direction,
  receipt_selector (context_header context) = Projection.Projection id direction ->
  check_occurrence_receipt context sort root_key receipt = Some checked ->
  receipt_selector (output_header checked) = Projection.Projection id direction.
Proof.
  intros context sort root_key receipt checked id direction Selected Checked.
  destruct (checked_occurrence_binds_its_own_root_and_selected_coordinates
    _ _ _ _ _ Checked) as [Header [_ [_ Equal]]].
  subst checked. rewrite Header. exact Selected.
Qed.

Theorem another_root_key_cannot_be_admitted : forall context sort root_key receipt,
  receipt_output_key (output_header receipt) <> root_key ->
  check_occurrence_receipt context sort root_key receipt = None.
Proof.
  intros context sort root_key receipt Different.
  destruct (check_occurrence_receipt context sort root_key receipt) as [checked|] eqn:Checked;
    [|reflexivity].
  destruct (checked_occurrence_binds_its_own_root_and_selected_coordinates
    _ _ _ _ _ Checked) as [Header _].
  exfalso. apply Different. now rewrite Header.
Qed.

Theorem foreign_receipt_commitments_cannot_be_admitted : forall context sort root_key receipt,
  receipt_commitments (output_header receipt) <>
    receipt_commitments (context_header context) ->
  check_occurrence_receipt context sort root_key receipt = None.
Proof.
  intros context sort root_key receipt Different.
  destruct (check_occurrence_receipt context sort root_key receipt) as [checked|] eqn:Checked;
    [|reflexivity].
  destruct (checked_occurrence_binds_its_own_root_and_selected_coordinates
    _ _ _ _ _ Checked) as [Header _].
  exfalso. apply Different. now rewrite Header.
Qed.

Theorem unselected_rule_occurrence_cannot_be_admitted : forall context sort root_key receipt,
  ~ In (output_rule receipt, output_source_occurrence receipt)
    (context_rule_occurrences context) ->
  check_occurrence_receipt context sort root_key receipt = None.
Proof.
  intros context sort root_key receipt Unselected.
  destruct (check_occurrence_receipt context sort root_key receipt) as [checked|] eqn:Checked;
    [|reflexivity].
  destruct (checked_occurrence_binds_its_own_root_and_selected_coordinates
    _ _ _ _ _ Checked) as [_ [_ [Member _]]]. contradiction.
Qed.

Section OutputAdmission.
Variables Candidate Value Receipt : Type.
Variable receipt_of : Candidate -> Receipt.
Variable admit : Candidate -> option Value.

Definition CheckedOutput := (Value * Receipt)%type.

Fixpoint admit_all (candidates : list Candidate) : option (list CheckedOutput) :=
  match candidates with
  | [] => Some []
  | candidate :: rest =>
      match admit candidate with
      | None => None
      | Some value =>
          match admit_all rest with
          | None => None
          | Some outputs => Some ((value, receipt_of candidate) :: outputs)
          end
      end
  end.

Definition output_correspondence (candidate : Candidate) (output : CheckedOutput) : Prop :=
  admit candidate = Some (fst output) /\ snd output = receipt_of candidate.

Theorem complete_admission_exactly_preserves_occurrences : forall candidates outputs,
  admit_all candidates = Some outputs <->
  Forall2 output_correspondence candidates outputs.
Proof.
  induction candidates as [|candidate rest IH]; intros outputs.
  - simpl. split; intro H; inversion H; constructor.
  - simpl. split.
    + destruct (admit candidate) as [value|] eqn:Admit; try discriminate.
      destruct (admit_all rest) as [tail|] eqn:Tail; try discriminate.
      intro H. inversion H; subst. constructor.
      * split; [exact Admit|reflexivity].
      * apply IH. reflexivity.
    + intro H. inversion H as [|c output cs os First Rest]; subst.
      destruct output as [value receipt]. destruct First as [Admit ReceiptEqual].
      simpl in Admit, ReceiptEqual. subst receipt.
      rewrite Admit, (proj2 (IH _) Rest). reflexivity.
Qed.

Theorem admitted_receipts_preserve_order_and_multiplicity : forall candidates outputs,
  admit_all candidates = Some outputs ->
  map snd outputs = map receipt_of candidates.
Proof.
  intros candidates outputs Admitted.
  apply complete_admission_exactly_preserves_occurrences in Admitted.
  induction Admitted as [|candidate output candidates outputs [AdmittedValue ReceiptEqual] Rest IH];
    simpl; [reflexivity|now rewrite ReceiptEqual, IH].
Qed.

Theorem admitted_family_has_every_occurrence : forall candidates outputs,
  admit_all candidates = Some outputs -> length outputs = length candidates.
Proof.
  intros candidates outputs Admitted.
  apply complete_admission_exactly_preserves_occurrences in Admitted.
  symmetry. now apply Forall2_length in Admitted.
Qed.

Theorem any_failed_occurrence_refuses_the_whole_family : forall candidates failed,
  In failed candidates -> admit failed = None -> admit_all candidates = None.
Proof.
  induction candidates as [|candidate rest IH]; intros failed Member Refused;
    simpl in Member; [contradiction|].
  simpl. destruct Member as [Equal|Member].
  - subst candidate. now rewrite Refused.
  - destruct (admit candidate) as [value|]; [|reflexivity].
    now rewrite (IH failed Member Refused).
Qed.

Inductive KernelFamily := CompleteFamily (candidates : list Candidate) | IncompleteFamily.

Definition admit_kernel_family (family : KernelFamily) : option (list CheckedOutput) :=
  match family with
  | CompleteFamily candidates => admit_all candidates
  | IncompleteFamily => None
  end.

Theorem incomplete_family_has_no_admitted_prefix :
  admit_kernel_family IncompleteFamily = None.
Proof. reflexivity. Qed.

End OutputAdmission.

Section ResultSelection.
Variables Value Receipt : Type.
Variable value_eq_dec : forall x y : Value, {x = y} + {x <> y}.

Definition value_eqb (left right : Value) : bool :=
  if value_eq_dec left right then true else false.

Lemma value_eqb_exact : forall left right, value_eqb left right = true <-> left = right.
Proof.
  intros left right. unfold value_eqb. destruct (value_eq_dec left right);
    split; intro H; try assumption; try reflexivity; try discriminate; contradiction.
Qed.

Definition unique_value (values : list Value) : option Value :=
  match values with
  | [] => None
  | first :: rest => if forallb (value_eqb first) rest then Some first else None
  end.

Theorem unique_value_exactly_complete_uniform_nonempty : forall values value,
  unique_value values = Some value <->
  values <> [] /\ Forall (fun candidate => candidate = value) values.
Proof.
  intros [|first rest] value; simpl; [split; [discriminate|tauto]|].
  split.
  - destruct (forallb (value_eqb first) rest) eqn:All; try discriminate.
    intro Same. inversion Same; subst. split; [discriminate|constructor; [reflexivity|]].
    apply Forall_forall. intros candidate Member.
    apply forallb_forall with (x := candidate) in All; [|exact Member].
    apply value_eqb_exact in All. now symmetry.
  - intros [_ Uniform]. inversion Uniform as [|x xs Head Tail]; subst.
    assert (All : forallb (value_eqb value) rest = true).
    { apply forallb_forall. intros candidate Member.
      apply value_eqb_exact. symmetry.
      now apply Forall_forall with (x := candidate) in Tail. }
    now rewrite All.
Qed.

Lemma option_values_extensional : forall (left right : option Value),
  (forall value, left = Some value <-> right = Some value) -> left = right.
Proof.
  intros [left|] [right|] Same.
  - symmetry. apply (proj1 (Same left)). reflexivity.
  - symmetry. apply (proj1 (Same left)). reflexivity.
  - apply (proj2 (Same right)). reflexivity.
  - reflexivity.
Qed.

Theorem unique_value_permutation : forall before after,
  Permutation before after -> unique_value before = unique_value after.
Proof.
  intros before after Perm. apply option_values_extensional. intro value.
  rewrite !unique_value_exactly_complete_uniform_nonempty.
  assert (Length : length before = length after) by (now apply Permutation_length).
  rewrite !Forall_forall. split; intros [Nonempty Uniform]; split.
  - intro Empty. subst after. destruct before; [contradiction|discriminate].
  - intros candidate Member. apply Uniform. eapply Permutation_in;
      [apply Permutation_sym; exact Perm|exact Member].
  - intro Empty. subst before. destruct after; [contradiction|discriminate].
  - intros candidate Member. apply Uniform. eapply Permutation_in; eauto.
Qed.

Theorem duplicate_value_does_not_change_selection : forall values duplicate,
  In duplicate values -> unique_value (duplicate :: values) = unique_value values.
Proof.
  intros values duplicate Member. apply option_values_extensional. intro value.
  rewrite !unique_value_exactly_complete_uniform_nonempty.
  split.
  - intros [_ Uniform]. inversion Uniform; subst. split; [|assumption].
    intro Empty. now subst values.
  - intros [Nonempty Uniform]. split; [discriminate|constructor; [|exact Uniform]].
    now apply Forall_forall with (x := duplicate) in Uniform.
Qed.

Inductive ResultPolicy := Relation | UniqueValue.

Record SelectedFamily := selected_family {
  retained_outputs : list (Value * Receipt);
  selected_value : option Value
}.

Definition select_outputs (policy : ResultPolicy) (outputs : list (Value * Receipt))
    : option SelectedFamily :=
  match outputs with
  | [] => None
  | _ :: _ =>
      match policy with
      | Relation => Some (selected_family outputs None)
      | UniqueValue =>
          match unique_value (map fst outputs) with
          | None => None
          | Some value => Some (selected_family outputs (Some value))
          end
      end
  end.

Inductive SelectionDecision := Unmapped | Ambiguous | Selected (family : SelectedFamily).

Definition classify_outputs (policy : ResultPolicy) (outputs : list (Value * Receipt))
    : SelectionDecision :=
  match outputs with
  | [] => Unmapped
  | _ :: _ =>
      match select_outputs policy outputs with
      | Some family => Selected family
      | None => Ambiguous
      end
  end.

Theorem empty_complete_family_is_unmapped : forall policy,
  classify_outputs policy [] = Unmapped.
Proof. reflexivity. Qed.

Theorem successful_selection_is_nonempty : forall policy outputs selected,
  select_outputs policy outputs = Some selected -> outputs <> [].
Proof. intros policy [|first rest] selected Selected; [discriminate|discriminate]. Qed.

Theorem nonuniform_complete_family_is_ambiguous : forall outputs,
  outputs <> [] -> unique_value (map fst outputs) = None ->
  classify_outputs UniqueValue outputs = Ambiguous.
Proof.
  intros [|first rest] Nonempty NotUnique; [contradiction|].
  unfold classify_outputs, select_outputs. now rewrite NotUnique.
Qed.

Theorem relation_mode_keeps_the_complete_nonempty_family : forall first rest,
  classify_outputs Relation (first :: rest) =
    Selected (selected_family (first :: rest) None).
Proof. reflexivity. Qed.

Theorem result_selection_never_discards_evidence : forall policy outputs selected,
  select_outputs policy outputs = Some selected -> retained_outputs selected = outputs.
Proof.
  intros [|] [|first rest] selected Selected; try discriminate.
  - inversion Selected. reflexivity.
  - change (match unique_value (map fst (first :: rest)) with
      | None => None
      | Some value => Some (selected_family (first :: rest) (Some value))
      end = Some selected) in Selected.
    destruct (unique_value (map fst (first :: rest))); inversion Selected. reflexivity.
Qed.

Theorem unique_result_requires_all_admitted_values : forall outputs selected value,
  select_outputs UniqueValue outputs = Some selected ->
  selected_value selected = Some value ->
  outputs <> [] /\ Forall (fun output => fst output = value) outputs.
Proof.
  intros [|first rest] selected value Selected ValueEqual; [discriminate|].
  change (match unique_value (map fst (first :: rest)) with
    | None => None
    | Some value => Some (selected_family (first :: rest) (Some value))
    end = Some selected) in Selected.
  destruct (unique_value (map fst (first :: rest))) as [chosen|] eqn:Chosen; try discriminate.
  inversion Selected; subst. simpl in ValueEqual. inversion ValueEqual; subst.
  apply unique_value_exactly_complete_uniform_nonempty in Chosen as [Nonempty Uniform].
  split.
  - discriminate.
  - apply Forall_forall. intros output Member.
    apply Forall_forall with (x := fst output) in Uniform; [exact Uniform|now apply in_map].
Qed.

End ResultSelection.

Definition guest_term_index (term : Projection.Term) : option Hole.TermIndex :=
  match Projection.endpoint term with
  | Projection.Guest owner category => Some (Hole.Build_TermIndex owner category)
  | Projection.Host _ _ => None
  end.

Definition signature_guest_index (signature : Projection.Signature) :=
  Hole.Build_TermIndex (Projection.guest_owner signature) (Projection.guest_sort signature).

Theorem reverse_output_satisfies_the_existing_hole_index :
  forall id signature image input output origin,
  Projection.typed_image id signature image ->
  Projection.applies (Projection.Projection id Projection.HostToGuest) image input output origin ->
  guest_term_index output = Some (signature_guest_index signature) /\
  Hole.index_eqb (signature_guest_index signature) (signature_guest_index signature) = true.
Proof.
  intros id signature image input output origin Typed Applied.
  pose proof (Projection.selected_result_typed _ _ _ _ _ _ _ Typed Applied) as Endpoint.
  destruct Endpoint as [_ Output]. split.
  - unfold guest_term_index, signature_guest_index. now rewrite Output.
  - apply Hole.index_eqb_complete. reflexivity.
Qed.

Section GuardedPublication.
Variables Value Seal : Type.
Variable seal_eq_dec : forall x y : Seal, {x = y} + {x <> y}.

Definition publish_selected
    (guest_entry : InstalledLanguageAuthority.InstalledEntry)
    (guest_handle : InstalledLanguageAuthority.InstalledHandle)
    (guest_rights : list CapabilitySeparation.LanguageRight)
    (host_registry : list (Profile.Binding Seal))
    (ticket : Profile.PreparedUse Seal)
    (mutation : Publication.HostState -> Publication.HostState)
    (state : Publication.HostState) (value : Value)
    : option Value * Publication.HostState :=
  if Profile.projection_publicationb Seal seal_eq_dec
      (Publication.authorized guest_entry guest_handle guest_rights) host_registry ticket
  then (Some value, mutation state) else (None, state).

Theorem refused_publication_preserves_state :
  forall guest_entry guest_handle guest_rights host_registry ticket mutation state value,
  Profile.projection_publicationb Seal seal_eq_dec
    (Publication.authorized guest_entry guest_handle guest_rights) host_registry ticket = false ->
  publish_selected guest_entry guest_handle guest_rights host_registry ticket mutation state value =
    (None, state).
Proof.
  intros guest_entry guest_handle guest_rights host_registry ticket mutation state value Refused.
  unfold publish_selected. now rewrite Refused.
Qed.

Theorem guest_revocation_returns_no_value_and_preserves_state :
  forall guest_entry guest_handle guest_rights host_registry ticket mutation state value,
  publish_selected (InstalledLanguageAuthority.revoke guest_entry)
    guest_handle guest_rights host_registry ticket mutation state value = (None, state).
Proof.
  intros. unfold publish_selected, Profile.projection_publicationb.
  rewrite Publication.revoked_authority_is_refused. reflexivity.
Qed.

Theorem host_revocation_returns_no_value_and_preserves_state :
  forall guest_entry guest_handle guest_rights host_registry ticket mutation state value,
  publish_selected guest_entry guest_handle guest_rights
    (Profile.revoke_profile Seal
      (Profile.handle_payload Seal (Profile.prepared_handle Seal ticket)) host_registry)
    ticket mutation state value = (None, state).
Proof.
  intros. unfold publish_selected.
  rewrite Profile.a_revoked_host_blocks_even_a_revalidated_guest. reflexivity.
Qed.

Theorem successful_publication_rechecks_both_endpoints :
  forall guest_entry guest_handle guest_rights host_registry ticket mutation state value published after,
  publish_selected guest_entry guest_handle guest_rights host_registry ticket mutation state value =
    (Some published, after) ->
  InstalledLanguageAuthority.authorize_all guest_entry guest_handle guest_rights /\
  Profile.publishableb Seal seal_eq_dec host_registry ticket = true /\
  published = value /\ after = mutation state.
Proof.
  intros guest_entry guest_handle guest_rights host_registry ticket mutation state value published after Success.
  unfold publish_selected in Success.
  destruct (Profile.projection_publicationb Seal seal_eq_dec
    (Publication.authorized guest_entry guest_handle guest_rights) host_registry ticket) eqn:Allowed;
    inversion Success; subst.
  apply Profile.projection_publication_revalidates_both_endpoints in Allowed as [Guest Host].
  apply Publication.authorized_correct in Guest. auto.
Qed.

End GuardedPublication.
Section PreparationComposition.
Variables Raw Input Candidate Value : Type.
Variable value_eq_dec : forall x y : Value, {x = y} + {x <> y}.
Variable admit_input : NamedDeclaration -> Projection.Direction -> Raw -> option Input.
Variable execute_kernel : nat -> NamedDeclaration -> Projection.Direction -> Input ->
  KernelFamily Candidate * nat.
Variable commitments_of : NamedDeclaration -> list nat.
Variable input_key : Input -> list nat.
Variable rule_occurrences : NamedDeclaration -> Projection.Direction -> list (nat * nat).
Variable receipt_of : Candidate -> OutputReceipt.
Variable admit_root : Candidate -> option (nat * list nat).
Variable reconstruct : NamedDeclaration -> Projection.Direction -> Candidate -> option Value.

Definition direction_sorts (declaration : NamedDeclaration) (direction : Projection.Direction)
    : nat * nat :=
  let signature := declaration_signature declaration in
  match direction with
  | Projection.GuestToHost => (Projection.guest_sort signature, Projection.host_sort signature)
  | Projection.HostToGuest => (Projection.host_sort signature, Projection.guest_sort signature)
  end.

Definition selected_receipt_context (declaration : NamedDeclaration) (index : nat)
    (direction : Projection.Direction) (input : Input) (work : nat) : ReceiptContext :=
  let sorts := direction_sorts declaration direction in
  receipt_context
    (receipt_header (commitments_of declaration) (Projection.Projection index direction)
      (fst sorts) (snd sorts) (input_key input) [] work)
    (rule_occurrences declaration direction).

Definition checked_reconstruct (declaration : NamedDeclaration) (direction : Projection.Direction)
    (context : ReceiptContext) (candidate : Candidate) : option Value :=
  match admit_root candidate with
  | None => None
  | Some (sort, key) =>
      match check_occurrence_receipt context sort key (receipt_of candidate) with
      | None => None
      | Some _ => reconstruct declaration direction candidate
      end
  end.

Theorem checked_reconstruction_requires_own_root_and_receipt :
  forall declaration direction context candidate value,
  checked_reconstruct declaration direction context candidate = Some value ->
  exists sort key,
    admit_root candidate = Some (sort, key) /\
    check_occurrence_receipt context sort key (receipt_of candidate) = Some (receipt_of candidate) /\
    reconstruct declaration direction candidate = Some value.
Proof.
  intros declaration direction context candidate value Checked.
  unfold checked_reconstruct in Checked.
  destruct (admit_root candidate) as [[sort key]|] eqn:Root; try discriminate.
  destruct (check_occurrence_receipt context sort key (receipt_of candidate)) as [receipt|]
    eqn:Receipt; try discriminate.
  pose proof (checked_occurrence_binds_its_own_root_and_selected_coordinates
    _ _ _ _ _ Receipt) as [_ [_ [_ Same]]].
  subst receipt. exists sort, key. auto.
Qed.

Definition prepare_projection (owner name : nat) (declarations : list NamedDeclaration)
    (direction : Projection.Direction) (raw : Raw) (policy : ResultPolicy)
    : option (SelectionDecision Value OutputReceipt) :=
  match select_named owner name declarations, find_named_index owner name declarations with
  | Some declaration, Some index =>
      match admit_input declaration direction raw with
      | None => None
      | Some input =>
          match execute_kernel index declaration direction input with
          | (IncompleteFamily _, _) => None
          | (CompleteFamily _ candidates, work) =>
              let context := selected_receipt_context declaration index direction input work in
              match admit_all Candidate Value OutputReceipt receipt_of
                (checked_reconstruct declaration direction context) candidates with
              | None => None
              | Some outputs => Some (classify_outputs Value OutputReceipt value_eq_dec policy outputs)
              end
          end
      end
  | _, _ => None
  end.

Theorem preparation_exactly_composes_checked_stages :
  forall owner name declarations direction raw policy decision,
  prepare_projection owner name declarations direction raw policy = Some decision <->
  exists declaration index input candidates work outputs,
    select_named owner name declarations = Some declaration /\
    find_named_index owner name declarations = Some index /\
    admit_input declaration direction raw = Some input /\
    execute_kernel index declaration direction input = (CompleteFamily Candidate candidates, work) /\
    admit_all Candidate Value OutputReceipt receipt_of
      (checked_reconstruct declaration direction
        (selected_receipt_context declaration index direction input work)) candidates = Some outputs /\
    classify_outputs Value OutputReceipt value_eq_dec policy outputs = decision.
Proof.
  intros owner name declarations direction raw policy decision. split.
  - unfold prepare_projection.
    destruct (select_named owner name declarations) as [declaration|] eqn:Named;
      [|discriminate].
    destruct (find_named_index owner name declarations) as [index|] eqn:Index;
      [|discriminate].
    destruct (admit_input declaration direction raw) as [input|] eqn:InputAdmitted;
      [|discriminate].
    destruct (execute_kernel index declaration direction input) as [[candidates|] work]
      eqn:Executed; [|discriminate].
    destruct (admit_all Candidate Value OutputReceipt receipt_of
      (checked_reconstruct declaration direction
        (selected_receipt_context declaration index direction input work)) candidates)
      as [outputs|] eqn:Outputs; [|discriminate].
    intro Prepared. inversion Prepared; subst decision.
    exists declaration, index, input, candidates, work, outputs. repeat split; assumption || reflexivity.
  - intros [declaration [index [input [candidates [work [outputs
      [Named [Index [InputAdmitted [Executed [Outputs Classified]]]]]]]]]]].
    unfold prepare_projection. now rewrite Named, Index, InputAdmitted, Executed, Outputs, Classified.
Qed.

Theorem missing_name_has_no_prepared_result : forall owner name declarations direction raw policy,
  select_named owner name declarations = None ->
  prepare_projection owner name declarations direction raw policy = None.
Proof.
  intros owner name declarations direction raw policy Missing.
  unfold prepare_projection. now rewrite Missing.
Qed.

Theorem prepared_selection_has_complete_checked_roster :
  forall owner name declarations direction raw policy selected,
  prepare_projection owner name declarations direction raw policy =
    Some (Selected Value OutputReceipt selected) ->
  exists declaration index input candidates work,
    select_named owner name declarations = Some declaration /\
    find_named_index owner name declarations = Some index /\
    admit_input declaration direction raw = Some input /\
    execute_kernel index declaration direction input = (CompleteFamily Candidate candidates, work) /\
    retained_outputs Value OutputReceipt selected <> [] /\
    Forall2 (output_correspondence Candidate Value OutputReceipt receipt_of
      (checked_reconstruct declaration direction
        (selected_receipt_context declaration index direction input work)))
      candidates (retained_outputs Value OutputReceipt selected).
Proof.
  intros owner name declarations direction raw policy selected Prepared.
  apply preparation_exactly_composes_checked_stages in Prepared.
  destruct Prepared as [declaration [index [input [candidates [work [outputs
    [Named [Index [InputAdmitted [Executed [Outputs Classified]]]]]]]]]]].
  destruct outputs as [|first rest]; [discriminate|].
  change (match select_outputs Value OutputReceipt value_eq_dec policy (first :: rest) with
    | Some family => Selected Value OutputReceipt family
    | None => Ambiguous Value OutputReceipt
    end = Selected Value OutputReceipt selected) in Classified.
  destruct (select_outputs Value OutputReceipt value_eq_dec policy (first :: rest))
    as [family|] eqn:SelectedOutputs; [|discriminate].
  inversion Classified; subst family.
  pose proof (result_selection_never_discards_evidence _ _ _ _ _ _ SelectedOutputs) as Retained.
  exists declaration, index, input, candidates, work. repeat split; try assumption.
  - rewrite Retained. discriminate.
  - rewrite Retained. now apply complete_admission_exactly_preserves_occurrences.
Qed.

Theorem prepared_selection_preserves_all_receipts :
  forall owner name declarations direction raw policy selected,
  prepare_projection owner name declarations direction raw policy =
    Some (Selected Value OutputReceipt selected) ->
  exists declaration index input candidates work,
    select_named owner name declarations = Some declaration /\
    execute_kernel index declaration direction input = (CompleteFamily Candidate candidates, work) /\
    map snd (retained_outputs Value OutputReceipt selected) = map receipt_of candidates /\
    Forall (fun receipt => receipt_selector (output_header receipt) =
      Projection.Projection index direction)
      (map snd (retained_outputs Value OutputReceipt selected)).
Proof.
  intros owner name declarations direction raw policy selected Prepared.
  destruct (prepared_selection_has_complete_checked_roster _ _ _ _ _ _ _ Prepared)
    as [declaration [index [input [candidates [work
      [Named [Index [InputAdmitted [Executed [Nonempty Correspondence]]]]]]]]]].
  exists declaration, index, input, candidates, work. split; [exact Named|].
  split; [exact Executed|]. split.
  - apply admitted_receipts_preserve_order_and_multiplicity with
      (admit := checked_reconstruct declaration direction
        (selected_receipt_context declaration index direction input work)).
    now apply complete_admission_exactly_preserves_occurrences.
  - clear Prepared Named Index InputAdmitted Executed Nonempty.
    induction Correspondence as [|candidate output candidates outputs [Admitted ReceiptEqual] Rest IH].
    + constructor.
    + simpl. constructor.
      * destruct (checked_reconstruction_requires_own_root_and_receipt _ _ _ _ _ Admitted)
          as [sort [key [Root [Checked Reconstructed]]]].
        rewrite ReceiptEqual.
        eapply (checked_occurrence_has_exact_selected_direction
          (selected_receipt_context declaration index direction input work)
          sort key (receipt_of candidate) (receipt_of candidate) index direction);
          [reflexivity|exact Checked].
      * exact IH.
Qed.

Variable Seal : Type.
Variable seal_eq_dec : forall x y : Seal, {x = y} + {x <> y}.

Definition publish_projection_value owner name declarations direction raw policy
    guest_entry guest_handle guest_rights host_registry ticket mutation state :=
  match prepare_projection owner name declarations direction raw policy with
  | Some (Selected _ _ selected) =>
      publish_selected (SelectedFamily Value OutputReceipt) Seal seal_eq_dec
        guest_entry guest_handle guest_rights host_registry ticket mutation state selected
  | _ => (None, state)
  end.

Theorem published_projection_requires_preparation_and_both_authorities :
  forall owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after,
  publish_projection_value owner name declarations direction raw policy
    guest_entry guest_handle guest_rights host_registry ticket mutation state = (Some published, after) ->
  prepare_projection owner name declarations direction raw policy =
    Some (Selected Value OutputReceipt published) /\
  InstalledLanguageAuthority.authorize_all guest_entry guest_handle guest_rights /\
  Profile.publishableb Seal seal_eq_dec host_registry ticket = true /\
  after = mutation state.
Proof.
  intros owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after Published.
  unfold publish_projection_value in Published.
  destruct (prepare_projection owner name declarations direction raw policy)
    as [[| |selected]|] eqn:Prepared; try discriminate.
  destruct (successful_publication_rechecks_both_endpoints _ _ _ _ _ _ _ _ _ _ _ _ _ Published)
    as [Guest [Host [Same Mutated]]].
  subst published. split; [reflexivity|].
  split; [exact Guest|]. split; assumption.
Qed.

Theorem published_projection_has_complete_checked_roster :
  forall owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after,
  publish_projection_value owner name declarations direction raw policy
    guest_entry guest_handle guest_rights host_registry ticket mutation state = (Some published, after) ->
  exists declaration index input candidates work,
    select_named owner name declarations = Some declaration /\
    find_named_index owner name declarations = Some index /\
    admit_input declaration direction raw = Some input /\
    execute_kernel index declaration direction input = (CompleteFamily Candidate candidates, work) /\
    retained_outputs Value OutputReceipt published <> [] /\
    Forall2 (output_correspondence Candidate Value OutputReceipt receipt_of
      (checked_reconstruct declaration direction
        (selected_receipt_context declaration index direction input work)))
      candidates (retained_outputs Value OutputReceipt published).
Proof.
  intros owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after Published.
  apply published_projection_requires_preparation_and_both_authorities in Published as [Prepared _].
  now apply prepared_selection_has_complete_checked_roster in Prepared.
Qed.

Record RetainedProjectionContext := retained_projection_context {
  retained_owner : nat;
  retained_declarations : list NamedDeclaration;
  retained_guest_handle : InstalledLanguageAuthority.InstalledHandle;
  retained_required_rights : NamedDeclaration -> Projection.Direction ->
    list CapabilitySeparation.LanguageRight;
  retained_host_ticket : Profile.PreparedUse Seal;
  retained_guest_claim : Profile.GuestProjectionClaim;
  retained_image_claim : Profile.ProjectedImageClaim;
  retained_bridge_right : nat
}.

Definition retained_commitments (context : RetainedProjectionContext) : list nat :=
  [InstalledLanguageAuthority.handle_commitment (retained_guest_handle context);
   Profile.image_base_id (retained_image_claim context);
   Profile.image_projected_id (retained_image_claim context);
   Profile.image_host_profile_id (retained_image_claim context);
   Profile.image_host_codec_id (retained_image_claim context)].

Record BoundPublicationContext (context : RetainedProjectionContext)
    (owner name : nat) (declarations : list NamedDeclaration) (direction : Projection.Direction)
    (guest_handle : InstalledLanguageAuthority.InstalledHandle)
    (guest_rights : list CapabilitySeparation.LanguageRight) (ticket : Profile.PreparedUse Seal) : Prop := {
  bound_owner : owner = retained_owner context;
  bound_declarations : declarations = retained_declarations context;
  bound_guest_handle : guest_handle = retained_guest_handle context;
  bound_host_ticket : ticket = retained_host_ticket context;
  bound_selected_rights : forall declaration,
    select_named owner name declarations = Some declaration ->
    guest_rights = retained_required_rights context declaration direction;
  bound_selected_commitments : forall declaration,
    select_named owner name declarations = Some declaration ->
    commitments_of declaration = retained_commitments context;
  bound_selected_host_profile : forall declaration,
    select_named owner name declarations = Some declaration ->
    Projection.host_profile (declaration_signature declaration) =
      Profile.image_host_profile_id (retained_image_claim context);
  bound_projected_image :
    Profile.projected_image_admissibleb Seal seal_eq_dec
      (retained_guest_claim context) (retained_image_claim context)
      (Profile.prepared_binding Seal (retained_host_ticket context))
      (Profile.prepared_handle Seal (retained_host_ticket context))
      (retained_bridge_right context) = true
}.

Theorem bound_publication_rechecks_the_exact_retained_authorities :
  forall context owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after,
  BoundPublicationContext context owner name declarations direction guest_handle guest_rights ticket ->
  publish_projection_value owner name declarations direction raw policy
    guest_entry guest_handle guest_rights host_registry ticket mutation state = (Some published, after) ->
  exists declaration index,
    select_named (retained_owner context) name (retained_declarations context) = Some declaration /\
    nth_error (retained_declarations context) index = Some declaration /\
    InstalledLanguageAuthority.authorize_all guest_entry (retained_guest_handle context)
      (retained_required_rights context declaration direction) /\
    Profile.publishableb Seal seal_eq_dec host_registry (retained_host_ticket context) = true /\
    after = mutation state.
Proof.
  intros context owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after Bound Published.
  destruct (published_projection_requires_preparation_and_both_authorities
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Published) as [Prepared [Guest [Host Mutated]]].
  destruct (prepared_selection_has_complete_checked_roster _ _ _ _ _ _ _ Prepared)
    as [declaration [index [input [candidates [work [Named Rest]]]]]].
  destruct Bound as [Owner Declarations Handle Ticket Rights Commitments HostProfile Image].
  specialize (Rights declaration Named).
  destruct (named_index_selection_correspondence _ _ _ _ Named) as [ordinal [Found At]].
  exists declaration, ordinal. rewrite <- Owner, <- Declarations, <- Handle, <- Ticket, <- Rights.
  split; [exact Named|]. split; [exact At|]. split; [exact Guest|]. auto.
Qed.

Theorem bound_publication_retains_the_exact_image_commitments :
  forall context owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after,
  BoundPublicationContext context owner name declarations direction guest_handle guest_rights ticket ->
  publish_projection_value owner name declarations direction raw policy
    guest_entry guest_handle guest_rights host_registry ticket mutation state = (Some published, after) ->
  Forall (fun receipt => receipt_commitments (output_header receipt) = retained_commitments context)
    (map snd (retained_outputs Value OutputReceipt published)).
Proof.
  intros context owner name declarations direction raw policy guest_entry guest_handle guest_rights
    host_registry ticket mutation state published after Bound Published.
  destruct (published_projection_has_complete_checked_roster
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Published)
    as [declaration [index [input [candidates [work
      [Named [Index [InputAdmitted [Executed [Nonempty Correspondence]]]]]]]]]].
  destruct Bound as [Owner Declarations Handle Ticket Rights Commitments HostProfile Image].
  specialize (Commitments declaration Named).
  clear Published Named Index InputAdmitted Executed Nonempty.
  induction Correspondence as [|candidate output candidates outputs [Admitted ReceiptEqual] Rest IH].
  - constructor.
  - simpl. constructor; [|exact IH].
    destruct (checked_reconstruction_requires_own_root_and_receipt _ _ _ _ _ Admitted)
      as [sort [key [Root [Checked Reconstructed]]]].
    destruct (checked_occurrence_binds_its_own_root_and_selected_coordinates
      _ _ _ _ _ Checked) as [Header _].
    rewrite ReceiptEqual, Header. exact Commitments.
Qed.

Theorem bound_context_pins_the_selected_host_image :
  forall context owner name declarations direction guest_handle guest_rights ticket declaration,
  BoundPublicationContext context owner name declarations direction guest_handle guest_rights ticket ->
  select_named owner name declarations = Some declaration ->
  Projection.host_profile (declaration_signature declaration) =
    Profile.binding_digest Seal (Profile.prepared_binding Seal (retained_host_ticket context)) /\
  Profile.image_projected_id (retained_image_claim context) =
    Profile.guest_projected_id (retained_guest_claim context) /\
  Profile.image_base_id (retained_image_claim context) =
    Profile.guest_base_id (retained_guest_claim context) /\
  Profile.image_host_codec_id (retained_image_claim context) =
    Profile.provider_code_digest
      (Profile.provider_contract
        (Profile.binding_provider Seal
          (Profile.prepared_binding Seal (retained_host_ticket context)))).
Proof.
  intros context owner name declarations direction guest_handle guest_rights ticket declaration Bound Named.
  destruct Bound as [Owner Declarations Handle Ticket Rights Commitments HostProfile Image].
  specialize (HostProfile declaration Named).
  apply Profile.admitted_projected_image_pins_both_endpoints in Image.
  destruct Image as [Authorized [Projected [Base [HostGuest [HostBinding [CodecGuest CodecBinding]]]]]].
  rewrite HostProfile, HostBinding. auto.
Qed.

End PreparationComposition.

End InstalledProjectionAdapter.
