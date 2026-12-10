(** * RunningFills: fills that keep running in bounded lookahead

    This file is the M0d model of design 25
    (docs/work-logs/f1r3lang-m1-takeover-20261209-25-multi-slot-holes-pathmap-design.md
    in the node checkout, sections 2.4, 3.4 and 3.6).  It extends the
    multi-slot model of M0b (LookaheadMultiSlot) with live slots, and it
    resolves a live slot with the construction of M0c (EndpointHoles).

    Owner rulings that apply:
    - OQ2 (a): a running fill is a peek port or a foreign child slot.  The
      slot reads its fills at its first rule step.  Resolution for each
      separate rule needs a grammar-core leaf and stays M2.
    - OQ3 (a): a refusal, an ambiguous result or an unforgeable name aborts
      the branch.  An unmapped result gives no edge.
    - OQ1: v4 grants.  Each child is a nested slot under its own grant.
    - OQ13: no slot limit.  The model has no limit on slots, holes or
      children.
    - Ruling 9290 and decision C2 (section 3.6): the name check of the M0c
      construction runs on every value of a resolution before any
      conversion.
    - Q2-FIPS and ZERO-BOUND, through LookaheadBoundedTraces.
    - The lookahead-only ruling of 2026-12-10: this is a lookahead model.
      Nothing here evaluates an FLT outside lookahead.
    - D9 (2026-12-08): the file states language semantics only.  The host
      (reification, COMM steps, the data at a port), the kernel roster and
      the codec (the reflected expression, the envelope expression, the
      markers and the marker decoder) are section variables.  The two Rust
      facts that the marker law needs are explicit section hypotheses.  No
      hypothesis is an axiom, and Part 5 shows that both are satisfiable.

    ** The model

    Design 25 writes [LiveSlot := template * list (hole * source)] and
    [Source := Port name | Child slot].  Here [LiveSlot] is a record with
    those two fields, [live_template] and [live_fills], in hole order.  A
    [Port name] source reads the data at the port [name] of the host.  A
    [Child child] source is a nested slot: a handle (its own grant) and its
    current term.  A slot body is [Closed term] (an ordinary slot) or
    [Live live] (an envelope).  A configuration is the M0b configuration
    whose slot terms are slot bodies.

    The wire envelope [[^live-slot-v1, fingerprint, template wire,
    sources]] holds no handle: a child source on the wire is
    [["child", term, category]], and admission places each child under its
    own grant (section 3.4).  The model starts after admission, so a child
    source carries the handle of its grant.  A port name stays in the
    envelope: the term that a resolution builds holds the converted values
    only (section 3.6).

    [live_edges grants host handle body] is the roster of one slot under its
    handle:
    - a closed slot has the kernel roster of its term, as in M0b (rule
      edges);
    - a live slot has, first, the kernel roster of each child under the
      handle of the child (child edges; a child edge changes one child);
      then, for each choice of current values (one value for each hole:
      each datum at the port, or the current term of the child), the M0c
      construction of the template with those values.  A constructed term
      gives one fused edge for each kernel rule proof of the term, and the
      successor body is the closed rule successor.  [ConstructNoEdge] gives
      no edge.  [ConstructAborts reason] gives one aborted edge (OQ3).

    The composite steps are the M0b steps with this roster
    ([running_steps_are_multi_steps]).  The roster reads the host of the
    configuration and never changes it: that is the peek.  The view of a
    configuration is the M0b view with [body_expr]: the envelope expression
    of a live slot and the reflected expression of a closed slot.  A
    resolution marker lists, for each hole, the hole, the source, the
    datum digest or the child locator, and the receipts of the conversion.
    Rule steps and child steps keep the old marker.

    ** Laws (design 25 section 2.4)

    - [resolution_reads_current]: a fused edge grafts the converted values
      that its sources hold in the current configuration, and its rule
      proof is a kernel proof of the grafted term.
      [every_resolution_is_an_edge] is the converse.
    - [resolution_is_peek]: every guest edge keeps the host state, and each
      datum that a resolution reads is still at its port after the step.
    - [no_value_no_edge]: a port without a datum leaves only the child edges
      of the slot, and an unmapped construction gives no edge.
    - [resolution_failure_aborts]: a construction that aborts gives exactly
      one aborted edge with its reason.  [projection_failure_aborts_branch]
      and [named_datum_aborts_branch] name the causes of OQ3.
    - [resolved_slot_is_closed]: the successor slot of a fused edge is
      closed: it has no live holes and no children.
      [closed_slot_stays_closed]: a closed slot never becomes live again.
    - [every_resolution_point_enumerated]: for each run of the EveryTrace
      search within the bound (any interleaving of host steps, child steps
      and steps of other slots), and each resolution that the reached
      configuration enables, a leaf trace extends the run with that
      resolution.  [every_resolution_abort_enumerated] gives the failure
      leaf of a resolution that aborts.
    - [marker_holds_resolution_receipts]: the marker of a fused edge decodes
      to one entry per hole, with the hole, the source, the key and the
      receipts of the conversion of the value.
    - Section 3.4 also states: [child_step_frame] (a child edge changes one
      child, under the handle of the child), [one_choice_per_datum],
      [trace_nodes_show_envelope_then_term], [resolution_marker_is_new] and
      [old_markers_unchanged] (the new domain tag), and
      [closed_configurations_step_as_m0b] with
      [closed_lookahead_is_m0b_lookahead] and
      [closed_every_trace_is_m0b_every_trace] (closed slots step, mark and
      search exactly as in M0b).  Section 3.6 gives
      [named_datum_aborts_branch] and [resolved_term_holds_no_name].

    ** Restatements of the design text

    - [no_value_no_edge]: read literally, "there is no edge" is false for a
      slot with a child.  Counterexample: a live slot with an empty port
      and a child whose kernel has a rule step still has that child edge
      (section 3.4: "children step until the parent resolves").  The law
      states that the roster of the slot is exactly its child roster: no
      fused edge and no resolution abort.  A slot with only port sources
      has no edge ([port_only_slot_waits_without_datum]).  For an unmapped
      result, the law is for one choice of values: another datum can still
      give an edge.
    - [resolution_failure_aborts]: "one aborted edge" is for one choice of
      values.  Two data that both hold a name give two choices, and each
      gives its own aborted edge.
    - [every_resolution_point_enumerated]: the run must end strictly within
      the bound.  Counterexample: with the bound 0 no trace has a step, so
      no trace resolves, although the first configuration can enable a
      resolution.
    - "A port gives one choice for each datum": with several port sources a
      choice is one datum for each port, so the choices are the product of
      the port data ([resolution_choices_spec]).  With one port source
      there is one choice for each datum ([one_choice_per_datum]).

    ** Model choices that F1 must match

    - The conversion budget of a resolution is [conversion_budget handle]
      for the handle of the slot.
    - A Foreign hole names a request grant by index, as in M0c.  The model
      converts the current term of a child with that grant; F1 admission
      must place the child under the same grant.
    - A kernel abort on the grafted term is [RuleFailed], as for a closed
      slot.
    - The key of a datum is [datum_digest] of the datum read; the key of a
      child is its locator [LiveChild (h + i) j].
    - The admission of an envelope (only a top-level slot, each child under
      its own grant) is F1.  The search laws hold for every admission
      function [saturate].
    - The template of an envelope holds the live holes.  How snapshot fills
      of the same construction are carried is open for F1.

    ** Reuse

    The steps, the view, the locators and the EveryTrace search are those
    of M0b; the resolution is the M0c construction ([construct]) with its
    laws; the traces are those of design 23; the product of the choices is
    [CollectionItemKBestLifting.cartesian] with
    [cartesian_sound_and_complete].  The archive file NOTES.md lists the
    searches that found them and the lemmas that had no existing form. *)

From Stdlib Require Import List Lia PeanoNat Permutation.
From RuntimeGrammar Require Import LookaheadBoundedTraces InstalledLookaheadEveryTrace.
From RuntimeGrammar Require LookaheadMultiSlot EndpointHoles.
From PrattailWpdaRuntime Require CollectionItemKBestLifting.
Import ListNotations.

Module Bounded := LookaheadBoundedTraces.LookaheadBoundedTraces.
Module Installed := InstalledLookaheadEveryTrace.InstalledLookaheadEveryTrace.
Module Locator := Installed.CompositeLocator.
Module Multi := LookaheadMultiSlot.
Module Holes := EndpointHoles.
Module Cartesian := CollectionItemKBestLifting.

(** ** Part 1. Lemmas on lists, products and fill conversions *)

(** [Forall2] against a mapped right list.  The Stdlib has no such lemma,
    and KBestExtractionSound has one direction for a map on the left only. *)
Lemma forall2_map_right_iff :
  forall (A B C : Type) (relation : A -> C -> Prop) (f : B -> C) items partners,
    Forall2 relation items (map f partners) <->
    Forall2 (fun item partner => relation item (f partner)) items partners.
Proof.
  intros A B C relation f items.
  induction items as [|item items IH]; intros [|partner partners]; simpl.
  - split; intros _; constructor.
  - split; intros Hall; inversion Hall.
  - split; intros Hall; inversion Hall.
  - rewrite !Forall2_cons_iff, IH. reflexivity.
Qed.

(** The member of the left list that a [Forall2] pairs with the member at
    one position of the right list. *)
Lemma forall2_nth_error_right :
  forall (A B : Type) (relation : A -> B -> Prop) items partners index partner,
    Forall2 relation items partners ->
    nth_error partners index = Some partner ->
    exists item, nth_error items index = Some item /\ relation item partner.
Proof.
  intros A B relation items partners index partner Hall. revert index.
  induction Hall as [|item found items partners Hhead Hrest IH];
    intros [|index] Hnth; simpl in Hnth; try discriminate Hnth.
  - injection Hnth as Hfound. subst found.
    exists item. split; [reflexivity|exact Hhead].
  - exact (IH index Hnth).
Qed.

Lemma map_replace_nth :
  forall (A B : Type) (f : A -> B) index value items,
    map f (Installed.replace_nth index value items) =
    Installed.replace_nth index (f value) (map f items).
Proof.
  intros A B f index value items. revert index.
  induction items as [|item rest IH]; intros [|index]; simpl; try reflexivity.
  rewrite IH. reflexivity.
Qed.

(** A product with an empty family has no member. *)
Lemma cartesian_empty_family :
  forall (A : Type) (families : list (list A)),
    In [] families -> Cartesian.cartesian families = [].
Proof.
  intros A families Hempty.
  destruct (Cartesian.cartesian families) as [|choice choices] eqn:Hchoices;
    [reflexivity|].
  exfalso.
  assert (Hchoice : In choice (Cartesian.cartesian families))
    by (rewrite Hchoices; left; reflexivity).
  apply Cartesian.cartesian_sound_and_complete in Hchoice.
  destruct (In_nth_error families [] Hempty) as [position Hposition].
  destruct (forall2_nth_error_right _ _ _ _ _ _ _ Hchoice Hposition)
    as [value [_ Hvalue]].
  exact Hvalue.
Qed.

(** The product of one family has one choice for each member. *)
Lemma cartesian_singleton :
  forall (A : Type) (family : list A),
    Cartesian.cartesian [family] = map (fun value => [value]) family.
Proof.
  intros A family.
  change (Cartesian.cartesian [family]) with (flat_map (fun value : A => [[value]]) family).
  induction family as [|value values IH]; [reflexivity|].
  simpl. rewrite IH. reflexivity.
Qed.

(** One position of an accepted conversion (M0c [AllAccepted]): the
    conversion accepts the fill at that position, from the budget that the
    earlier fills leave, with the receipts at the same position. *)
Lemma all_accepted_nth :
  forall (Term Category HostEndpoint Receipt ProjectionName : Type)
         (convert : nat -> @Holes.HoleSpec Category HostEndpoint ProjectionName -> Term ->
                    @Holes.FillOutcome Term Receipt)
         budget holes terms values receipts final index hole,
    Holes.AllAccepted convert budget holes terms values receipts final ->
    nth_error holes index = Some hole ->
    exists leg_budget term value receipt leg_remaining,
      nth_error terms index = Some term /\
      nth_error values index = Some value /\
      nth_error receipts index = Some receipt /\
      convert leg_budget hole term = Holes.FillAccepted value receipt leg_remaining.
Proof.
  intros Term Category HostEndpoint Receipt ProjectionName convert budget holes terms values
         receipts final index hole Hall. revert index.
  induction Hall as [budget
                    |budget first holes term terms value values receipt receipts remaining
                     final Hone Hrest IH];
    intros index Hnth.
  - destruct index; simpl in Hnth; discriminate Hnth.
  - destruct index as [|index]; simpl in Hnth.
    + injection Hnth as Hfirst. subst first.
      exists budget, term, value, receipt, remaining.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact Hone].
    + exact (IH index Hnth).
Qed.

(** ** Part 2. Each run within the bound prefixes a leaf trace

    Design 23 gives the success law ([success_is_running_or_quiescent]),
    the composition of bounds ([grow_compose]) and the start of each leaf
    trace ([leaf_trace_extends_start]).  Together with a run extended by one
    enabled edge, and with [grow] never empty, they show: when a run of
    depth below the bound ends in a configuration that enables an edge, some
    leaf trace extends the run with that edge.  Through
    [every_trace_explore_is_explore] of M0b the same holds for the
    breadth-first EveryTrace search. *)

Section RunExtension.
  Context {Process State Error : Type}.
  Context (steps : State -> list (@Bounded.Edge Process State Error))
          (view : State -> Process).

  Lemma path_run_extend :
    forall path state depth trace final label next,
      Bounded.path_run steps view path state depth trace final ->
      In (Bounded.Fired label next) (steps final) ->
      Bounded.path_run steps view path state (S depth) (trace ++ label ++ [view next]) next.
  Proof.
    intros path state depth trace final label next Hrun.
    induction Hrun as [path state
                      |path state label' next' depth trace final Hin Hrest IH];
      intros Hedge.
    - apply (Bounded.path_run_fire steps view path state label next 0 _ _ Hedge).
      apply Bounded.path_run_here.
    - apply (Bounded.path_run_fire steps view path state label' next' (S depth) _ _ Hin).
      exact (IH Hedge).
  Qed.

  Lemma grow_never_empty :
    forall bound path state, Bounded.grow steps view bound path state <> [].
  Proof.
    induction bound as [|rest IH]; intros path state; [discriminate|].
    destruct (Bounded.steps_cases steps state) as [Hquiet|Henabled].
    - rewrite (Bounded.grow_succ_quiescent steps view rest path state Hquiet). discriminate.
    - rewrite (Bounded.grow_succ_enabled steps view rest path state Henabled).
      destruct (steps state) as [|edge edges];
        [exfalso; apply Henabled; reflexivity|].
      cbn [flat_map]. destruct edge as [label next|error]; cbn [Bounded.edge_leaves].
      + intros Hnil. apply app_eq_nil in Hnil. destruct Hnil as [Hfirst _].
        exact (IH _ _ Hfirst).
      + discriminate.
  Qed.

  Lemma run_within_bound_prefixes_a_leaf :
    forall bound path state depth trace final label next,
      depth < bound ->
      Bounded.path_run steps view path state depth trace final ->
      In (Bounded.Fired label next) (steps final) ->
      exists leaf suffix,
        In leaf (Bounded.grow steps view bound path state) /\
        Bounded.leaf_trace leaf = trace ++ label ++ view next :: suffix.
  Proof.
    intros bound path state depth trace final label next Hdepth Hrun Hedge.
    pose proof (path_run_extend path state depth trace final label next Hrun Hedge)
      as Hlonger.
    assert (Hreached :
              In (Bounded.Reached (trace ++ label ++ [view next]) next)
                (Bounded.grow steps view (S depth) path state)).
    { apply Bounded.success_is_running_or_quiescent.
      exists (S depth). split; [lia|]. split; [exact Hlonger|left; reflexivity]. }
    destruct (Bounded.grow steps view (bound - S depth) (trace ++ label ++ [view next]) next)
      as [|leaf leaves] eqn:Hgrow.
    - exfalso. exact (grow_never_empty _ _ _ Hgrow).
    - assert (Hleaf :
                In leaf (Bounded.grow steps view (bound - S depth)
                           (trace ++ label ++ [view next]) next))
        by (rewrite Hgrow; left; reflexivity).
      destruct (Bounded.leaf_trace_extends_start steps view _ _ _ leaf Hleaf)
        as [suffix Hsuffix].
      exists leaf, suffix. split.
      + replace bound with (S depth + (bound - S depth)) by lia.
        rewrite Bounded.grow_compose. apply in_flat_map.
        exists (Bounded.Reached (trace ++ label ++ [view next]) next).
        split; [exact Hreached|]. exact Hleaf.
      + rewrite Hsuffix, <- !app_assoc. reflexivity.
  Qed.

  Lemma explored_run_prefixes_a_leaf :
    forall (saturate : Process -> State + Error) bound input initial depth trace final
           label next,
      saturate input = inl initial ->
      depth < bound ->
      Bounded.path_run steps view [input; view initial] initial depth trace final ->
      In (Bounded.Fired label next) (steps final) ->
      exists leaf suffix,
        In leaf (Bounded.explore saturate steps view bound input) /\
        Bounded.leaf_trace leaf = trace ++ label ++ view next :: suffix.
  Proof.
    intros saturate bound input initial depth trace final label next Hsaturate Hdepth Hrun
           Hedge.
    unfold Bounded.explore. rewrite Hsaturate.
    exact (run_within_bound_prefixes_a_leaf bound [input; view initial] initial depth trace
             final label next Hdepth Hrun Hedge).
  Qed.

  Theorem every_trace_run_prefixes_a_leaf :
    forall (saturate : Process -> State + Error) bound input initial depth trace final
           label next,
      saturate input = inl initial ->
      depth < bound ->
      Bounded.path_run steps view [input; view initial] initial depth trace final ->
      In (Bounded.Fired label next) (steps final) ->
      exists leaf suffix,
        In leaf (Multi.every_trace_explore steps view saturate bound input) /\
        Bounded.leaf_trace leaf = trace ++ label ++ view next :: suffix.
  Proof.
    intros saturate bound input initial depth trace final label next Hsaturate Hdepth Hrun
           Hedge.
    destruct (explored_run_prefixes_a_leaf saturate bound input initial depth trace final
                label next Hsaturate Hdepth Hrun Hedge) as [leaf [suffix [Hin Htrace]]].
    exists leaf, suffix. split; [|exact Htrace].
    exact (Permutation_in leaf
             (Permutation_sym (Multi.every_trace_explore_is_explore steps view saturate bound
                                 input)) Hin).
  Qed.
End RunExtension.

(** ** Part 3. Live slots *)

(** A source of a live hole (design 25 section 3.4): a port, read by peek,
    or a child, a nested slot under its own handle. *)
Inductive Source (Name Term Handle : Type) :=
| Port (name : Name)
| Child (child : Multi.Slot Term Handle).
Arguments Port {Name Term Handle} _.
Arguments Child {Name Term Handle} _.

(** The envelope [[^live-slot-v1, fingerprint, template wire, sources]]: a
    template and its fills in hole order. *)
Record LiveSlot (Template HoleSpec Name Term Handle : Type) := mkLiveSlot {
  live_template : Template;
  live_fills : list (HoleSpec * Source Name Term Handle)
}.
Arguments mkLiveSlot {Template HoleSpec Name Term Handle} _ _.
Arguments live_template {Template HoleSpec Name Term Handle} _.
Arguments live_fills {Template HoleSpec Name Term Handle} _.

Inductive SlotBody (Template HoleSpec Name Term Handle : Type) :=
| Closed (term : Term)
| Live (live : LiveSlot Template HoleSpec Name Term Handle).
Arguments Closed {Template HoleSpec Name Term Handle} _.
Arguments Live {Template HoleSpec Name Term Handle} _.

(** The key of one read: the digest of a datum, or the locator of a
    child. *)
Inductive ReadKey (Digest : Type) :=
| DatumKey (digest : Digest)
| ChildKey (locator : Locator.Locator).
Arguments DatumKey {Digest} _.
Arguments ChildKey {Digest} _.

(** One value that a resolution reads: the position of the hole, the hole,
    the source, the value and the receipts of its conversion. *)
Record Read (HoleSpec Name Term Handle Receipt : Type) := mkRead {
  read_position : nat;
  read_hole : HoleSpec;
  read_source : Source Name Term Handle;
  read_value : Term;
  read_receipts : list (list Receipt)
}.
Arguments mkRead {HoleSpec Name Term Handle Receipt} _ _ _ _ _.
Arguments read_position {HoleSpec Name Term Handle Receipt} _.
Arguments read_hole {HoleSpec Name Term Handle Receipt} _.
Arguments read_source {HoleSpec Name Term Handle Receipt} _.
Arguments read_value {HoleSpec Name Term Handle Receipt} _.
Arguments read_receipts {HoleSpec Name Term Handle Receipt} _.

(** One entry of a resolution marker: [[hole, source, datum digest or child
    key, receipts]] (design 25 section 3.4). *)
Record ResolutionEntry (HoleSpec Name Term Handle Receipt Digest : Type) :=
  mkResolutionEntry {
    entry_hole : HoleSpec;
    entry_source : Source Name Term Handle;
    entry_key : ReadKey Digest;
    entry_receipts : list (list Receipt)
  }.
Arguments mkResolutionEntry {HoleSpec Name Term Handle Receipt Digest} _ _ _ _.
Arguments entry_hole {HoleSpec Name Term Handle Receipt Digest} _.
Arguments entry_source {HoleSpec Name Term Handle Receipt Digest} _.
Arguments entry_key {HoleSpec Name Term Handle Receipt Digest} _.
Arguments entry_receipts {HoleSpec Name Term Handle Receipt Digest} _.

(** The proof of a guest step: a rule proof of a closed slot, a rule proof
    of one child, or a fused proof (one resolution and one rule proof). *)
Inductive LiveProof (Proof HoleSpec Name Term Handle Receipt : Type) :=
| RuleProof (proof : Proof)
| ChildProof (position : nat) (child_handle : Handle) (proof : Proof)
| ResolutionProof (proof : Proof) (reads : list (Read HoleSpec Name Term Handle Receipt)).
Arguments RuleProof {Proof HoleSpec Name Term Handle Receipt} _.
Arguments ChildProof {Proof HoleSpec Name Term Handle Receipt} _ _ _.
Arguments ResolutionProof {Proof HoleSpec Name Term Handle Receipt} _ _.

Inductive LiveError (GuestError : Type) :=
| RuleFailed (error : GuestError)
| ChildFailed (position : nat) (error : GuestError)
| ResolutionFailed (reason : Holes.AbortReason).
Arguments RuleFailed {GuestError} _.
Arguments ChildFailed {GuestError} _ _.
Arguments ResolutionFailed {GuestError} _.

(** ** Part 4. Resolution in the composite *)

Section LiveResolution.
  Context {Host Body Expr Term Handle Fingerprint Proof HostError GuestError : Type}.
  Context {Language Category HostEndpoint Relation Receipt Signature Profile ProjectionName
           Template Skeleton Name Digest : Type}.

  Local Notation HoleSpecT := (@Holes.HoleSpec Category HostEndpoint ProjectionName).
  Local Notation SideT := (@Holes.Side Language Category HostEndpoint).
  Local Notation SourceT := (Source Name Term Handle).
  Local Notation LiveSlotT := (LiveSlot Template HoleSpecT Name Term Handle).
  Local Notation SlotBodyT := (SlotBody Template HoleSpecT Name Term Handle).
  Local Notation ReadT := (Read HoleSpecT Name Term Handle Receipt).
  Local Notation EntryT := (ResolutionEntry HoleSpecT Name Term Handle Receipt Digest).
  Local Notation LiveProofT := (LiveProof Proof HoleSpecT Name Term Handle Receipt).
  Local Notation LiveErrorT := (LiveError GuestError).
  Local Notation ParT := (Multi.Par Body Expr).
  Local Notation ChildT := (Multi.Slot Term Handle).
  Local Notation OutcomeT := (Multi.GuestOutcome Term Proof GuestError).
  Local Notation LiveOutcomeT := (Multi.GuestOutcome SlotBodyT LiveProofT LiveErrorT).
  Local Notation SlotT := (Multi.Slot SlotBodyT Handle).
  Local Notation ConfigurationT := (Multi.Configuration Host SlotBodyT Handle).
  Local Notation FailureT := (Multi.Failure Fingerprint HostError LiveErrorT).
  Local Notation RosterEdgeT :=
    (Multi.RosterEdge Host HostError SlotBodyT Handle LiveProofT LiveErrorT).
  Local Notation EdgeT := (@Bounded.Edge ParT ConfigurationT FailureT).
  Local Notation LeafT := (@Bounded.Leaf ParT ConfigurationT FailureT).
  Local Notation ClosedConfigurationT := (Multi.Configuration Host Term Handle).
  Local Notation ClosedFailureT := (Multi.Failure Fingerprint HostError GuestError).
  Local Notation ClosedEdgeT := (@Bounded.Edge ParT ClosedConfigurationT ClosedFailureT).
  Local Notation ClosedLeafT := (@Bounded.Leaf ParT ClosedConfigurationT ClosedFailureT).
  Local Notation ClosedSlotEdgeT := (Multi.SlotEdge Term Handle Proof GuestError).
  Local Notation SlotEdgeT := (Multi.SlotEdge SlotBodyT Handle LiveProofT LiveErrorT).

  (** The host semantics, the kernel roster and the codec of M0b (D9). *)
  Context (reify : Host -> ParT)
          (host_edges : Host -> list (Host + HostError))
          (guest_edges : Handle -> Term -> list OutcomeT)
          (guest_marker : Locator.Locator -> Handle -> Proof -> ParT)
          (reflected_expr : Term -> Expr).

  (** The construction of M0c, with its kernel and its checks (D9). *)
  Context (term_eq_dec : forall first second : Term, {first = second} + {first <> second})
          (language_eq_dec :
             forall first second : Language, {first = second} + {first <> second})
          (category_eq_dec :
             forall first second : Category, {first = second} + {first <> second})
          (endpoint_eq_dec :
             forall first second : HostEndpoint, {first = second} + {first <> second})
          (signature_eq_dec :
             forall first second : Signature, {first = second} + {first <> second})
          (profile_eq_dec :
             forall first second : Profile, {first = second} + {first <> second})
          (fingerprint_eq_dec :
             forall first second : Fingerprint, {first = second} + {first <> second}).
  Context (handle_language : Handle -> Language)
          (handle_fingerprint : Handle -> Fingerprint)
          (image_relations : Handle -> list Relation)
          (named_relation : Handle -> ProjectionName -> option Relation)
          (relation_input relation_output : Relation -> SideT)
          (relation_signature : Relation -> Signature)
          (relation_profile : Relation -> Profile).
  Context (run_projection :
             Handle -> Holes.Direction -> Relation -> Term -> nat ->
             @Holes.ProjectionResult Term Receipt).
  Context (holds_name : Term -> bool)
          (in_carrier_domain : HostEndpoint -> Term -> bool)
          (reflected_root : Term -> option (Fingerprint * Category)).
  Context (fill_set_ok : Skeleton -> list HoleSpecT -> bool)
          (graft : Skeleton -> list Term -> Term)
          (admission_accepts : Handle -> Category -> Term -> bool)
          (parse : Template -> option Skeleton).

  (** Running fills (D9): the data at a port of a host state, the
      conversion budget of a resolution, the digest of a datum, the envelope
      expression of a live slot, and the resolution marker with its
      decoder. *)
  Context (port_data : Host -> Name -> list Term)
          (conversion_budget : Handle -> nat)
          (datum_digest : Term -> Digest)
          (envelope_expr : LiveSlotT -> Expr)
          (resolution_marker : Locator.Locator -> Handle -> Proof -> list EntryT -> ParT)
          (marker_resolution : ParT -> option (list EntryT)).

  (** The resolution marker has its own domain tag (design 25 section
      3.4).  The decoder reads the entries of a resolution marker back, and
      it reads no entries from an old marker. *)
  Hypothesis resolution_marker_decodes :
    forall locator handle proof entries,
      marker_resolution (resolution_marker locator handle proof entries) = Some entries.
  Hypothesis old_marker_is_not_a_resolution :
    forall locator handle proof,
      marker_resolution (guest_marker locator handle proof) = None.

  Local Notation convert_fill :=
    (Holes.convert_fill term_eq_dec language_eq_dec category_eq_dec endpoint_eq_dec
       signature_eq_dec profile_eq_dec fingerprint_eq_dec handle_language handle_fingerprint
       image_relations named_relation relation_input relation_output relation_signature
       relation_profile run_projection holds_name in_carrier_domain reflected_root).
  Local Notation ReachedLeg :=
    (Holes.ReachedLeg term_eq_dec language_eq_dec category_eq_dec endpoint_eq_dec
       signature_eq_dec profile_eq_dec fingerprint_eq_dec handle_language handle_fingerprint
       image_relations named_relation relation_input relation_output relation_signature
       relation_profile run_projection holds_name in_carrier_domain reflected_root).
  Local Notation construct :=
    (Holes.construct term_eq_dec language_eq_dec category_eq_dec endpoint_eq_dec
       signature_eq_dec profile_eq_dec fingerprint_eq_dec handle_language handle_fingerprint
       image_relations named_relation relation_input relation_output relation_signature
       relation_profile run_projection holds_name in_carrier_domain reflected_root fill_set_ok
       graft admission_accepts parse).

  (** *** Choices of current values *)

  Definition source_values (host : Host) (source : SourceT) : list Term :=
    match source with
    | Port name => port_data host name
    | Child child => [Multi.slot_term child]
    end.

  (** [reads_current host value source]: [value] is a current value of
      [source] in [host]: a datum at the port, or the current term of the
      child. *)
  Definition reads_current (host : Host) (value : Term) (source : SourceT) : Prop :=
    match source with
    | Port name => In value (port_data host name)
    | Child child => value = Multi.slot_term child
    end.

  Lemma source_values_spec :
    forall host source value,
      In value (source_values host source) <-> reads_current host value source.
  Proof.
    intros host [name|child] value; simpl.
    - reflexivity.
    - split; [intros [Hvalue|[]]; symmetry; exact Hvalue|intros ->; left; reflexivity].
  Qed.

  Definition resolution_families (host : Host) (live : LiveSlotT) : list (list Term) :=
    map (fun fill => source_values host (snd fill)) (live_fills live).

  (** Each choice holds one current value for each hole, in hole order. *)
  Definition resolution_choices (host : Host) (live : LiveSlotT) : list (list Term) :=
    Cartesian.cartesian (resolution_families host live).

  Theorem resolution_choices_spec :
    forall host live values,
      In values (resolution_choices host live) <->
      Forall2 (fun value fill => reads_current host value (snd fill)) values (live_fills live).
  Proof.
    intros host live values. unfold resolution_choices, resolution_families.
    rewrite Cartesian.cartesian_sound_and_complete, forall2_map_right_iff.
    split; apply Forall2_impl; intros value fill Hvalue; cbv beta in Hvalue |- *;
      apply source_values_spec; exact Hvalue.
  Qed.

  (** Design 25 section 3.4: "a port gives one choice for each datum". *)
  Theorem one_choice_per_datum :
    forall host template hole name,
      resolution_choices host (mkLiveSlot template [(hole, Port name)]) =
      map (fun datum => [datum]) (port_data host name).
  Proof.
    intros host template hole name. unfold resolution_choices, resolution_families.
    cbn [map snd source_values live_fills]. apply cartesian_singleton.
  Qed.

  (** *** Resolution *)

  Fixpoint reads_from (position : nat) (fills : list (HoleSpecT * SourceT))
      (values : list Term) (receipts : list (list (list Receipt))) : list ReadT :=
    match fills, values, receipts with
    | fill :: later, value :: other_values, receipt :: other_receipts =>
        mkRead position (fst fill) (snd fill) value receipt ::
        reads_from (S position) later other_values other_receipts
    | _, _, _ => []
    end.

  Definition construct_resolution (grants : list Handle) (handle : Handle) (live : LiveSlotT)
      (values : list Term) : @Holes.ConstructOutcome Term Receipt :=
    construct handle grants (conversion_budget handle) (live_template live)
      (map fst (live_fills live)) values.

  Definition resolution_outcome (live : LiveSlotT) (values : list Term)
      (receipts : list (list (list Receipt))) (outcome : OutcomeT) : LiveOutcomeT :=
    match outcome with
    | Multi.GuestFired proof next =>
        Multi.GuestFired (ResolutionProof proof (reads_from 0 (live_fills live) values receipts))
          (Closed next)
    | Multi.GuestAborts error => Multi.GuestAborts (RuleFailed error)
    end.

  (** One choice of values: construct, then the kernel roster of the
      grafted term under the handle of the slot (OQ2, OQ3). *)
  Definition resolve (grants : list Handle) (handle : Handle) (live : LiveSlotT)
      (values : list Term) : list LiveOutcomeT :=
    match construct_resolution grants handle live values with
    | Holes.Constructed term receipts _ =>
        map (resolution_outcome live values receipts) (guest_edges handle term)
    | Holes.ConstructNoEdge => []
    | Holes.ConstructAborts reason => [Multi.GuestAborts (ResolutionFailed reason)]
    end.

  (** *** Child steps *)

  Definition child_outcome (live : LiveSlotT) (position : nat) (hole : HoleSpecT)
      (child : ChildT) (outcome : OutcomeT) : LiveOutcomeT :=
    match outcome with
    | Multi.GuestFired proof next =>
        Multi.GuestFired (ChildProof position (Multi.slot_handle child) proof)
          (Live (mkLiveSlot (live_template live)
                   (Installed.replace_nth position
                      (hole, Child (Multi.mkSlot (Multi.slot_handle child) next))
                      (live_fills live))))
    | Multi.GuestAborts error => Multi.GuestAborts (ChildFailed position error)
    end.

  Fixpoint child_edges_from (live : LiveSlotT) (position : nat)
      (fills : list (HoleSpecT * SourceT)) : list LiveOutcomeT :=
    match fills with
    | [] => []
    | fill :: later =>
        match snd fill with
        | Port _ => []
        | Child child =>
            map (child_outcome live position (fst fill) child)
              (guest_edges (Multi.slot_handle child) (Multi.slot_term child))
        end ++ child_edges_from live (S position) later
    end.

  Definition child_edges (live : LiveSlotT) : list LiveOutcomeT :=
    child_edges_from live 0 (live_fills live).

  (** *** The roster of one slot *)

  Definition lift_rule (outcome : OutcomeT) : LiveOutcomeT :=
    match outcome with
    | Multi.GuestFired proof next => Multi.GuestFired (RuleProof proof) (Closed next)
    | Multi.GuestAborts error => Multi.GuestAborts (RuleFailed error)
    end.

  Definition live_edges (grants : list Handle) (host : Host) (handle : Handle)
      (body : SlotBodyT) : list LiveOutcomeT :=
    match body with
    | Closed term => map lift_rule (guest_edges handle term)
    | Live live =>
        child_edges live ++
        flat_map (resolve grants handle live) (resolution_choices host live)
    end.

  Definition live_holes (body : SlotBodyT) : list HoleSpecT :=
    match body with
    | Closed _ => []
    | Live live => map fst (live_fills live)
    end.

  Definition live_children (body : SlotBodyT) : list ChildT :=
    match body with
    | Closed _ => []
    | Live live =>
        flat_map (fun fill => match snd fill with
                              | Port _ => []
                              | Child child => [child]
                              end) (live_fills live)
    end.

  (** *** Markers *)

  (** The locator of child [position] of the slot at [locator].  Slot
      locators are top-level expressions, so the last branch is never
      used by a slot. *)
  Definition child_locator (locator : Locator.Locator) (position : nat) : Locator.Locator :=
    match locator with
    | Locator.TopLevelExpr index => Locator.LiveChild index position
    | other => other
    end.

  Definition source_key (locator : Locator.Locator) (position : nat) (source : SourceT)
      (value : Term) : ReadKey Digest :=
    match source with
    | Port _ => DatumKey (datum_digest value)
    | Child _ => ChildKey (child_locator locator position)
    end.

  Definition resolution_entry (locator : Locator.Locator) (read : ReadT) : EntryT :=
    mkResolutionEntry (read_hole read) (read_source read)
      (source_key locator (read_position read) (read_source read) (read_value read))
      (read_receipts read).

  Definition live_marker (locator : Locator.Locator) (handle : Handle)
      (live_proof : LiveProofT) : ParT :=
    match live_proof with
    | RuleProof proof => guest_marker locator handle proof
    | ChildProof position child_handle proof =>
        guest_marker (child_locator locator position) child_handle proof
    | ResolutionProof proof reads =>
        resolution_marker locator handle proof (map (resolution_entry locator) reads)
    end.

  (** *** The composite (M0b with live slots) *)

  Definition body_expr (body : SlotBodyT) : Expr :=
    match body with
    | Closed term => reflected_expr term
    | Live live => envelope_expr live
    end.

  Definition running_view (configuration : ConfigurationT) : ParT :=
    Multi.view reify body_expr configuration.

  Definition running_roster (grants : list Handle) (configuration : ConfigurationT)
      : list RosterEdgeT :=
    Multi.multi_roster host_edges (live_edges grants (Multi.configuration_host configuration))
      configuration.

  Definition running_fire (configuration : ConfigurationT) (edge : RosterEdgeT) : EdgeT :=
    @Multi.fire Host Body Expr SlotBodyT Handle Fingerprint LiveProofT HostError LiveErrorT
      reify live_marker configuration edge.

  Definition running_steps (grants : list Handle) (configuration : ConfigurationT)
      : list EdgeT :=
    map (running_fire configuration) (running_roster grants configuration).

  Definition resolved_configuration (configuration : ConfigurationT) (index : nat)
      (handle : Handle) (term : Term) : ConfigurationT :=
    Multi.mkConfiguration (Multi.configuration_host configuration)
      (Installed.replace_nth index (Multi.mkSlot handle (Closed term))
         (Multi.configuration_slots configuration)).

  (** The running steps are the M0b steps whose slot roster is
      [live_edges] at the host of the configuration. *)
  Lemma running_steps_are_multi_steps :
    forall grants configuration,
      running_steps grants configuration =
      @Multi.multi_steps Host Body Expr SlotBodyT Handle Fingerprint LiveProofT HostError
        LiveErrorT reify host_edges (live_edges grants (Multi.configuration_host configuration))
        live_marker configuration.
  Proof. reflexivity. Qed.

  (** *** Lemmas on reads and child edges *)

  Lemma length_reads_from :
    forall fills values receipts offset,
      length values = length fills ->
      length receipts = length fills ->
      length (reads_from offset fills values receipts) = length fills.
  Proof.
    induction fills as [|fill later IH];
      intros [|value values] [|receipt receipts] offset Hvalues Hreceipts;
      simpl in *; try reflexivity; try discriminate.
    f_equal. apply IH; congruence.
  Qed.

  Lemma nth_error_reads_from :
    forall fills values receipts offset index fill value receipt,
      nth_error fills index = Some fill ->
      nth_error values index = Some value ->
      nth_error receipts index = Some receipt ->
      nth_error (reads_from offset fills values receipts) index =
        Some (mkRead (offset + index) (fst fill) (snd fill) value receipt).
  Proof.
    induction fills as [|first later IH];
      intros values receipts offset index fill value receipt Hfill Hvalue Hreceipt.
    - destruct index; simpl in Hfill; discriminate Hfill.
    - destruct values as [|first_value other_values];
        [destruct index; simpl in Hvalue; discriminate Hvalue|].
      destruct receipts as [|first_receipt other_receipts];
        [destruct index; simpl in Hreceipt; discriminate Hreceipt|].
      destruct index as [|index]; simpl in Hfill, Hvalue, Hreceipt |- *.
      + injection Hfill as Hfill. injection Hvalue as Hvalue.
        injection Hreceipt as Hreceipt. subst first first_value first_receipt.
        rewrite Nat.add_0_r. reflexivity.
      + rewrite (IH other_values other_receipts (S offset) index fill value receipt Hfill
                   Hvalue Hreceipt).
        replace (S offset + index) with (offset + S index) by lia. reflexivity.
  Qed.

  (** Each read of a choice of current values reads a current value of its
      source. *)
  Lemma reads_from_read_current :
    forall host values fills,
      Forall2 (fun value fill => reads_current host value (snd fill)) values fills ->
      forall offset receipts read,
        In read (reads_from offset fills values receipts) ->
        reads_current host (read_value read) (read_source read).
  Proof.
    intros host values fills Hall.
    induction Hall as [|value fill values fills Hhead Hrest IH];
      intros offset receipts read Hin.
    - destruct receipts; simpl in Hin; destruct Hin.
    - destruct receipts as [|receipt receipts]; simpl in Hin; [destruct Hin|].
      destruct Hin as [Hread|Hin].
      + subst read. exact Hhead.
      + exact (IH (S offset) receipts read Hin).
  Qed.

  Lemma in_child_edges_from :
    forall live fills position outcome,
      In outcome (child_edges_from live position fills) <->
      exists index hole child kernel_outcome,
        nth_error fills index = Some (hole, Child child) /\
        In kernel_outcome (guest_edges (Multi.slot_handle child) (Multi.slot_term child)) /\
        outcome = child_outcome live (position + index) hole child kernel_outcome.
  Proof.
    intros live fills. induction fills as [|fill later IH]; intros position outcome.
    - simpl. split; [intros []|].
      intros (index & hole & child & kernel_outcome & Hnth & _).
      destruct index; simpl in Hnth; discriminate Hnth.
    - cbn [child_edges_from]. rewrite in_app_iff, IH. split.
      + intros [Hhere|(index & hole & child & kernel_outcome & Hnth & Hkernel & ->)].
        * destruct fill as [hole [name|child]]; cbn [snd fst] in Hhere; [destruct Hhere|].
          apply in_map_iff in Hhere. destruct Hhere as [kernel_outcome [<- Hkernel]].
          exists 0, hole, child, kernel_outcome. rewrite Nat.add_0_r.
          split; [reflexivity|]. split; [exact Hkernel|reflexivity].
        * exists (S index), hole, child, kernel_outcome.
          split; [exact Hnth|]. split; [exact Hkernel|].
          replace (position + S index) with (S position + index) by lia. reflexivity.
      + intros (index & hole & child & kernel_outcome & Hnth & Hkernel & ->).
        destruct index as [|index]; simpl in Hnth.
        * injection Hnth as Hfill. subst fill. left. cbn [snd fst]. apply in_map_iff.
          exists kernel_outcome. rewrite Nat.add_0_r. split; [reflexivity|exact Hkernel].
        * right. exists index, hole, child, kernel_outcome.
          split; [exact Hnth|]. split; [exact Hkernel|].
          replace (position + S index) with (S position + index) by lia. reflexivity.
  Qed.

  Lemma port_only_fills_have_no_child_edges :
    forall live position fills,
      Forall (fun fill => exists name, snd fill = Port name) fills ->
      child_edges_from live position fills = [].
  Proof.
    intros live position fills Hports. revert position.
    induction Hports as [|fill fills [name Hport] Hrest IH]; intros position;
      [reflexivity|].
    cbn [child_edges_from]. rewrite Hport. cbn [app]. apply IH.
  Qed.

  (** *** The cases of one guest edge *)

  (** Each fired outcome of a slot roster is a rule step of a closed slot,
      a rule step of one child of a live slot, or a fused step: one choice
      of current values, its construction, and one kernel rule proof of the
      grafted term (design 25 section 3.4). *)
  Theorem live_fired_cases :
    forall grants host handle body proof next,
      In (Multi.GuestFired proof next) (live_edges grants host handle body) ->
      (exists term rule next_term,
         body = Closed term /\ proof = RuleProof rule /\ next = Closed next_term /\
         In (Multi.GuestFired rule next_term) (guest_edges handle term)) \/
      (exists live position hole child rule child_next,
         body = Live live /\
         nth_error (live_fills live) position = Some (hole, Child child) /\
         In (Multi.GuestFired rule child_next)
           (guest_edges (Multi.slot_handle child) (Multi.slot_term child)) /\
         proof = ChildProof position (Multi.slot_handle child) rule /\
         next = Live (mkLiveSlot (live_template live)
                  (Installed.replace_nth position
                     (hole, Child (Multi.mkSlot (Multi.slot_handle child) child_next))
                     (live_fills live)))) \/
      (exists live values term receipts remaining rule next_term,
         body = Live live /\
         In values (resolution_choices host live) /\
         construct_resolution grants handle live values =
           Holes.Constructed term receipts remaining /\
         In (Multi.GuestFired rule next_term) (guest_edges handle term) /\
         proof = ResolutionProof rule (reads_from 0 (live_fills live) values receipts) /\
         next = Closed next_term).
  Proof.
    intros grants host handle [term|live] proof next Hin; cbn [live_edges] in Hin.
    - left. apply in_map_iff in Hin.
      destruct Hin as [[rule next_term|error] [Hlift Hkernel]]; cbn [lift_rule] in Hlift;
        [|discriminate Hlift].
      injection Hlift as Hproof Hnext.
      exists term, rule, next_term.
      split; [reflexivity|]. split; [symmetry; exact Hproof|].
      split; [symmetry; exact Hnext|exact Hkernel].
    - right. apply in_app_iff in Hin. destruct Hin as [Hchild|Hresolve].
      + left. unfold child_edges in Hchild. apply in_child_edges_from in Hchild.
        destruct Hchild as (position & hole & child & kernel_outcome & Hnth & Hkernel
                            & Houtcome).
        rewrite Nat.add_0_l in Houtcome.
        destruct kernel_outcome as [rule child_next|error]; cbn [child_outcome] in Houtcome;
          [|discriminate Houtcome].
        injection Houtcome as Hproof Hnext.
        exists live, position, hole, child, rule, child_next.
        split; [reflexivity|]. split; [exact Hnth|]. split; [exact Hkernel|].
        split; [exact Hproof|exact Hnext].
      + right. apply in_flat_map in Hresolve. destruct Hresolve as [values [Hchoice Hvalues]].
        unfold resolve in Hvalues.
        destruct (construct_resolution grants handle live values)
          as [term receipts remaining| |reason] eqn:Hconstruct.
        * apply in_map_iff in Hvalues.
          destruct Hvalues as [[rule next_term|error] [Hout Hkernel]];
            cbn [resolution_outcome] in Hout; [|discriminate Hout].
          injection Hout as Hproof Hnext.
          exists live, values, term, receipts, remaining, rule, next_term.
          split; [reflexivity|]. split; [exact Hchoice|]. split; [exact Hconstruct|].
          split; [exact Hkernel|]. split; [symmetry; exact Hproof|symmetry; exact Hnext].
        * destruct Hvalues.
        * destruct Hvalues as [Habort|[]]. discriminate Habort.
  Qed.

  (** Each aborted outcome of a slot roster: a kernel abort of a closed
      slot, a kernel abort of one child, a construction that aborts (OQ3),
      or a kernel abort on a grafted term. *)
  Theorem live_aborted_cases :
    forall grants host handle body error,
      In (Multi.GuestAborts error) (live_edges grants host handle body) ->
      (exists term kernel_error,
         body = Closed term /\ error = RuleFailed kernel_error /\
         In (Multi.GuestAborts kernel_error) (guest_edges handle term)) \/
      (exists live position hole child kernel_error,
         body = Live live /\
         nth_error (live_fills live) position = Some (hole, Child child) /\
         In (Multi.GuestAborts kernel_error)
           (guest_edges (Multi.slot_handle child) (Multi.slot_term child)) /\
         error = ChildFailed position kernel_error) \/
      (exists live values reason,
         body = Live live /\
         In values (resolution_choices host live) /\
         construct_resolution grants handle live values = Holes.ConstructAborts reason /\
         error = ResolutionFailed reason) \/
      (exists live values term receipts remaining kernel_error,
         body = Live live /\
         In values (resolution_choices host live) /\
         construct_resolution grants handle live values =
           Holes.Constructed term receipts remaining /\
         In (Multi.GuestAborts kernel_error) (guest_edges handle term) /\
         error = RuleFailed kernel_error).
  Proof.
    intros grants host handle [term|live] error Hin; cbn [live_edges] in Hin.
    - left. apply in_map_iff in Hin.
      destruct Hin as [[rule next|kernel_error] [Hlift Hkernel]]; cbn [lift_rule] in Hlift;
        [discriminate Hlift|].
      injection Hlift as Herror.
      exists term, kernel_error. split; [reflexivity|].
      split; [symmetry; exact Herror|exact Hkernel].
    - right. apply in_app_iff in Hin. destruct Hin as [Hchild|Hresolve].
      + left. unfold child_edges in Hchild. apply in_child_edges_from in Hchild.
        destruct Hchild as (position & hole & child & kernel_outcome & Hnth & Hkernel
                            & Houtcome).
        rewrite Nat.add_0_l in Houtcome.
        destruct kernel_outcome as [rule next|kernel_error]; cbn [child_outcome] in Houtcome;
          [discriminate Houtcome|].
        injection Houtcome as Herror.
        exists live, position, hole, child, kernel_error.
        split; [reflexivity|]. split; [exact Hnth|]. split; [exact Hkernel|exact Herror].
      + right. apply in_flat_map in Hresolve. destruct Hresolve as [values [Hchoice Hvalues]].
        unfold resolve in Hvalues.
        destruct (construct_resolution grants handle live values)
          as [term receipts remaining| |reason] eqn:Hconstruct.
        * right. apply in_map_iff in Hvalues.
          destruct Hvalues as [[rule next|kernel_error] [Hout Hkernel]];
            cbn [resolution_outcome] in Hout; [discriminate Hout|].
          injection Hout as Herror.
          exists live, values, term, receipts, remaining, kernel_error.
          split; [reflexivity|]. split; [exact Hchoice|]. split; [exact Hconstruct|].
          split; [exact Hkernel|symmetry; exact Herror].
        * destruct Hvalues.
        * left. destruct Hvalues as [Habort|[]]. injection Habort as Herror.
          exists live, values, reason. split; [reflexivity|]. split; [exact Hchoice|].
          split; [exact Hconstruct|symmetry; exact Herror].
  Qed.

  (** The M0b step cases with this roster. *)
  Theorem running_step_cases :
    forall grants configuration label successor,
      In (Bounded.Fired label successor) (running_steps grants configuration) ->
      (label = [] /\
       Multi.configuration_slots successor = Multi.configuration_slots configuration /\
       In (inl (Multi.configuration_host successor))
         (host_edges (Multi.configuration_host configuration))) \/
      (exists index before proof next,
         nth_error (Multi.configuration_slots configuration) index = Some before /\
         In (Multi.GuestFired proof next)
           (live_edges grants (Multi.configuration_host configuration)
              (Multi.slot_handle before) (Multi.slot_term before)) /\
         label = [live_marker (Multi.slot_locator reify configuration index)
                    (Multi.slot_handle before) proof] /\
         successor =
           Multi.mkConfiguration (Multi.configuration_host configuration)
             (Installed.replace_nth index (Multi.mkSlot (Multi.slot_handle before) next)
                (Multi.configuration_slots configuration))).
  Proof.
    intros grants configuration label successor Hin.
    rewrite running_steps_are_multi_steps in Hin.
    exact (Multi.multi_step_cases (Fingerprint:=Fingerprint) reify host_edges
             (live_edges grants (Multi.configuration_host configuration)) live_marker
             configuration label successor Hin).
  Qed.

  (** *** Fused edges in the composite *)

  (** A fused edge of slot [index] in the composite roster: the slot is
      live, the values are a choice of current values, the construction of
      the choice succeeds, and the rule proof is a kernel proof of the
      constructed term under the handle of the slot. *)
  Lemma fused_edge_construction :
    forall grants configuration index handle rule reads next,
      In (Multi.GuestEdge (Multi.mkSlotEdge index handle
            (Multi.GuestFired (ResolutionProof rule reads) next)))
        (running_roster grants configuration) ->
      exists before live values term receipts remaining next_term,
        nth_error (Multi.configuration_slots configuration) index = Some before /\
        handle = Multi.slot_handle before /\
        Multi.slot_term before = Live live /\
        In values (resolution_choices (Multi.configuration_host configuration) live) /\
        construct_resolution grants handle live values =
          Holes.Constructed term receipts remaining /\
        In (Multi.GuestFired rule next_term) (guest_edges handle term) /\
        reads = reads_from 0 (live_fills live) values receipts /\
        next = Closed next_term.
  Proof.
    intros grants configuration index handle rule reads next Hin.
    unfold running_roster in Hin. apply Multi.roster_is_union in Hin.
    destruct Hin as [[outcome [Hedge _]]|(found & before & outcome & Hnth & Hedge & Houtcome)];
      [discriminate Hedge|].
    injection Hedge as Hindex Hhandle Hout. subst found handle outcome.
    destruct (live_fired_cases grants _ _ _ _ _ Houtcome)
      as [(term & rule' & next_term & Hbody & Hproof & Hnext & Hkernel)
         |[(live & position & hole & child & rule' & child_next & Hbody & Hfill & Hkernel
            & Hproof & Hnext)
          |(live & values & term & receipts & remaining & rule' & next_term & Hbody & Hchoice
            & Hconstruct & Hkernel & Hproof & Hnext)]];
      [discriminate Hproof|discriminate Hproof|].
    injection Hproof as Hrule Hreads. subst rule'.
    exists before, live, values, term, receipts, remaining, next_term.
    split; [exact Hnth|]. split; [reflexivity|]. split; [exact Hbody|].
    split; [exact Hchoice|]. split; [exact Hconstruct|]. split; [exact Hkernel|].
    split; [exact Hreads|exact Hnext].
  Qed.

  (** *** resolution_reads_current *)

  (** Design 25 section 2.4: a fused step uses the converted current values
      of its sources.  The fused edge of slot [index] reads one value from
      each source in the current configuration (a datum at the port, or the
      current term of the child).  The M0c conversion accepts these values
      ([AllAccepted]), and the rule proof of the edge is a kernel proof of
      the graft of the converted values. *)
  Theorem resolution_reads_current :
    forall grants configuration index handle rule reads next,
      In (Multi.GuestEdge (Multi.mkSlotEdge index handle
            (Multi.GuestFired (ResolutionProof rule reads) next)))
        (running_roster grants configuration) ->
      exists before live values skeleton converted receipts remaining next_term,
        nth_error (Multi.configuration_slots configuration) index = Some before /\
        handle = Multi.slot_handle before /\
        Multi.slot_term before = Live live /\
        Forall2 (fun value fill =>
                   reads_current (Multi.configuration_host configuration) value (snd fill))
          values (live_fills live) /\
        parse (live_template live) = Some skeleton /\
        Holes.AllAccepted (convert_fill handle grants) (conversion_budget handle)
          (map fst (live_fills live)) values converted receipts remaining /\
        In (Multi.GuestFired rule next_term) (guest_edges handle (graft skeleton converted)) /\
        reads = reads_from 0 (live_fills live) values receipts /\
        next = Closed next_term.
  Proof.
    intros grants configuration index handle rule reads next Hin.
    destruct (fused_edge_construction grants configuration index handle rule reads next Hin)
      as (before & live & values & term & receipts & remaining & next_term & Hnth & Hhandle
          & Hbody & Hchoice & Hconstruct & Hkernel & Hreads & Hnext).
    unfold construct_resolution in Hconstruct.
    apply Holes.construction_accepts_iff_every_fill_accepts in Hconstruct.
    destruct Hconstruct as (skeleton & converted & Hparse & _ & Hall & _ & Hterm).
    subst term.
    exists before, live, values, skeleton, converted, receipts, remaining, next_term.
    split; [exact Hnth|]. split; [exact Hhandle|]. split; [exact Hbody|].
    split; [apply resolution_choices_spec; exact Hchoice|].
    split; [exact Hparse|]. split; [exact Hall|]. split; [exact Hkernel|].
    split; [exact Hreads|exact Hnext].
  Qed.

  (** The converse: each choice of current values whose construction
      succeeds gives one fused edge for each kernel rule proof of the
      grafted term. *)
  Theorem every_resolution_is_an_edge :
    forall grants configuration index before live values term receipts remaining rule
           next_term,
      nth_error (Multi.configuration_slots configuration) index = Some before ->
      Multi.slot_term before = Live live ->
      Forall2 (fun value fill =>
                 reads_current (Multi.configuration_host configuration) value (snd fill))
        values (live_fills live) ->
      construct_resolution grants (Multi.slot_handle before) live values =
        Holes.Constructed term receipts remaining ->
      In (Multi.GuestFired rule next_term) (guest_edges (Multi.slot_handle before) term) ->
      In (Multi.GuestEdge (Multi.mkSlotEdge index (Multi.slot_handle before)
            (Multi.GuestFired
               (ResolutionProof rule (reads_from 0 (live_fills live) values receipts))
               (Closed next_term))))
        (running_roster grants configuration).
  Proof.
    intros grants configuration index before live values term receipts remaining rule
           next_term Hnth Hbody Hcurrent Hconstruct Hkernel.
    unfold running_roster. apply Multi.roster_is_union. right.
    exists index, before,
      (Multi.GuestFired (ResolutionProof rule (reads_from 0 (live_fills live) values receipts))
         (Closed next_term)).
    split; [exact Hnth|]. split; [reflexivity|].
    rewrite Hbody. cbn [live_edges]. apply in_or_app. right.
    apply in_flat_map. exists values.
    split; [apply resolution_choices_spec; exact Hcurrent|].
    unfold resolve. rewrite Hconstruct. apply in_map_iff.
    exists (Multi.GuestFired rule next_term). split; [reflexivity|exact Hkernel].
  Qed.

  (** *** resolution_is_peek *)

  (** Design 25 section 2.4: a guest edge keeps the host state.  Every
      guest edge (rule, child or fused) keeps the host, and each datum that
      a fused edge reads is still a current value of its port after the
      step: the read is a peek. *)
  Theorem resolution_is_peek :
    forall grants configuration index handle outcome label successor,
      In (Multi.GuestEdge (Multi.mkSlotEdge index handle outcome))
        (running_roster grants configuration) ->
      running_fire configuration (Multi.GuestEdge (Multi.mkSlotEdge index handle outcome)) =
        Bounded.Fired label successor ->
      Multi.configuration_host successor = Multi.configuration_host configuration /\
      (forall rule reads next read,
         outcome = Multi.GuestFired (ResolutionProof rule reads) next ->
         In read reads ->
         reads_current (Multi.configuration_host successor) (read_value read)
           (read_source read)).
  Proof.
    intros grants configuration index handle outcome label successor Hin Hfire.
    assert (Hhost : Multi.configuration_host successor = Multi.configuration_host configuration).
    { destruct outcome as [proof next|error]; cbn [running_fire Multi.fire] in Hfire;
        [|discriminate Hfire].
      injection Hfire as _ Hsuccessor. subst successor. reflexivity. }
    split; [exact Hhost|].
    intros rule reads next read Houtcome Hread. subst outcome.
    destruct (resolution_reads_current grants configuration index handle rule reads next Hin)
      as (before & live & values & skeleton & converted & receipts & remaining & next_term
          & _ & _ & _ & Hcurrent & _ & _ & _ & Hreads & _).
    subst reads. rewrite Hhost.
    exact (reads_from_read_current _ _ _ Hcurrent 0 receipts read Hread).
  Qed.

  (** The same law for each fired step of the composite: a step with a
      marker is a guest step, and it keeps the host. *)
  Corollary guest_steps_keep_host :
    forall grants configuration label successor,
      In (Bounded.Fired label successor) (running_steps grants configuration) ->
      label <> [] ->
      Multi.configuration_host successor = Multi.configuration_host configuration.
  Proof.
    intros grants configuration label successor Hin Hlabel.
    destruct (running_step_cases grants configuration label successor Hin)
      as [(Hempty & _ & _)|(index & before & proof & next & _ & _ & _ & Hsuccessor)].
    - contradiction.
    - subst successor. reflexivity.
  Qed.

  (** *** no_value_no_edge *)

  (** Design 25 section 2.4: when no datum is present, or the result is
      unmapped, there is no edge.  A port without a datum leaves the slot
      with its child edges only: no fused edge and no resolution abort.  An
      unmapped construction gives no edge for that choice of values. *)
  Theorem no_value_no_edge :
    forall grants host handle live,
      ((exists position hole name,
          nth_error (live_fills live) position = Some (hole, Port name) /\
          port_data host name = []) ->
       live_edges grants host handle (Live live) = child_edges live) /\
      (forall values,
         construct_resolution grants handle live values = Holes.ConstructNoEdge ->
         resolve grants handle live values = []).
  Proof.
    intros grants host handle live. split.
    - intros (position & hole & name & Hnth & Hempty).
      assert (Hchoices : resolution_choices host live = []).
      { unfold resolution_choices. apply cartesian_empty_family.
        unfold resolution_families. apply in_map_iff.
        exists (hole, Port name). split; [cbn [snd source_values]; exact Hempty|].
        exact (nth_error_In _ _ Hnth). }
      cbn [live_edges]. rewrite Hchoices. cbn [flat_map]. apply app_nil_r.
    - intros values Hconstruct. unfold resolve. rewrite Hconstruct. reflexivity.
  Qed.

  (** A slot whose sources are all ports, with one port without a datum,
      has no edge: it waits (F1 test live_hole_waits_without_datum). *)
  Corollary port_only_slot_waits_without_datum :
    forall grants host handle live position hole name,
      Forall (fun fill => exists port, snd fill = Port port) (live_fills live) ->
      nth_error (live_fills live) position = Some (hole, Port name) ->
      port_data host name = [] ->
      live_edges grants host handle (Live live) = [].
  Proof.
    intros grants host handle live position hole name Hports Hfill Hempty.
    rewrite (proj1 (no_value_no_edge grants host handle live))
      by (exists position, hole, name; split; [exact Hfill|exact Hempty]).
    unfold child_edges. apply port_only_fills_have_no_child_edges. exact Hports.
  Qed.

  (** In the composite: a live slot with a port without a datum has no
      fused edge. *)
  Corollary waiting_slot_has_no_fused_edge :
    forall grants configuration index before live position hole name,
      nth_error (Multi.configuration_slots configuration) index = Some before ->
      Multi.slot_term before = Live live ->
      nth_error (live_fills live) position = Some (hole, Port name) ->
      port_data (Multi.configuration_host configuration) name = [] ->
      forall handle rule reads next,
        ~ In (Multi.GuestEdge (Multi.mkSlotEdge index handle
                (Multi.GuestFired (ResolutionProof rule reads) next)))
            (running_roster grants configuration).
  Proof.
    intros grants configuration index before live position hole name Hnth Hbody Hfill Hempty
           handle rule reads next Hin.
    destruct (resolution_reads_current grants configuration index handle rule reads next Hin)
      as (found & found_live & values & skeleton & converted & receipts & remaining
          & next_term & Hfound & _ & Hfound_body & Hcurrent & _).
    rewrite Hnth in Hfound. injection Hfound as Hsame. subst found.
    rewrite Hbody in Hfound_body. injection Hfound_body as Hsame. subst found_live.
    destruct (forall2_nth_error_right _ _ _ _ _ _ _ Hcurrent Hfill)
      as [value [_ Hvalue]].
    cbn [snd reads_current] in Hvalue. rewrite Hempty in Hvalue. destruct Hvalue.
  Qed.

  (** An unmapped fill that the conversion reaches gives no edge for that
      choice (OQ3 with M0c [construction_unmapped_gives_no_edge]). *)
  Corollary unmapped_value_gives_no_edge :
    forall grants handle live values skeleton reached_budget hole value,
      parse (live_template live) = Some skeleton ->
      fill_set_ok skeleton (map fst (live_fills live)) = true ->
      Forall (fun term => holds_name term = false) values ->
      Holes.Reaches (convert_fill handle grants) (conversion_budget handle)
        (map fst (live_fills live)) values reached_budget hole value ->
      convert_fill handle grants reached_budget hole value = Holes.FillNoEdge ->
      resolve grants handle live values = [].
  Proof.
    intros grants handle live values skeleton reached_budget hole value Hparse Hfill_set
           Hnames Hreaches Hunmapped.
    assert (Hnone : construct_resolution grants handle live values = Holes.ConstructNoEdge).
    { unfold construct_resolution.
      eapply Holes.construction_unmapped_gives_no_edge.
      - exact Hparse.
      - exact Hfill_set.
      - exact Hnames.
      - exact Hreaches.
      - exact Hunmapped. }
    unfold resolve. rewrite Hnone. reflexivity.
  Qed.

  (** *** resolution_failure_aborts (OQ3) *)

  (** Design 25 section 2.4: a refusal, an ambiguous result or a name
      aborts the branch.  A choice of current values whose construction
      aborts gives exactly one aborted outcome with the reason of the
      construction, and the composite has the aborted edge of the slot. *)
  Theorem resolution_failure_aborts :
    forall grants configuration index before live values reason,
      nth_error (Multi.configuration_slots configuration) index = Some before ->
      Multi.slot_term before = Live live ->
      Forall2 (fun value fill =>
                 reads_current (Multi.configuration_host configuration) value (snd fill))
        values (live_fills live) ->
      construct_resolution grants (Multi.slot_handle before) live values =
        Holes.ConstructAborts reason ->
      resolve grants (Multi.slot_handle before) live values =
        [Multi.GuestAborts (ResolutionFailed reason)] /\
      In (Multi.GuestEdge (Multi.mkSlotEdge index (Multi.slot_handle before)
            (Multi.GuestAborts (ResolutionFailed reason))))
        (running_roster grants configuration) /\
      In (Bounded.Aborts (Multi.GuestRewriteFailed index (ResolutionFailed reason)))
        (running_steps grants configuration).
  Proof.
    intros grants configuration index before live values reason Hnth Hbody Hcurrent
           Hconstruct.
    assert (Hresolve : resolve grants (Multi.slot_handle before) live values =
                         [Multi.GuestAborts (ResolutionFailed reason)])
      by (unfold resolve; rewrite Hconstruct; reflexivity).
    assert (Hroster :
              In (Multi.GuestEdge (Multi.mkSlotEdge index (Multi.slot_handle before)
                    (Multi.GuestAborts (ResolutionFailed reason))))
                (running_roster grants configuration)).
    { unfold running_roster. apply Multi.roster_is_union. right.
      exists index, before, (Multi.GuestAborts (ResolutionFailed reason)).
      split; [exact Hnth|]. split; [reflexivity|].
      rewrite Hbody. cbn [live_edges]. apply in_or_app. right.
      apply in_flat_map. exists values.
      split; [apply resolution_choices_spec; exact Hcurrent|].
      rewrite Hresolve. left. reflexivity. }
    split; [exact Hresolve|]. split; [exact Hroster|].
    unfold running_steps. apply in_map_iff.
    exists (Multi.GuestEdge (Multi.mkSlotEdge index (Multi.slot_handle before)
              (Multi.GuestAborts (ResolutionFailed reason)))).
    split; [reflexivity|exact Hroster].
  Qed.

  (** A fill that the conversion of a choice reaches and that aborts makes
      the slot abort the branch, when no value of the choice holds a name
      (M0c [construction_failure_aborts]). *)
  Lemma reached_fill_abort_aborts_branch :
    forall grants configuration index before live values skeleton reached_budget hole value
           reason,
      nth_error (Multi.configuration_slots configuration) index = Some before ->
      Multi.slot_term before = Live live ->
      Forall2 (fun value fill =>
                 reads_current (Multi.configuration_host configuration) value (snd fill))
        values (live_fills live) ->
      parse (live_template live) = Some skeleton ->
      fill_set_ok skeleton (map fst (live_fills live)) = true ->
      Forall (fun term => holds_name term = false) values ->
      Holes.Reaches (convert_fill (Multi.slot_handle before) grants)
        (conversion_budget (Multi.slot_handle before)) (map fst (live_fills live)) values
        reached_budget hole value ->
      convert_fill (Multi.slot_handle before) grants reached_budget hole value =
        Holes.FillAborts reason ->
      In (Bounded.Aborts (Multi.GuestRewriteFailed index (ResolutionFailed reason)))
        (running_steps grants configuration).
  Proof.
    intros grants configuration index before live values skeleton reached_budget hole value
           reason Hnth Hbody Hcurrent Hparse Hfill_set Hnames Hreaches Hfill.
    assert (Hconstruct : construct_resolution grants (Multi.slot_handle before) live values =
                           Holes.ConstructAborts reason).
    { unfold construct_resolution.
      eapply Holes.construction_failure_aborts.
      - exact Hparse.
      - exact Hfill_set.
      - exact Hnames.
      - exact Hreaches.
      - exact Hfill. }
    exact (proj2 (proj2 (resolution_failure_aborts grants configuration index before live
                           values reason Hnth Hbody Hcurrent Hconstruct))).
  Qed.

  (** OQ3 in terms of the kernel result of one projection leg: a refusal,
      an undetermined run and an ambiguous family each abort the branch of
      the slot (M0c [projection_failure_aborts]). *)
  Corollary projection_failure_aborts_branch :
    forall grants configuration index before live values skeleton reached_budget hole value
           handle direction relation input leg_budget,
      nth_error (Multi.configuration_slots configuration) index = Some before ->
      Multi.slot_term before = Live live ->
      Forall2 (fun value fill =>
                 reads_current (Multi.configuration_host configuration) value (snd fill))
        values (live_fills live) ->
      parse (live_template live) = Some skeleton ->
      fill_set_ok skeleton (map fst (live_fills live)) = true ->
      Forall (fun term => holds_name term = false) values ->
      Holes.Reaches (convert_fill (Multi.slot_handle before) grants)
        (conversion_budget (Multi.slot_handle before)) (map fst (live_fills live)) values
        reached_budget hole value ->
      ReachedLeg (Multi.slot_handle before) grants reached_budget hole value handle direction
        relation input leg_budget ->
      (run_projection handle direction relation input leg_budget = Holes.ProjectionRefused ->
       In (Bounded.Aborts
             (Multi.GuestRewriteFailed index (ResolutionFailed Holes.AbortRefused)))
         (running_steps grants configuration)) /\
      (run_projection handle direction relation input leg_budget = Holes.Undetermined ->
       In (Bounded.Aborts
             (Multi.GuestRewriteFailed index (ResolutionFailed Holes.AbortUndetermined)))
         (running_steps grants configuration)) /\
      (forall family remaining,
         run_projection handle direction relation input leg_budget =
           Holes.Completed family remaining ->
         Holes.Ambiguous family ->
         In (Bounded.Aborts
               (Multi.GuestRewriteFailed index (ResolutionFailed Holes.AbortAmbiguous)))
           (running_steps grants configuration)).
  Proof.
    intros grants configuration index before live values skeleton reached_budget hole value
           handle direction relation input leg_budget Hnth Hbody Hcurrent Hparse Hfill_set
           Hnames Hreaches Hleg.
    apply Holes.projection_failure_aborts in Hleg.
    destruct Hleg as (Hrefused & Hundetermined & Hambiguous).
    split; [|split].
    - intros Hrun.
      exact (reached_fill_abort_aborts_branch grants configuration index before live values
               skeleton reached_budget hole value _ Hnth Hbody Hcurrent Hparse Hfill_set Hnames
               Hreaches (Hrefused Hrun)).
    - intros Hrun.
      exact (reached_fill_abort_aborts_branch grants configuration index before live values
               skeleton reached_budget hole value _ Hnth Hbody Hcurrent Hparse Hfill_set Hnames
               Hreaches (Hundetermined Hrun)).
    - intros family remaining Hrun Hfamily.
      exact (reached_fill_abort_aborts_branch grants configuration index before live values
               skeleton reached_budget hole value _ Hnth Hbody Hcurrent Hparse Hfill_set Hnames
               Hreaches (Hambiguous family remaining Hrun Hfamily)).
  Qed.

  (** Section 3.6 and decision C2: a current value that holds an
      unforgeable name (for example a datum at a port) aborts the branch
      with [AbortUnforgeableName], wherever its hole is (M0c
      [named_fill_aborts_construction]). *)
  Theorem named_datum_aborts_branch :
    forall grants configuration index before live values skeleton value,
      nth_error (Multi.configuration_slots configuration) index = Some before ->
      Multi.slot_term before = Live live ->
      Forall2 (fun value fill =>
                 reads_current (Multi.configuration_host configuration) value (snd fill))
        values (live_fills live) ->
      parse (live_template live) = Some skeleton ->
      fill_set_ok skeleton (map fst (live_fills live)) = true ->
      In value values ->
      holds_name value = true ->
      In (Bounded.Aborts
            (Multi.GuestRewriteFailed index (ResolutionFailed Holes.AbortUnforgeableName)))
        (running_steps grants configuration).
  Proof.
    intros grants configuration index before live values skeleton value Hnth Hbody Hcurrent
           Hparse Hfill_set Hin Hname.
    assert (Hconstruct : construct_resolution grants (Multi.slot_handle before) live values =
                           Holes.ConstructAborts Holes.AbortUnforgeableName).
    { unfold construct_resolution.
      eapply Holes.named_fill_aborts_construction.
      - exact Hparse.
      - exact Hfill_set.
      - exact Hin.
      - exact Hname. }
    exact (proj2 (proj2 (resolution_failure_aborts grants configuration index before live
                           values _ Hnth Hbody Hcurrent Hconstruct))).
  Qed.

  (** *** resolved_slot_is_closed *)

  (** Design 25 section 2.4: after a fused step the slot is closed.  The
      slot of a fused edge becomes the closed rule successor, under the
      same handle: it has no live hole and no child, so its children are
      dropped.  The host and the other slots do not change. *)
  Theorem resolved_slot_is_closed :
    forall grants configuration index handle rule reads next label successor,
      In (Multi.GuestEdge (Multi.mkSlotEdge index handle
            (Multi.GuestFired (ResolutionProof rule reads) next)))
        (running_roster grants configuration) ->
      running_fire configuration (Multi.GuestEdge (Multi.mkSlotEdge index handle
        (Multi.GuestFired (ResolutionProof rule reads) next))) = Bounded.Fired label successor ->
      exists before next_term,
        nth_error (Multi.configuration_slots configuration) index = Some before /\
        next = Closed next_term /\
        successor =
          resolved_configuration configuration index (Multi.slot_handle before) next_term /\
        nth_error (Multi.configuration_slots successor) index =
          Some (Multi.mkSlot (Multi.slot_handle before) (Closed next_term)) /\
        live_holes (Closed next_term) = [] /\
        live_children (Closed next_term) = [] /\
        Multi.configuration_host successor = Multi.configuration_host configuration /\
        length (Multi.configuration_slots successor) =
          length (Multi.configuration_slots configuration) /\
        (forall other, other <> index ->
           nth_error (Multi.configuration_slots successor) other =
           nth_error (Multi.configuration_slots configuration) other).
  Proof.
    intros grants configuration index handle rule reads next label successor Hin Hfire.
    destruct (fused_edge_construction grants configuration index handle rule reads next Hin)
      as (before & live & values & term & receipts & remaining & next_term & Hnth & Hhandle
          & _ & _ & _ & _ & _ & Hnext).
    subst handle next.
    cbn [running_fire Multi.fire] in Hfire.
    injection Hfire as _ Hsuccessor. subst successor.
    cbn [Multi.configuration_slots Multi.configuration_host].
    exists before, next_term.
    split; [exact Hnth|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (Installed.nth_error_replace_nth _ _ _ before _ Hnth)|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply Multi.length_replace_nth|].
    intros other Hother. apply Multi.nth_error_replace_nth_other. exact Hother.
  Qed.

  (** A closed body has closed rule successors only. *)
  Lemma closed_body_steps_closed :
    forall grants host handle term proof next,
      In (Multi.GuestFired proof next) (live_edges grants host handle (Closed term)) ->
      exists next_term, next = Closed next_term.
  Proof.
    intros grants host handle term proof next Hin.
    destruct (live_fired_cases grants host handle (Closed term) proof next Hin)
      as [(term' & rule & next_term & _ & _ & Hnext & _)
         |[(live & _ & _ & _ & _ & _ & Hbody & _)
          |(live & _ & _ & _ & _ & _ & _ & Hbody & _)]].
    - exists next_term. exact Hnext.
    - discriminate Hbody.
    - discriminate Hbody.
  Qed.

  (** A closed slot stays closed under every step of the composite: a
      resolved slot never becomes live again. *)
  Theorem closed_slot_stays_closed :
    forall grants configuration label successor index slot term,
      In (Bounded.Fired label successor) (running_steps grants configuration) ->
      nth_error (Multi.configuration_slots configuration) index = Some slot ->
      Multi.slot_term slot = Closed term ->
      exists after next_term,
        nth_error (Multi.configuration_slots successor) index = Some after /\
        Multi.slot_handle after = Multi.slot_handle slot /\
        Multi.slot_term after = Closed next_term.
  Proof.
    intros grants configuration label successor index slot term Hin Hnth Hbody.
    destruct (running_step_cases grants configuration label successor Hin)
      as [(_ & Hslots & _)|(fired & before & proof & next & Hfired & Hedge & _ & Hsuccessor)].
    - exists slot, term. rewrite Hslots. split; [exact Hnth|]. split; [reflexivity|exact Hbody].
    - subst successor. cbn [Multi.configuration_slots].
      destruct (Nat.eq_dec fired index) as [Hsame|Hother].
      + subst fired. rewrite Hnth in Hfired. injection Hfired as Hsame. subst before.
        rewrite Hbody in Hedge.
        destruct (closed_body_steps_closed grants _ _ _ _ _ Hedge) as [next_term Hnext].
        subst next.
        exists (Multi.mkSlot (Multi.slot_handle slot) (Closed next_term)), next_term.
        split; [exact (Installed.nth_error_replace_nth _ _ _ slot _ Hnth)|].
        split; reflexivity.
      + exists slot, term.
        rewrite (Multi.nth_error_replace_nth_other _ fired index _ _ (not_eq_sym Hother)).
        split; [exact Hnth|]. split; [reflexivity|exact Hbody].
  Qed.

  (** *** Child steps *)

  (** Design 25 section 3.4: a child edge changes one child.  It is a
      kernel rule step of the child under the handle of the child; the
      template, the hole and the other fills do not change. *)
  Theorem child_step_frame :
    forall grants host handle live position child_handle rule next,
      In (Multi.GuestFired (ChildProof position child_handle rule) next)
        (live_edges grants host handle (Live live)) ->
      exists hole child child_next,
        nth_error (live_fills live) position = Some (hole, Child child) /\
        child_handle = Multi.slot_handle child /\
        In (Multi.GuestFired rule child_next)
          (guest_edges (Multi.slot_handle child) (Multi.slot_term child)) /\
        next = Live (mkLiveSlot (live_template live)
                 (Installed.replace_nth position
                    (hole, Child (Multi.mkSlot (Multi.slot_handle child) child_next))
                    (live_fills live))) /\
        (forall other, other <> position ->
           nth_error (Installed.replace_nth position
                        (hole, Child (Multi.mkSlot (Multi.slot_handle child) child_next))
                        (live_fills live)) other =
           nth_error (live_fills live) other).
  Proof.
    intros grants host handle live position child_handle rule next Hin.
    destruct (live_fired_cases grants host handle (Live live) _ next Hin)
      as [(term & rule' & next_term & Hbody & _)
         |[(live' & position' & hole & child & rule' & child_next & Hbody & Hfill & Hkernel
            & Hproof & Hnext)
          |(live' & values & term & receipts & remaining & rule' & next_term & Hbody & _ & _
            & _ & Hproof & _)]].
    - discriminate Hbody.
    - injection Hbody as Hsame. subst live'.
      injection Hproof as Hposition Hhandle Hrule. subst position' child_handle rule'.
      exists hole, child, child_next.
      split; [exact Hfill|]. split; [reflexivity|]. split; [exact Hkernel|].
      split; [exact Hnext|].
      intros other Hother. apply Multi.nth_error_replace_nth_other. exact Hother.
    - discriminate Hproof.
  Qed.

  (** *** Markers *)

  (** Rule steps and child steps keep the old marker (design 25 section
      3.4: old markers are unchanged). *)
  Lemma old_markers_unchanged :
    forall locator handle proof position child_handle,
      live_marker locator handle (RuleProof proof) = guest_marker locator handle proof /\
      live_marker locator handle (ChildProof position child_handle proof) =
        guest_marker (child_locator locator position) child_handle proof.
  Proof. intros locator handle proof position child_handle. split; reflexivity. Qed.

  (** A resolution marker is never an old marker: its domain tag is new. *)
  Theorem resolution_marker_is_new :
    forall locator handle proof entries other_locator other_handle other_proof,
      resolution_marker locator handle proof entries <>
      guest_marker other_locator other_handle other_proof.
  Proof.
    intros locator handle proof entries other_locator other_handle other_proof Hsame.
    apply (f_equal marker_resolution) in Hsame.
    rewrite resolution_marker_decodes, old_marker_is_not_a_resolution in Hsame.
    discriminate Hsame.
  Qed.

  (** The key of a child read is the locator of the child under the slot:
      [LiveChild (h + i) j] for hole [j] of slot [i] after [h] host
      expressions. *)
  Lemma slot_child_key :
    forall (configuration : ConfigurationT) index position (child : ChildT) (value : Term),
      source_key (Multi.slot_locator reify configuration index) position (Child child) value =
      ChildKey (Locator.LiveChild
                  (Multi.host_expr_count reify (Multi.configuration_host configuration) + index)
                  position).
  Proof. intros configuration index position child value. reflexivity. Qed.

  (** *** marker_holds_resolution_receipts *)

  (** Design 25 section 3.4: the marker of a fused step decodes to one entry
      for each hole, in hole order.  The entry of a hole holds the hole,
      its source, the key of the value read (the datum digest of a port
      datum, the locator of a child) and the receipts that the M0c
      conversion gives for that value. *)
  Theorem marker_holds_resolution_receipts :
    forall grants configuration index handle rule reads next label successor,
      In (Multi.GuestEdge (Multi.mkSlotEdge index handle
            (Multi.GuestFired (ResolutionProof rule reads) next)))
        (running_roster grants configuration) ->
      running_fire configuration (Multi.GuestEdge (Multi.mkSlotEdge index handle
        (Multi.GuestFired (ResolutionProof rule reads) next))) = Bounded.Fired label successor ->
      exists before live values converted marker entries,
        nth_error (Multi.configuration_slots configuration) index = Some before /\
        handle = Multi.slot_handle before /\
        Multi.slot_term before = Live live /\
        label = [marker] /\
        marker_resolution marker = Some entries /\
        length entries = length (live_fills live) /\
        (forall position hole source,
           nth_error (live_fills live) position = Some (hole, source) ->
           exists value converted_value receipt leg_budget leg_remaining,
             nth_error values position = Some value /\
             reads_current (Multi.configuration_host configuration) value source /\
             nth_error converted position = Some converted_value /\
             convert_fill handle grants leg_budget hole value =
               Holes.FillAccepted converted_value receipt leg_remaining /\
             nth_error entries position =
               Some (mkResolutionEntry hole source
                       (source_key (Multi.slot_locator reify configuration index) position
                          source value)
                       receipt)).
  Proof.
    intros grants configuration index handle rule reads next label successor Hin Hfire.
    destruct (resolution_reads_current grants configuration index handle rule reads next Hin)
      as (before & live & values & skeleton & converted & receipts & remaining & next_term
          & Hnth & Hhandle & Hbody & Hcurrent & _ & Hall & _ & Hreads & Hnext).
    subst reads next.
    cbn [running_fire Multi.fire live_marker] in Hfire.
    injection Hfire as Hlabel _.
    destruct (Holes.all_accepted_lengths _ _ _ _ _ _ _ Hall)
      as (Hvalues & Hconverted & Hreceipts).
    exists before, live, values, converted,
      (resolution_marker (Multi.slot_locator reify configuration index) handle rule
         (map (resolution_entry (Multi.slot_locator reify configuration index))
            (reads_from 0 (live_fills live) values receipts))),
      (map (resolution_entry (Multi.slot_locator reify configuration index))
         (reads_from 0 (live_fills live) values receipts)).
    split; [exact Hnth|]. split; [exact Hhandle|]. split; [exact Hbody|].
    split; [symmetry; exact Hlabel|]. split; [apply resolution_marker_decodes|].
    split.
    { rewrite length_map. apply length_reads_from.
      - rewrite Hvalues. apply length_map.
      - rewrite Hreceipts. apply length_map. }
    intros position hole source Hfill.
    assert (Hhole : nth_error (map fst (live_fills live)) position = Some hole)
      by (rewrite (map_nth_error fst position (live_fills live) Hfill); reflexivity).
    destruct (all_accepted_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hall Hhole)
      as (leg_budget & value & converted_value & receipt & leg_remaining & Hvalue
          & Hconverted_value & Hreceipt & Hconvert).
    destruct (forall2_nth_error_right _ _ _ _ _ _ _ Hcurrent Hfill) as [found [Hfound Hread]].
    rewrite Hvalue in Hfound. injection Hfound as Hsame. subst found.
    exists value, converted_value, receipt, leg_budget, leg_remaining.
    split; [exact Hvalue|]. split; [exact Hread|]. split; [exact Hconverted_value|].
    split; [exact Hconvert|].
    rewrite (map_nth_error (resolution_entry (Multi.slot_locator reify configuration index))
               position (reads_from 0 (live_fills live) values receipts)
               (nth_error_reads_from (live_fills live) values receipts 0 position (hole, source)
                  value receipt Hfill Hvalue Hreceipt)).
    reflexivity.
  Qed.

  (** *** Trace nodes *)

  (** The view of a configuration shows the body of slot [i] at top-level
      expression [h + i], after the [h] expressions of the host. *)
  Lemma view_shows_slot_body :
    forall configuration index slot,
      nth_error (Multi.configuration_slots configuration) index = Some slot ->
      nth_error (Multi.par_exprs (running_view configuration))
        (Multi.host_expr_count reify (Multi.configuration_host configuration) + index) =
        Some (body_expr (Multi.slot_term slot)).
  Proof.
    intros configuration index slot Hnth.
    unfold running_view, Multi.view, Multi.par_append_exprs, Multi.host_expr_count,
      Multi.slot_exprs.
    cbn [Multi.par_exprs].
    rewrite nth_error_app2 by lia.
    assert (Hcancel : forall first second : nat, first + second - first = second) by lia.
    rewrite Hcancel, nth_error_map, Hnth. reflexivity.
  Qed.

  (** Design 25 section 3.4: the trace nodes show the envelope, then the
      reflected term.  Before a fused step the node shows the envelope
      expression of the live slot; after it, the node shows the reflected
      expression of the rule successor, at the same position. *)
  Theorem trace_nodes_show_envelope_then_term :
    forall configuration index before live handle next_term,
      nth_error (Multi.configuration_slots configuration) index = Some before ->
      Multi.slot_term before = Live live ->
      nth_error (Multi.par_exprs (running_view configuration))
        (Multi.host_expr_count reify (Multi.configuration_host configuration) + index) =
        Some (envelope_expr live) /\
      nth_error (Multi.par_exprs
                   (running_view (resolved_configuration configuration index handle next_term)))
        (Multi.host_expr_count reify (Multi.configuration_host configuration) + index) =
        Some (reflected_expr next_term).
  Proof.
    intros configuration index before live handle next_term Hnth Hbody. split.
    - rewrite (view_shows_slot_body configuration index before Hnth), Hbody. reflexivity.
    - exact (view_shows_slot_body (resolved_configuration configuration index handle next_term)
               index (Multi.mkSlot handle (Closed next_term))
               (Installed.nth_error_replace_nth _ _ _ before _ Hnth)).
  Qed.

  (** *** every_resolution_point_enumerated *)

  (** Design 25 section 3.4: EveryTrace puts resolution at every reachable
      configuration.  For each admission function [saturate], each run of
      depth below the bound from the admitted configuration, and each
      choice of current values of a live slot at the end of the run whose
      construction succeeds, each kernel rule proof of the constructed term
      gives a leaf of the EveryTrace search: its trace is the run, then the
      resolution marker, then the view with the resolved slot. *)
  Theorem every_resolution_point_enumerated :
    forall grants (saturate : ParT -> ConfigurationT + FailureT) bound input initial depth
           trace final index before live values term receipts remaining rule next_term,
      saturate input = inl initial ->
      depth < bound ->
      Bounded.path_run (running_steps grants) running_view [input; running_view initial]
        initial depth trace final ->
      nth_error (Multi.configuration_slots final) index = Some before ->
      Multi.slot_term before = Live live ->
      Forall2 (fun value fill =>
                 reads_current (Multi.configuration_host final) value (snd fill))
        values (live_fills live) ->
      construct_resolution grants (Multi.slot_handle before) live values =
        Holes.Constructed term receipts remaining ->
      In (Multi.GuestFired rule next_term) (guest_edges (Multi.slot_handle before) term) ->
      exists leaf suffix,
        In leaf (Multi.every_trace_explore (running_steps grants) running_view saturate bound
                   input) /\
        Bounded.leaf_trace leaf =
          trace ++
          resolution_marker (Multi.slot_locator reify final index) (Multi.slot_handle before)
            rule
            (map (resolution_entry (Multi.slot_locator reify final index))
               (reads_from 0 (live_fills live) values receipts)) ::
          running_view (resolved_configuration final index (Multi.slot_handle before)
                          next_term) :: suffix.
  Proof.
    intros grants saturate bound input initial depth trace final index before live values term
           receipts remaining rule next_term Hsaturate Hdepth Hrun Hnth Hbody Hcurrent
           Hconstruct Hkernel.
    pose proof (every_resolution_is_an_edge grants final index before live values term
                  receipts remaining rule next_term Hnth Hbody Hcurrent Hconstruct Hkernel)
      as Hroster.
    assert (Hstep :
              In (Bounded.Fired
                    [resolution_marker (Multi.slot_locator reify final index)
                       (Multi.slot_handle before) rule
                       (map (resolution_entry (Multi.slot_locator reify final index))
                          (reads_from 0 (live_fills live) values receipts))]
                    (resolved_configuration final index (Multi.slot_handle before) next_term))
                (running_steps grants final)).
    { unfold running_steps. apply in_map_iff.
      exists (Multi.GuestEdge (Multi.mkSlotEdge index (Multi.slot_handle before)
                (Multi.GuestFired
                   (ResolutionProof rule (reads_from 0 (live_fills live) values receipts))
                   (Closed next_term)))).
      split; [reflexivity|exact Hroster]. }
    destruct (every_trace_run_prefixes_a_leaf (running_steps grants) running_view saturate
                bound input initial depth trace final _ _ Hsaturate Hdepth Hrun Hstep)
      as [leaf [suffix [Hleaf Htrace]]].
    exists leaf, suffix. split; [exact Hleaf|]. rewrite Htrace. reflexivity.
  Qed.

  (** The same for a resolution that aborts: the EveryTrace search has the
      failure leaf of the run, with the slot and the reason (design 23
      [failure_is_one_aborted_edge]). *)
  Theorem every_resolution_abort_enumerated :
    forall grants (saturate : ParT -> ConfigurationT + FailureT) bound input initial depth
           trace final index before live values reason,
      saturate input = inl initial ->
      depth < bound ->
      Bounded.path_run (running_steps grants) running_view [input; running_view initial]
        initial depth trace final ->
      nth_error (Multi.configuration_slots final) index = Some before ->
      Multi.slot_term before = Live live ->
      Forall2 (fun value fill =>
                 reads_current (Multi.configuration_host final) value (snd fill))
        values (live_fills live) ->
      construct_resolution grants (Multi.slot_handle before) live values =
        Holes.ConstructAborts reason ->
      In (Bounded.Failed trace (Multi.GuestRewriteFailed index (ResolutionFailed reason)))
        (Multi.every_trace_explore (running_steps grants) running_view saturate bound input).
  Proof.
    intros grants saturate bound input initial depth trace final index before live values
           reason Hsaturate Hdepth Hrun Hnth Hbody Hcurrent Hconstruct.
    apply (Permutation_in _
             (Permutation_sym (Multi.every_trace_explore_is_explore (running_steps grants)
                                 running_view saturate bound input))).
    unfold Bounded.explore. rewrite Hsaturate.
    apply Bounded.failure_is_one_aborted_edge.
    exists depth, final. split; [exact Hdepth|]. split; [exact Hrun|].
    exact (proj2 (proj2 (resolution_failure_aborts grants final index before live values
                           reason Hnth Hbody Hcurrent Hconstruct))).
  Qed.

  (** *** No unforgeable name in a resolved term (section 3.6) *)

  (** The kernel adds no unforgeable name.  This is an explicit premise of
      the next theorem, not a section hypothesis. *)
  Definition KernelKeepsNoName : Prop :=
    forall handle term proof next,
      holds_name term = false ->
      In (Multi.GuestFired proof next) (guest_edges handle term) ->
      holds_name next = false.

  (** When the parser and the graft add no name (M0c [GraftKeepsNoName]),
      the term that a fused edge rewrites holds no name; when the kernel
      adds none either, the resolved slot holds none. *)
  Theorem resolved_term_holds_no_name :
    forall grants configuration index handle rule reads next,
      Holes.GraftKeepsNoName holds_name graft parse ->
      In (Multi.GuestEdge (Multi.mkSlotEdge index handle
            (Multi.GuestFired (ResolutionProof rule reads) next)))
        (running_roster grants configuration) ->
      exists term next_term,
        holds_name term = false /\
        In (Multi.GuestFired rule next_term) (guest_edges handle term) /\
        next = Closed next_term /\
        (KernelKeepsNoName -> holds_name next_term = false).
  Proof.
    intros grants configuration index handle rule reads next Hgraft Hin.
    destruct (fused_edge_construction grants configuration index handle rule reads next Hin)
      as (before & live & values & term & receipts & remaining & next_term & _ & _ & _ & _
          & Hconstruct & Hkernel & _ & Hnext).
    assert (Hterm : holds_name term = false).
    { unfold construct_resolution in Hconstruct.
      eapply Holes.constructed_term_holds_no_name; [exact Hgraft|exact Hconstruct]. }
    exists term, next_term.
    split; [exact Hterm|]. split; [exact Hkernel|]. split; [exact Hnext|].
    intros Hkeeps. exact (Hkeeps handle term rule next_term Hterm Hkernel).
  Qed.

  (** *** Closed slots step, mark and search as in M0b *)

  Definition close_slot (slot : Multi.Slot Term Handle) : SlotT :=
    Multi.mkSlot (Multi.slot_handle slot) (Closed (Multi.slot_term slot)).

  Definition close_configuration (configuration : ClosedConfigurationT) : ConfigurationT :=
    Multi.mkConfiguration (Multi.configuration_host configuration)
      (map close_slot (Multi.configuration_slots configuration)).

  Definition close_failure (failure : ClosedFailureT) : FailureT :=
    match failure with
    | Multi.AdmissionRefused reason => Multi.AdmissionRefused reason
    | Multi.HostSaturationFailed error => Multi.HostSaturationFailed error
    | Multi.HostCommFailed error => Multi.HostCommFailed error
    | Multi.GuestRewriteFailed slot error => Multi.GuestRewriteFailed slot (RuleFailed error)
    end.

  Definition close_edge (edge : ClosedEdgeT) : EdgeT :=
    match edge with
    | Bounded.Fired label next => Bounded.Fired label (close_configuration next)
    | Bounded.Aborts failure => Bounded.Aborts (close_failure failure)
    end.

  Definition close_leaf (leaf : ClosedLeafT) : LeafT :=
    match leaf with
    | Bounded.Reached trace state => Bounded.Reached trace (close_configuration state)
    | Bounded.Failed trace failure => Bounded.Failed trace (close_failure failure)
    end.

  Definition close_slot_edge (edge : ClosedSlotEdgeT) : SlotEdgeT :=
    Multi.mkSlotEdge (Multi.edge_slot edge) (Multi.edge_handle edge)
      (lift_rule (Multi.edge_outcome edge)).

  (** An admission function of M0b, read in the running model. *)
  Definition close_saturation (saturate : ParT -> ClosedConfigurationT + ClosedFailureT)
      (input : ParT) : ConfigurationT + FailureT :=
    match saturate input with
    | inl configuration => inl (close_configuration configuration)
    | inr failure => inr (close_failure failure)
    end.

  Local Notation m0b_steps :=
    (@Multi.multi_steps Host Body Expr Term Handle Fingerprint Proof HostError GuestError
       reify host_edges guest_edges guest_marker).
  Local Notation m0b_view := (Multi.view reify reflected_expr).

  Lemma slot_roster_from_closed :
    forall grants host offset slots,
      Multi.slot_roster_from (live_edges grants host) offset (map close_slot slots) =
      map close_slot_edge (Multi.slot_roster_from guest_edges offset slots).
  Proof.
    intros grants host offset slots. revert offset.
    induction slots as [|slot later IH]; intros offset; [reflexivity|].
    cbn [map Multi.slot_roster_from close_slot Multi.slot_handle Multi.slot_term live_edges].
    rewrite map_app, IH, !map_map. reflexivity.
  Qed.

  Lemma closed_view_is_m0b_view :
    forall configuration,
      running_view (close_configuration configuration) = m0b_view configuration.
  Proof.
    intros configuration.
    unfold running_view, Multi.view, Multi.slot_exprs, close_configuration.
    cbn [Multi.configuration_host Multi.configuration_slots].
    rewrite map_map. reflexivity.
  Qed.

  (** Closed slots step and mark as in M0b: the steps of a configuration
      of closed slots are the M0b steps, read in the running model. *)
  Theorem closed_configurations_step_as_m0b :
    forall grants configuration,
      running_steps grants (close_configuration configuration) =
      map close_edge (m0b_steps configuration).
  Proof.
    intros grants configuration.
    unfold running_steps, running_roster, Multi.multi_steps, Multi.multi_roster,
      Multi.slot_roster.
    cbn [close_configuration Multi.configuration_host Multi.configuration_slots].
    rewrite slot_roster_from_closed.
    rewrite !map_app, !map_map.
    f_equal.
    - apply map_ext. intros [next|error]; reflexivity.
    - apply map_ext. intros [index handle [proof next|error]].
      + cbn [running_fire Multi.fire close_slot_edge lift_rule Multi.edge_slot
             Multi.edge_handle Multi.edge_outcome close_edge live_marker].
        unfold close_configuration. cbn [Multi.configuration_host Multi.configuration_slots].
        rewrite map_replace_nth. reflexivity.
      + reflexivity.
  Qed.

  Theorem closed_grow_is_m0b_grow :
    forall grants bound path configuration,
      Bounded.grow (running_steps grants) running_view bound path
        (close_configuration configuration) =
      map close_leaf (Bounded.grow m0b_steps m0b_view bound path configuration).
  Proof.
    intros grants bound. induction bound as [|rest IH]; intros path configuration;
      [reflexivity|].
    destruct (Bounded.steps_cases m0b_steps configuration) as [Hquiet|Henabled].
    - rewrite (Bounded.grow_succ_quiescent m0b_steps m0b_view rest path configuration Hquiet).
      assert (Hclosed_quiet : running_steps grants (close_configuration configuration) = [])
        by (rewrite closed_configurations_step_as_m0b, Hquiet; reflexivity).
      rewrite (Bounded.grow_succ_quiescent (running_steps grants) running_view rest path
                 (close_configuration configuration) Hclosed_quiet).
      reflexivity.
    - rewrite (Bounded.grow_succ_enabled m0b_steps m0b_view rest path configuration Henabled).
      assert (Hclosed_enabled : running_steps grants (close_configuration configuration) <> []).
      { rewrite closed_configurations_step_as_m0b. intros Hnil.
        apply map_eq_nil in Hnil. exact (Henabled Hnil). }
      rewrite (Bounded.grow_succ_enabled (running_steps grants) running_view rest path
                 (close_configuration configuration) Hclosed_enabled).
      rewrite closed_configurations_step_as_m0b.
      generalize (m0b_steps configuration) as edges.
      induction edges as [|edge edges IHedges]; [reflexivity|].
      cbn [map flat_map]. rewrite map_app, IHedges. f_equal.
      destruct edge as [label next|failure]; cbn [close_edge Bounded.edge_leaves].
      + rewrite closed_view_is_m0b_view. apply IH.
      + reflexivity.
  Qed.

  (** Closed slots search as in M0b: for every admission function of M0b,
      the bounded lookahead of the running model is the M0b lookahead, and
      the EveryTrace search is a permutation of it. *)
  Theorem closed_lookahead_is_m0b_lookahead :
    forall grants saturate bound input,
      Bounded.explore (close_saturation saturate) (running_steps grants) running_view bound
        input =
      map close_leaf (Bounded.explore saturate m0b_steps m0b_view bound input).
  Proof.
    intros grants saturate bound input. unfold Bounded.explore, close_saturation.
    destruct (saturate input) as [initial|failure]; cbn beta iota.
    - rewrite closed_view_is_m0b_view. apply closed_grow_is_m0b_grow.
    - reflexivity.
  Qed.

  Corollary closed_every_trace_is_m0b_every_trace :
    forall grants saturate bound input,
      Permutation
        (Multi.every_trace_explore (running_steps grants) running_view
           (close_saturation saturate) bound input)
        (map close_leaf (Multi.every_trace_explore m0b_steps m0b_view saturate bound input)).
  Proof.
    intros grants saturate bound input.
    eapply Permutation_trans; [apply Multi.every_trace_explore_is_explore|].
    rewrite closed_lookahead_is_m0b_lookahead.
    apply Permutation_map. apply Permutation_sym. apply Multi.every_trace_explore_is_explore.
  Qed.
End LiveResolution.

(** ** Part 5. The codec hypotheses are satisfiable

    The two section hypotheses of Part 4 are facts of the codec (D9).  A
    codec whose expression carries its domain tag as its constructor
    satisfies both, so the hypotheses are consistent. *)

Section CodecWitness.
  Context {Handle Proof Entry : Type}.

  Inductive MarkerExpr :=
  | OldMarkerExpr (locator : Locator.Locator) (handle : Handle) (proof : Proof)
  | ResolutionMarkerExpr (locator : Locator.Locator) (handle : Handle) (proof : Proof)
      (entries : list Entry).

  Definition witness_guest_marker (locator : Locator.Locator) (handle : Handle)
      (proof : Proof) : Multi.Par unit MarkerExpr :=
    Multi.mkPar tt [OldMarkerExpr locator handle proof].

  Definition witness_resolution_marker (locator : Locator.Locator) (handle : Handle)
      (proof : Proof) (entries : list Entry) : Multi.Par unit MarkerExpr :=
    Multi.mkPar tt [ResolutionMarkerExpr locator handle proof entries].

  Definition witness_marker_resolution (marker : Multi.Par unit MarkerExpr)
      : option (list Entry) :=
    match Multi.par_exprs marker with
    | [ResolutionMarkerExpr _ _ _ entries] => Some entries
    | _ => None
    end.

  Lemma witness_resolution_marker_decodes :
    forall locator handle proof entries,
      witness_marker_resolution (witness_resolution_marker locator handle proof entries) =
        Some entries.
  Proof. intros locator handle proof entries. reflexivity. Qed.

  Lemma witness_old_marker_is_not_a_resolution :
    forall locator handle proof,
      witness_marker_resolution (witness_guest_marker locator handle proof) = None.
  Proof. intros locator handle proof. reflexivity. Qed.
End CodecWitness.

Print Assumptions forall2_map_right_iff.
Print Assumptions forall2_nth_error_right.
Print Assumptions map_replace_nth.
Print Assumptions cartesian_empty_family.
Print Assumptions cartesian_singleton.
Print Assumptions all_accepted_nth.
Print Assumptions path_run_extend.
Print Assumptions grow_never_empty.
Print Assumptions run_within_bound_prefixes_a_leaf.
Print Assumptions explored_run_prefixes_a_leaf.
Print Assumptions every_trace_run_prefixes_a_leaf.
Print Assumptions source_values_spec.
Print Assumptions resolution_choices_spec.
Print Assumptions one_choice_per_datum.
Print Assumptions running_steps_are_multi_steps.
Print Assumptions length_reads_from.
Print Assumptions nth_error_reads_from.
Print Assumptions reads_from_read_current.
Print Assumptions in_child_edges_from.
Print Assumptions port_only_fills_have_no_child_edges.
Print Assumptions live_fired_cases.
Print Assumptions live_aborted_cases.
Print Assumptions running_step_cases.
Print Assumptions fused_edge_construction.
Print Assumptions resolution_reads_current.
Print Assumptions every_resolution_is_an_edge.
Print Assumptions resolution_is_peek.
Print Assumptions guest_steps_keep_host.
Print Assumptions no_value_no_edge.
Print Assumptions port_only_slot_waits_without_datum.
Print Assumptions waiting_slot_has_no_fused_edge.
Print Assumptions unmapped_value_gives_no_edge.
Print Assumptions resolution_failure_aborts.
Print Assumptions reached_fill_abort_aborts_branch.
Print Assumptions projection_failure_aborts_branch.
Print Assumptions named_datum_aborts_branch.
Print Assumptions resolved_slot_is_closed.
Print Assumptions closed_body_steps_closed.
Print Assumptions closed_slot_stays_closed.
Print Assumptions child_step_frame.
Print Assumptions old_markers_unchanged.
Print Assumptions resolution_marker_is_new.
Print Assumptions slot_child_key.
Print Assumptions marker_holds_resolution_receipts.
Print Assumptions view_shows_slot_body.
Print Assumptions trace_nodes_show_envelope_then_term.
Print Assumptions every_resolution_point_enumerated.
Print Assumptions every_resolution_abort_enumerated.
Print Assumptions resolved_term_holds_no_name.
Print Assumptions slot_roster_from_closed.
Print Assumptions closed_view_is_m0b_view.
Print Assumptions closed_configurations_step_as_m0b.
Print Assumptions closed_grow_is_m0b_grow.
Print Assumptions closed_lookahead_is_m0b_lookahead.
Print Assumptions closed_every_trace_is_m0b_every_trace.
Print Assumptions witness_resolution_marker_decodes.
Print Assumptions witness_old_marker_is_not_a_resolution.
