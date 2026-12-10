(** * LookaheadMultiSlot: bounded lookahead over a composite with many slots

    This file is the M0b model of design 25
    (docs/work-logs/f1r3lang-m1-takeover-20261209-25-multi-slot-holes-pathmap-design.md
    in the node checkout, sections 2.2 and 3.2).  Design 23
    (LookaheadBoundedTraces) states bounded lookahead for one abstract step
    relation.  This file gives that relation for a composite configuration:
    one host part and k guest slots.  Each slot is an installed reflected
    root that reduces under its own language handle.

    Owner rulings that apply:
    - OQ1 (2026-12-09): v4 grants.  A grant is a language handle, and a slot
      needs exactly one grant.
    - OQ3: a failure aborts the branch.
    - OQ13: no slot limit beyond phlogiston.  The model has no slot limit.
    - OQ14: pattern roots are never slots or claims.  The model accepts slots
      only from top-level expressions.
    - Q2-FIPS and ZERO-BOUND, through LookaheadBoundedTraces.
    - D9 (2026-12-08): the file states language semantics only.  The codec,
      the kernel roster, the RSpace COMM, saturation and reification are
      section variables.  Each Rust fact that a law needs is an explicit
      section hypothesis.  No hypothesis is an axiom.

    ** The configuration

    A [Configuration] is a host state and a list of slots in locator order.
    A [Slot] holds its handle (its grant) and its guest term.  The public
    configuration [view c] is [reify host] with the slot expressions
    appended, as [composite_public] builds it with [Par::append].  That
    append concatenates the expression fields and does not sort them.  Slot
    [i] has the locator [TopLevelExpr (h + i)], where [h] is the number of
    host expressions.

    ** Steps

    [multi_roster c] lists every host COMM of the host state, then, slot by
    slot, every kernel outcome of that slot under its own handle.  [fire]
    turns one roster entry into a design 23 edge:
    - a host COMM keeps the slots and has the label [[]];
    - a guest rewrite keeps the host, replaces one slot, and has the label
      [[marker]], where the marker names the locator and the handle of the
      slot;
    - a failed host COMM or a failed guest rewrite aborts the branch (OQ3).

    ** Admission (v4)

    [accept_subject grants claims subject] reads the top-level roots of the
    subject.
    A claim [[["expr", i], grant, category, 0]] is optional.  An unclaimed
    root becomes a slot under the one grant with its language fingerprint
    ([select_grant]).  A claimed root becomes a slot under the claimed grant,
    which must be a request grant with the fingerprint and the category of
    the root, and the claim context must be 0.  A slot needs the live and
    Reduce rights.  A Data occurrence in the host part needs exactly one
    grant for its fingerprint, and that grant must be live.  The host part
    then saturates.  Each refusal is one failure leaf.

    ** Laws (design 25 section 2.2)

    - [guest_step_frame]: a guest step of slot [i] changes only slot [i].
      The handle, the fingerprint and the category of the slot stay.
    - [host_step_preserves_slots].
    - [roster_is_union] and [roster_lists_each_proof_once]: the roster is the
      host edges plus, for each slot, each kernel outcome once.
    - [slot_dispatch_under_own_handle]: each guest edge of slot [i] comes
      from the roster of slot [i] under the handle of slot [i], and its
      marker names that handle and the locator of slot [i].
    - [every_trace_multi]: the breadth-first EveryTrace search lists the
      same leaves as [grow] over the union relation, in breadth-first order.
    - [multi_split_rejoin] and [multi_split_picks_positions]: the exact split
      at many positions.  [admission_split_is_exact] applies it to
      admission.
    - [reroot_roundtrip] and [reroot_roundtrip_claimed]: the request
      accepts a published composite again as the same configuration.
    - [continuation_law_multi] and [continuation_law_multi_claimed]: [[n]]
      followed by [[k]] is [[n + k]].
    - [grant_selects_unique_handle], [ambiguous_fingerprint_selects_nothing]
      and [accepted_slot_authority].
    - [data_occurrence_never_fires], [data_occurrence_keeps_live_grant] and
      [ambiguous_data_grant_refuses].

    ** Restatements of the design text

    - [every_trace_multi] states equality up to order ([Permutation]).  The
      search emits the leaves of one depth before the leaves of the next
      depth, and [grow] emits them depth first.  The example
      [every_trace_order_differs_from_grow] shows that the two orders
      differ, so equality is false.
    - "Up to a renaming of sandbox names": the model takes host states as
      the language takes them, up to renaming.  [host_saturate] and
      [host_edges] are functions of the state, so the laws are equalities.
      That the Rust sandbox renames fresh names consistently is a Rust fact
      (D9) for the tests.
    - The continuation of a claim-free re-send needs one grant for each slot
      fingerprint ([continuation_law_multi]).  If two request grants share
      a fingerprint, the re-send must carry claims
      ([continuation_law_multi_claimed]).

    ** Reuse audit (revision r2)

    Revision r1 was written before the owner directive of 2026-12-10 to
    search for existing definitions and lemmas before writing new ones.
    Revision r2 is that audit: each definition and lemma of r1 was searched
    for in the formal tree of R (pgmcp) and in the Rocq standard library
    ([Search]).  Two lemmas of r1 restated standard-library lemmas, so r2
    uses those and no longer states its own copies:
    - [no_duplicates_app] was [NoDup_app] of the standard library, with the
      same premises in the same order;
    - [no_duplicates_map_injective] was [FinFun.Injective_map_NoDup]: its
      premise [forall x y, f x = f y -> x = y] is [FinFun.Injective f].
    The formal tree states the second lemma again in packages that the
    lookahead models do not import ([SymbolOnceInjective.nodup_map_inj] and
    [LadderReadingCount.nodup_map_injective], and the generalization
    [PurePackingPreservation.nodup_map_injective_on]); the standard-library
    form needs no new dependency.  No other definition or lemma has an existing statement:
    [replace_nth] has only [Installed.nth_error_replace_nth], and
    [remove_at] and [insert_at] only [Installed.exact_split_rejoin]; design
    23 has [continuation_law] with a premise at every configuration, which
    [continuation_law_resent] weakens to the reached configurations; the
    grant selection, the claims, the admission, the slot roster, the
    breadth-first search and the composite records have no other
    definition.  No statement of a law changes in r2. *)

From Stdlib Require Import List Lia PeanoNat Bool Permutation.
From Stdlib Require Import Sorting.Sorted.
From Stdlib Require Vectors.FinFun.
From RuntimeGrammar Require Import LookaheadBoundedTraces InstalledLookaheadEveryTrace.
Import ListNotations.

Module Bounded := LookaheadBoundedTraces.LookaheadBoundedTraces.
Module Installed := InstalledLookaheadEveryTrace.InstalledLookaheadEveryTrace.
Module Locator := Installed.CompositeLocator.

(** ** Part 1. List lemmas *)

Lemma flat_map_app_split :
  forall (A B : Type) (first second : A -> list B) (items : list A),
    Permutation (flat_map (fun item => first item ++ second item) items)
      (flat_map first items ++ flat_map second items).
Proof.
  intros A B first second items.
  induction items as [|item rest IH]; simpl; [apply Permutation_refl|].
  rewrite <- !app_assoc. apply Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_head; exact IH|].
  apply Permutation_app_swap_app.
Qed.

Lemma flat_map_permutation_pointwise :
  forall (A B : Type) (original replacement : A -> list B) (items : list A),
    (forall item, In item items -> Permutation (original item) (replacement item)) ->
    Permutation (flat_map original items) (flat_map replacement items).
Proof.
  intros A B original replacement items Hsame.
  induction items as [|item rest IH]; simpl; [apply Permutation_refl|].
  apply Permutation_app.
  - apply Hsame. left. reflexivity.
  - apply IH. intros other Hother. apply Hsame. right. exact Hother.
Qed.

Lemma nodup_singleton :
  forall (A : Type) (items : list A) (item : A),
    NoDup items -> In item items ->
    (forall other, In other items -> other = item) ->
    items = [item].
Proof.
  intros A items item Hnodup Hin Hall.
  destruct items as [|first [|second rest]].
  - destruct Hin.
  - rewrite (Hall first (or_introl eq_refl)). reflexivity.
  - exfalso. apply NoDup_cons_iff in Hnodup. destruct Hnodup as [Hfresh _].
    apply Hfresh. left.
    rewrite (Hall first (or_introl eq_refl)).
    rewrite (Hall second (or_intror (or_introl eq_refl))).
    reflexivity.
Qed.

Lemma length_replace_nth :
  forall (A : Type) index (value : A) items,
    length (Installed.replace_nth index value items) = length items.
Proof.
  intros A index. induction index as [|index IH]; intros value [|head tail];
    simpl; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma nth_error_replace_nth_other :
  forall (A : Type) index other (value : A) items,
    other <> index ->
    nth_error (Installed.replace_nth index value items) other =
      nth_error items other.
Proof.
  intros A index. induction index as [|index IH];
    intros other value [|head tail] Hdiffer; simpl; try reflexivity.
  - destruct other as [|other]; [contradiction|reflexivity].
  - destruct other as [|other]; simpl; [reflexivity|].
    apply IH. intros Hsame. apply Hdiffer. subst other. reflexivity.
Qed.

Lemma in_replace_nth :
  forall (A : Type) index (value : A) items item,
    In item (Installed.replace_nth index value items) ->
    item = value \/ In item items.
Proof.
  intros A index. induction index as [|index IH];
    intros value [|head tail] item Hin; simpl in Hin.
  - destruct Hin.
  - destruct Hin as [Hsame|Hin]; [left; symmetry; exact Hsame|].
    right. right. exact Hin.
  - destruct Hin.
  - destruct Hin as [Hsame|Hin]; [right; left; exact Hsame|].
    destruct (IH value tail item Hin) as [Hvalue|Htail];
      [left; exact Hvalue|right; right; exact Htail].
Qed.

(** ** Part 2. Exact split and rejoin at many positions

    [remove_all indexes values] removes the elements at [indexes].  It
    removes the last index first, so with strictly increasing indexes each
    removal leaves the earlier positions in place.  [insert_all] puts the
    picked elements back, the first index first.  The rejoin law holds for
    every list of indexes.  With strictly increasing indexes the picked
    elements are the elements at those positions. *)

Section SplitRejoin.
  Context {A : Type}.

  Lemma remove_at_found :
    forall index (values rest : list A) value,
      Locator.remove_at index values = Some (value, rest) ->
      nth_error values index = Some value.
  Proof.
    induction index as [|index IH]; intros values rest value Hremove;
      destruct values as [|head tail]; simpl in Hremove;
      try discriminate Hremove.
    - injection Hremove as Hvalue _. subst value. reflexivity.
    - destruct (Locator.remove_at index tail) as [[found remaining]|] eqn:Htail;
        [|discriminate Hremove].
      injection Hremove as Hfound _. subst found. simpl.
      exact (IH tail remaining value Htail).
  Qed.

  Lemma remove_at_keeps_lower :
    forall index (values rest : list A) value,
      Locator.remove_at index values = Some (value, rest) ->
      forall position, position < index ->
        nth_error rest position = nth_error values position.
  Proof.
    induction index as [|index IH];
      intros values rest value Hremove position Hbelow; [exfalso; lia|].
    destruct values as [|head tail]; simpl in Hremove; [discriminate Hremove|].
    destruct (Locator.remove_at index tail) as [[found remaining]|] eqn:Htail;
      [|discriminate Hremove].
    injection Hremove as _ Hrest. subst rest.
    destruct position as [|position]; simpl; [reflexivity|].
    apply (IH tail remaining found Htail). lia.
  Qed.

  Lemma remove_at_shrinks :
    forall index (values rest : list A) value,
      Locator.remove_at index values = Some (value, rest) ->
      length values = S (length rest).
  Proof.
    induction index as [|index IH]; intros values rest value Hremove;
      destruct values as [|head tail]; simpl in Hremove;
      try discriminate Hremove.
    - injection Hremove as _ Hrest. subst rest. reflexivity.
    - destruct (Locator.remove_at index tail) as [[found remaining]|] eqn:Htail;
        [|discriminate Hremove].
      injection Hremove as _ Hrest. subst rest. simpl.
      rewrite (IH tail remaining found Htail). reflexivity.
  Qed.

  Lemma remove_at_after_prefix :
    forall (prefix tail : list A) value,
      Locator.remove_at (length prefix) (prefix ++ value :: tail) =
        Some (value, prefix ++ tail).
  Proof.
    induction prefix as [|head prefix IH]; intros tail value; simpl;
      [reflexivity|].
    rewrite IH. reflexivity.
  Qed.

  Fixpoint remove_all (indexes : list nat) (values : list A)
      : option (list A * list A) :=
    match indexes with
    | [] => Some ([], values)
    | index :: later =>
        match remove_all later values with
        | Some (picked, remaining) =>
            match Locator.remove_at index remaining with
            | Some (value, rest) => Some (value :: picked, rest)
            | None => None
            end
        | None => None
        end
    end.

  Fixpoint insert_all (indexes : list nat) (picked rest : list A) : list A :=
    match indexes, picked with
    | index :: later, value :: values =>
        insert_all later values (Locator.insert_at index value rest)
    | _, _ => rest
    end.

  (** Design 25: [multi_split_rejoin] generalizes [exact_split_rejoin] of
      InstalledLookaheadEveryTrace to many positions. *)
  Theorem multi_split_rejoin :
    forall indexes (values picked rest : list A),
      remove_all indexes values = Some (picked, rest) ->
      insert_all indexes picked rest = values.
  Proof.
    induction indexes as [|index later IH]; intros values picked rest Hsplit;
      simpl in Hsplit.
    - injection Hsplit as Hpicked Hrest. subst picked rest. reflexivity.
    - destruct (remove_all later values) as [[found remaining]|] eqn:Hlater;
        [|discriminate Hsplit].
      destruct (Locator.remove_at index remaining) as [[value smaller]|] eqn:Hat;
        [|discriminate Hsplit].
      injection Hsplit as Hpicked Hrest. subst picked rest. simpl.
      rewrite (Locator.exact_split_rejoin A index remaining smaller value Hat).
      exact (IH values found remaining Hlater).
  Qed.

  Lemma remove_all_keeps_lower :
    forall indexes (values picked rest : list A) position,
      Forall (fun index => position < index) indexes ->
      remove_all indexes values = Some (picked, rest) ->
      nth_error rest position = nth_error values position.
  Proof.
    induction indexes as [|index later IH];
      intros values picked rest position Habove Hsplit; simpl in Hsplit.
    - injection Hsplit as _ Hrest. subst rest. reflexivity.
    - apply Forall_cons_iff in Habove. destruct Habove as [Hindex Hlater_above].
      destruct (remove_all later values) as [[found remaining]|] eqn:Hlater;
        [|discriminate Hsplit].
      destruct (Locator.remove_at index remaining) as [[value smaller]|] eqn:Hat;
        [|discriminate Hsplit].
      injection Hsplit as _ Hrest. subst rest.
      rewrite (remove_at_keeps_lower index remaining smaller value Hat position
        Hindex).
      exact (IH values found remaining position Hlater_above Hlater).
  Qed.

  Theorem multi_split_picks_positions :
    forall indexes (values picked rest : list A),
      StronglySorted lt indexes ->
      remove_all indexes values = Some (picked, rest) ->
      Forall2 (fun index value => nth_error values index = Some value)
        indexes picked /\
      length values = length indexes + length rest.
  Proof.
    induction indexes as [|index later IH];
      intros values picked rest Hsorted Hsplit; simpl in Hsplit.
    - injection Hsplit as Hpicked Hrest. subst picked rest.
      split; [constructor|reflexivity].
    - apply StronglySorted_inv in Hsorted. destruct Hsorted as [Hsorted Habove].
      destruct (remove_all later values) as [[found remaining]|] eqn:Hlater;
        [|discriminate Hsplit].
      destruct (Locator.remove_at index remaining) as [[value smaller]|] eqn:Hat;
        [|discriminate Hsplit].
      injection Hsplit as Hpicked Hrest. subst picked rest.
      destruct (IH values found remaining Hsorted Hlater) as [Hfound Hlength].
      split.
      + constructor; [|exact Hfound].
        rewrite <- (remove_all_keeps_lower later values found remaining index
          Habove Hlater).
        exact (remove_at_found index remaining smaller value Hat).
      + rewrite Hlength, (remove_at_shrinks index remaining smaller value Hat).
        simpl. lia.
  Qed.

  Lemma remove_all_suffix :
    forall (suffix prefix : list A),
      remove_all (seq (length prefix) (length suffix)) (prefix ++ suffix) =
        Some (suffix, prefix).
  Proof.
    induction suffix as [|value suffix IH]; intros prefix.
    - simpl. rewrite app_nil_r. reflexivity.
    - cbn [length seq remove_all].
      replace (prefix ++ value :: suffix) with ((prefix ++ [value]) ++ suffix)
        by (rewrite <- app_assoc; reflexivity).
      replace (S (length prefix)) with (length (prefix ++ [value]))
        by (rewrite length_app; simpl; lia).
      rewrite IH. cbv beta iota.
      rewrite (remove_at_after_prefix prefix [] value), app_nil_r.
      reflexivity.
  Qed.
End SplitRejoin.

(** ** Part 3. The EveryTrace search is [grow]

    The search keeps a frontier of nodes.  A node is a trace and the
    configuration at its end.  At each level it expands every node: a
    quiescent node becomes a [Reached] leaf, an aborting edge becomes a
    [Failed] leaf, and a fired edge becomes a child node.  It keeps every
    child.  It has no sleep sets and merges no nodes.  After [bound] levels
    each remaining node becomes a [Reached] leaf. *)

Section EveryTraceSearch.
  Context {Process State Error : Type}.
  Context (steps : State -> list (@Bounded.Edge Process State Error))
          (view : State -> Process).

  Local Notation EdgeT := (@Bounded.Edge Process State Error).
  Local Notation LeafT := (@Bounded.Leaf Process State Error).
  Local Notation NodeT := (list Process * State)%type.

  Definition aborted_leaf (path : list Process) (edge : EdgeT) : list LeafT :=
    match edge with
    | Bounded.Fired _ _ => []
    | Bounded.Aborts error => [Bounded.Failed path error]
    end.

  Definition fired_child (path : list Process) (edge : EdgeT) : list NodeT :=
    match edge with
    | Bounded.Fired label next => [(path ++ label ++ [view next], next)]
    | Bounded.Aborts _ => []
    end.

  Definition node_leaves (node : NodeT) : list LeafT :=
    match steps (snd node) with
    | [] => [Bounded.Reached (fst node) (snd node)]
    | edges => flat_map (aborted_leaf (fst node)) edges
    end.

  Definition node_children (node : NodeT) : list NodeT :=
    flat_map (fired_child (fst node)) (steps (snd node)).

  Fixpoint every_trace (bound : nat) (frontier : list NodeT) : list LeafT :=
    match bound with
    | 0 => map (fun node => Bounded.Reached (fst node) (snd node)) frontier
    | S rest =>
        flat_map node_leaves frontier ++
        every_trace rest (flat_map node_children frontier)
    end.

  Definition node_grow (bound : nat) (node : NodeT) : list LeafT :=
    Bounded.grow steps view bound (fst node) (snd node).

  Lemma edges_split :
    forall rest path edges,
      Permutation
        (flat_map (Bounded.edge_leaves view (Bounded.grow steps view rest) path)
          edges)
        (flat_map (aborted_leaf path) edges ++
         flat_map (node_grow rest) (flat_map (fired_child path) edges)).
  Proof.
    intros rest path edges.
    induction edges as [|edge edges IH]; simpl; [apply Permutation_refl|].
    destruct edge as [label next|error]; simpl.
    - unfold node_grow at 1. simpl.
      eapply Permutation_trans; [apply Permutation_app_head; exact IH|].
      apply Permutation_app_swap_app.
    - apply perm_skip. exact IH.
  Qed.

  Lemma node_grow_succ_split :
    forall rest node,
      Permutation (node_grow (S rest) node)
        (node_leaves node ++ flat_map (node_grow rest) (node_children node)).
  Proof.
    intros rest [path state].
    change (node_grow (S rest) (path, state))
      with (Bounded.grow steps view (S rest) path state).
    unfold node_leaves, node_children. cbn [fst snd].
    destruct (Bounded.steps_cases steps state) as [Hquiet|Henabled].
    - rewrite (Bounded.grow_succ_quiescent steps view rest path state Hquiet).
      rewrite Hquiet. simpl. apply Permutation_refl.
    - rewrite (Bounded.grow_succ_enabled steps view rest path state Henabled).
      destruct (steps state) as [|edge edges]; [congruence|].
      exact (edges_split rest path (edge :: edges)).
  Qed.

  Theorem every_trace_is_grow :
    forall bound frontier,
      Permutation (every_trace bound frontier)
        (flat_map (node_grow bound) frontier).
  Proof.
    induction bound as [|rest IH]; intros frontier.
    - induction frontier as [|node frontier IHfrontier]; simpl;
        [apply Permutation_refl|].
      apply perm_skip. exact IHfrontier.
    - cbn [every_trace].
      eapply Permutation_trans; [apply Permutation_app_head; apply IH|].
      rewrite Bounded.flat_map_flat_map.
      eapply Permutation_trans; [apply Permutation_sym; apply flat_map_app_split|].
      apply flat_map_permutation_pointwise. intros node _.
      apply Permutation_sym. apply node_grow_succ_split.
  Qed.

  (** The search from a subject: saturate, then search from the root pair. *)
  Definition every_trace_explore (saturate : Process -> State + Error)
      (bound : nat) (input : Process) : list LeafT :=
    match saturate input with
    | inl initial => every_trace bound [([input; view initial], initial)]
    | inr error => [Bounded.Failed [input] error]
    end.

  Theorem every_trace_explore_is_explore :
    forall saturate bound input,
      Permutation (every_trace_explore saturate bound input)
        (Bounded.explore saturate steps view bound input).
  Proof.
    intros saturate bound input. unfold every_trace_explore, Bounded.explore.
    destruct (saturate input) as [initial|error].
    - eapply Permutation_trans; [apply every_trace_is_grow|].
      cbn [flat_map]. unfold node_grow. cbn [fst snd]. rewrite app_nil_r.
      apply Permutation_refl.
    - apply Permutation_refl.
  Qed.
End EveryTraceSearch.

(** The order of the search is not the order of [grow], so
    [every_trace_is_grow] states [Permutation], not equality.  In this
    system state 0 fires to 1 and to 2, state 1 fires to 3, and states 2 and
    3 are quiescent.  At bound 2, [grow] lists the leaf of 3 before the leaf
    of 2, and the search lists the leaf of 2 first. *)
Definition order_example_steps (state : nat) : list (@Bounded.Edge nat nat unit) :=
  match state with
  | 0 => [Bounded.Fired [] 1; Bounded.Fired [] 2]
  | 1 => [Bounded.Fired [] 3]
  | _ => []
  end.

Example every_trace_order_differs_from_grow :
  every_trace order_example_steps (fun state => state) 2 [([0], 0)] <>
    flat_map (node_grow order_example_steps (fun state => state) 2) [([0], 0)].
Proof. vm_compute. discriminate. Qed.

(** ** Part 4. Continuation with a re-sent request, and invariants

    [continuation_law_resent] is the design 23 continuation law when the
    re-sent request may differ from the first request ([resend final]), and
    when the re-rooting premise holds only at the reached configurations of
    the first run.  [continuation_law] of LookaheadBoundedTraces needs the
    premise at every configuration, which the composite does not satisfy:
    the request does not accept a configuration whose slot has no grant. *)

Section ResentContinuation.
  Context {Process State Error : Type}.
  Context (steps : State -> list (@Bounded.Edge Process State Error))
          (view : State -> Process).

  Theorem continuation_law_resent :
    forall (saturate : Process -> State + Error)
           (resend : State -> Process -> State + Error) bound extra input,
      (forall trace final,
         In (Bounded.Reached trace final)
           (Bounded.explore saturate steps view bound input) ->
         resend final (view final) = inl final) ->
      Bounded.explore saturate steps view (bound + extra) input =
        flat_map (fun leaf =>
          match leaf with
          | Bounded.Reached trace final =>
              map (Bounded.splice trace)
                (Bounded.explore (resend final) steps view extra
                   (last trace input))
          | Bounded.Failed trace error => [Bounded.Failed trace error]
          end) (Bounded.explore saturate steps view bound input).
  Proof.
    intros saturate resend bound extra input Hreroot.
    destruct (saturate input) as [initial|error] eqn:Hsaturate.
    - rewrite (Bounded.explore_saturated saturate steps view (bound + extra)
        input initial Hsaturate).
      assert (Hexplore : Bounded.explore saturate steps view bound input =
                         Bounded.grow steps view bound [input; view initial]
                           initial)
        by exact (Bounded.explore_saturated saturate steps view bound input
                    initial Hsaturate).
      rewrite Hexplore. rewrite Hexplore in Hreroot.
      rewrite Bounded.grow_compose.
      apply Bounded.flat_map_ext_on_members.
      intros [trace final|trace error] Hin; [|reflexivity].
      simpl.
      rewrite (Bounded.reached_trace_last_is_view steps view bound [input]
        initial trace final input Hin).
      rewrite (Bounded.explore_saturated (resend final) steps view extra
        (view final) final (Hreroot trace final Hin)).
      apply Bounded.grow_from_root_pair.
    - rewrite (Bounded.unsaturable_subject_is_one_failure saturate steps view
        (bound + extra) input error Hsaturate).
      rewrite (Bounded.unsaturable_subject_is_one_failure saturate steps view
        bound input error Hsaturate).
      reflexivity.
  Qed.

  Lemma grow_reached_invariant :
    forall (holds : State -> Prop),
      (forall state label next,
         holds state -> In (Bounded.Fired label next) (steps state) ->
         holds next) ->
      forall bound path state trace final,
        holds state ->
        In (Bounded.Reached trace final)
          (Bounded.grow steps view bound path state) ->
        holds final.
  Proof.
    intros holds Hstep bound.
    induction bound as [|rest IH]; intros path state trace final Hstate Hin.
    - simpl in Hin. destruct Hin as [Hleaf|[]].
      injection Hleaf as _ Hfinal. subst final. exact Hstate.
    - destruct (Bounded.steps_cases steps state) as [Hquiet|Henabled].
      + rewrite (Bounded.grow_succ_quiescent steps view rest path state Hquiet)
          in Hin.
        destruct Hin as [Hleaf|[]].
        injection Hleaf as _ Hfinal. subst final. exact Hstate.
      + rewrite (Bounded.grow_succ_enabled steps view rest path state Henabled)
          in Hin.
        apply in_flat_map in Hin.
        destruct Hin as [[label next|error] [Hedge Hleaf]]; simpl in Hleaf.
        * exact (IH _ next trace final (Hstep state label next Hstate Hedge)
            Hleaf).
        * destruct Hleaf as [Hleaf|[]]. discriminate Hleaf.
  Qed.

  Lemma explore_reached_invariant :
    forall (saturate : Process -> State + Error) (holds : State -> Prop)
           bound input,
      (forall initial, saturate input = inl initial -> holds initial) ->
      (forall state label next,
         holds state -> In (Bounded.Fired label next) (steps state) ->
         holds next) ->
      forall trace final,
        In (Bounded.Reached trace final)
          (Bounded.explore saturate steps view bound input) ->
        holds final.
  Proof.
    intros saturate holds bound input Hinitial Hstep trace final Hin.
    unfold Bounded.explore in Hin.
    destruct (saturate input) as [initial|error] eqn:Hsaturate.
    - exact (grow_reached_invariant holds Hstep bound _ initial trace final
        (Hinitial initial eq_refl) Hin).
    - destruct Hin as [Hleaf|[]]. discriminate Hleaf.
  Qed.
End ResentContinuation.

(** ** Part 5. Grant selection (v4, OQ1)

    A grant is a language handle.  Equal handles count as one grant.  The
    grant of a fingerprint is the one distinct request grant with that
    fingerprint.  With no such grant, or with two different ones, there is
    no grant. *)

Section Grants.
  Context {Handle Fingerprint : Type}.
  Context (handle_fingerprint : Handle -> Fingerprint)
          (handle_eq_dec : forall left right : Handle,
             {left = right} + {left <> right})
          (fingerprint_eq_dec : forall left right : Fingerprint,
             {left = right} + {left <> right}).

  Definition fingerprint_matches (fingerprint : Fingerprint) (handle : Handle)
      : bool :=
    if fingerprint_eq_dec (handle_fingerprint handle) fingerprint
    then true else false.

  Definition matching_grants (grants : list Handle) (fingerprint : Fingerprint)
      : list Handle :=
    nodup handle_eq_dec (filter (fingerprint_matches fingerprint) grants).

  Definition select_grant (grants : list Handle) (fingerprint : Fingerprint)
      : option Handle :=
    match matching_grants grants fingerprint with
    | [handle] => Some handle
    | _ => None
    end.

  Lemma in_matching_grants :
    forall grants fingerprint handle,
      In handle (matching_grants grants fingerprint) <->
      In handle grants /\ handle_fingerprint handle = fingerprint.
  Proof.
    intros grants fingerprint handle. unfold matching_grants.
    rewrite nodup_In, filter_In. unfold fingerprint_matches.
    destruct (fingerprint_eq_dec (handle_fingerprint handle) fingerprint)
      as [Hsame|Hdiffer].
    - split; intros [Hin _]; split; auto.
    - split; intros [Hin Hmatch]; [discriminate Hmatch|contradiction].
  Qed.

  Theorem grant_selects_unique_handle :
    forall grants fingerprint handle,
      select_grant grants fingerprint = Some handle <->
      In handle grants /\ handle_fingerprint handle = fingerprint /\
      (forall other, In other grants -> handle_fingerprint other = fingerprint ->
         other = handle).
  Proof.
    intros grants fingerprint handle. unfold select_grant. split.
    - intros Hselect.
      destruct (matching_grants grants fingerprint) as [|first [|second rest]]
        eqn:Hmatching; try discriminate Hselect.
      injection Hselect as Hfirst. subst first.
      assert (Hin : In handle (matching_grants grants fingerprint))
        by (rewrite Hmatching; left; reflexivity).
      apply in_matching_grants in Hin. destruct Hin as [Hin Hprint].
      split; [exact Hin|]. split; [exact Hprint|].
      intros other Hother Hother_print.
      assert (Hother_in : In other (matching_grants grants fingerprint))
        by (apply in_matching_grants; split; assumption).
      rewrite Hmatching in Hother_in. destruct Hother_in as [Hsame|[]].
      symmetry. exact Hsame.
    - intros [Hin [Hprint Hunique]].
      rewrite (nodup_singleton Handle (matching_grants grants fingerprint) handle).
      + reflexivity.
      + apply NoDup_nodup.
      + apply in_matching_grants. split; assumption.
      + intros other Hother. apply in_matching_grants in Hother.
        destruct Hother as [Hother Hother_print].
        exact (Hunique other Hother Hother_print).
  Qed.

  (** Two different handles for one fingerprint select nothing.  So the
      root of that fingerprint needs a claim, and a Data occurrence of that
      fingerprint is refused. *)
  Corollary ambiguous_fingerprint_selects_nothing :
    forall grants fingerprint first second,
      In first grants -> In second grants -> first <> second ->
      handle_fingerprint first = fingerprint ->
      handle_fingerprint second = fingerprint ->
      select_grant grants fingerprint = None.
  Proof.
    intros grants fingerprint first second Hfirst Hsecond Hdiffer
      Hprint_first Hprint_second.
    destruct (select_grant grants fingerprint) as [handle|] eqn:Hselect;
      [|reflexivity].
    apply grant_selects_unique_handle in Hselect.
    destruct Hselect as [_ [_ Hunique]].
    exfalso. apply Hdiffer.
    rewrite (Hunique first Hfirst Hprint_first).
    rewrite (Hunique second Hsecond Hprint_second).
    reflexivity.
  Qed.

  (** Selection reads only the set of grants. *)
  Corollary select_grant_reads_the_set :
    forall left right fingerprint,
      (forall handle, In handle left <-> In handle right) ->
      select_grant left fingerprint = select_grant right fingerprint.
  Proof.
    intros left right fingerprint Hsame.
    destruct (select_grant left fingerprint) as [handle|] eqn:Hleft.
    - symmetry. apply grant_selects_unique_handle.
      apply grant_selects_unique_handle in Hleft.
      destruct Hleft as [Hin [Hprint Hunique]].
      split; [apply Hsame; exact Hin|]. split; [exact Hprint|].
      intros other Hother Hother_print.
      apply Hunique; [apply Hsame; exact Hother|exact Hother_print].
    - destruct (select_grant right fingerprint) as [handle|] eqn:Hright;
        [|reflexivity].
      apply grant_selects_unique_handle in Hright.
      destruct Hright as [Hin [Hprint Hunique]].
      assert (Hselect : select_grant left fingerprint = Some handle).
      { apply grant_selects_unique_handle.
        split; [apply Hsame; exact Hin|]. split; [exact Hprint|].
        intros other Hother Hother_print.
        apply Hunique; [apply Hsame; exact Hother|exact Hother_print]. }
      rewrite Hselect in Hleft. discriminate Hleft.
  Qed.

  Corollary equal_handles_count_once :
    forall grants handle fingerprint,
      select_grant (handle :: handle :: grants) fingerprint =
        select_grant (handle :: grants) fingerprint.
  Proof.
    intros grants handle fingerprint. apply select_grant_reads_the_set.
    intros other. simpl. tauto.
  Qed.
End Grants.

(** ** Part 6. Slots and the guest roster

    These definitions do not mention the host.  LookaheadLatentActivation
    (model M0e) reuses them for slots that a host step activates. *)

Inductive GuestOutcome (Term Proof GuestError : Type) :=
| GuestFired (proof : Proof) (next : Term)
| GuestAborts (error : GuestError).
Arguments GuestFired {Term Proof GuestError} _ _.
Arguments GuestAborts {Term Proof GuestError} _.

Record Slot (Term Handle : Type) := mkSlot {
  slot_handle : Handle;
  slot_term : Term
}.
Arguments mkSlot {Term Handle} _ _.
Arguments slot_handle {Term Handle} _.
Arguments slot_term {Term Handle} _.

Record SlotEdge (Term Handle Proof GuestError : Type) := mkSlotEdge {
  edge_slot : nat;
  edge_handle : Handle;
  edge_outcome : GuestOutcome Term Proof GuestError
}.
Arguments mkSlotEdge {Term Handle Proof GuestError} _ _ _.
Arguments edge_slot {Term Handle Proof GuestError} _.
Arguments edge_handle {Term Handle Proof GuestError} _.
Arguments edge_outcome {Term Handle Proof GuestError} _.

Lemma slot_eta :
  forall (Term Handle : Type) (slot : Slot Term Handle),
    mkSlot (slot_handle slot) (slot_term slot) = slot.
Proof. intros Term Handle [handle term]. reflexivity. Qed.

Section GuestRoster.
  Context {Term Handle Proof GuestError : Type}.
  Context (guest_edges : Handle -> Term ->
             list (GuestOutcome Term Proof GuestError)).

  Local Notation SlotT := (Slot Term Handle).
  Local Notation SlotEdgeT := (SlotEdge Term Handle Proof GuestError).

  (** The roster of each slot under its own handle, in locator order. *)
  Fixpoint slot_roster_from (offset : nat) (slots : list SlotT)
      : list SlotEdgeT :=
    match slots with
    | [] => []
    | slot :: later =>
        map (mkSlotEdge offset (slot_handle slot))
          (guest_edges (slot_handle slot) (slot_term slot)) ++
        slot_roster_from (S offset) later
    end.

  Definition slot_roster (slots : list SlotT) : list SlotEdgeT :=
    slot_roster_from 0 slots.

  Lemma in_slot_roster_from :
    forall slots offset edge,
      In edge (slot_roster_from offset slots) <->
      exists index slot outcome,
        nth_error slots index = Some slot /\
        edge = mkSlotEdge (offset + index) (slot_handle slot) outcome /\
        In outcome (guest_edges (slot_handle slot) (slot_term slot)).
  Proof.
    induction slots as [|slot later IH]; intros offset edge; simpl.
    - split; [intros []|].
      intros [index [slot [outcome [Hnth _]]]].
      rewrite nth_error_nil in Hnth. discriminate Hnth.
    - rewrite in_app_iff, in_map_iff, IH. split.
      + intros [[outcome [Hedge Hin]]|
                [index [found [outcome [Hnth [Hedge Hin]]]]]].
        * exists 0, slot, outcome. split; [reflexivity|].
          split; [rewrite Nat.add_0_r; symmetry; exact Hedge|exact Hin].
        * exists (S index), found, outcome. split; [exact Hnth|].
          split; [rewrite Hedge; f_equal; lia|exact Hin].
      + intros [[|index] [found [outcome [Hnth [Hedge Hin]]]]];
          simpl in Hnth.
        * left. injection Hnth as Hfound. subst found.
          exists outcome. split; [rewrite Hedge, Nat.add_0_r; reflexivity|].
          exact Hin.
        * right. exists index, found, outcome. split; [exact Hnth|].
          split; [rewrite Hedge; f_equal; lia|exact Hin].
  Qed.

  Lemma slot_roster_from_length :
    forall slots offset,
      length (slot_roster_from offset slots) =
        list_sum (map (fun slot =>
          length (guest_edges (slot_handle slot) (slot_term slot))) slots).
  Proof.
    induction slots as [|slot later IH]; intros offset; simpl; [reflexivity|].
    rewrite length_app, length_map, IH. reflexivity.
  Qed.

  Lemma slot_roster_from_no_duplicates :
    forall slots offset,
      (forall slot, In slot slots ->
         NoDup (guest_edges (slot_handle slot) (slot_term slot))) ->
      NoDup (slot_roster_from offset slots).
  Proof.
    induction slots as [|slot later IH]; intros offset Hnodup; simpl;
      [constructor|].
    apply NoDup_app.
    - apply FinFun.Injective_map_NoDup;
        [|apply Hnodup; left; reflexivity].
      intros left right Hsame. congruence.
    - apply IH. intros other Hother. apply Hnodup. right. exact Hother.
    - intros edge Hfirst Hlater.
      apply in_map_iff in Hfirst. destruct Hfirst as [outcome [Hedge _]].
      apply in_slot_roster_from in Hlater.
      destruct Hlater as [index [found [other [_ [Hother _]]]]].
      rewrite <- Hedge in Hother.
      apply (f_equal edge_slot) in Hother. simpl in Hother. lia.
  Qed.

  (** The canonical insert of an activated slot (model M0e).  [position]
      is the comparator of the published composite.  The insert keeps every
      slot, whatever the comparator returns. *)
  Definition canonical_insert (position : list SlotT -> SlotT -> nat)
      (slots : list SlotT) (slot : SlotT) : list SlotT :=
    Locator.insert_at (Nat.min (position slots slot) (length slots)) slot slots.

  Fixpoint canonical_insert_all (position : list SlotT -> SlotT -> nat)
      (slots : list SlotT) (added : list SlotT) : list SlotT :=
    match added with
    | [] => slots
    | slot :: later =>
        canonical_insert_all position (canonical_insert position slots slot) later
    end.
End GuestRoster.

Lemma insert_at_permutation :
  forall (A : Type) index (item : A) items,
    index <= length items ->
    Permutation (Locator.insert_at index item items) (item :: items).
Proof.
  intros A index. induction index as [|index IH];
    intros item [|head tail] Hbound; simpl in *.
  - apply Permutation_refl.
  - apply Permutation_refl.
  - exfalso. lia.
  - eapply Permutation_trans; [apply perm_skip; apply IH; lia|].
    apply perm_swap.
Qed.

Lemma canonical_insert_permutation :
  forall (Term Handle : Type) position (slots : list (Slot Term Handle)) slot,
    Permutation (canonical_insert position slots slot) (slot :: slots).
Proof.
  intros Term Handle position slots slot. unfold canonical_insert.
  apply insert_at_permutation. apply Nat.le_min_r.
Qed.

Lemma canonical_insert_all_permutation :
  forall (Term Handle : Type) position (added slots : list (Slot Term Handle)),
    Permutation (canonical_insert_all position slots added) (added ++ slots).
Proof.
  intros Term Handle position added.
  induction added as [|slot later IH]; intros slots; simpl;
    [apply Permutation_refl|].
  eapply Permutation_trans; [apply IH|].
  eapply Permutation_trans;
    [apply Permutation_app_head; apply canonical_insert_permutation|].
  apply Permutation_sym. apply Permutation_middle.
Qed.

(** ** Part 7. The composite configuration and its admission *)

Record Par (Body Expr : Type) := mkPar {
  par_body : Body;
  par_exprs : list Expr
}.
Arguments mkPar {Body Expr} _ _.
Arguments par_body {Body Expr} _.
Arguments par_exprs {Body Expr} _.

(** [Par::append] of the models crate concatenates each field. *)
Definition par_append_exprs {Body Expr : Type} (par : Par Body Expr)
    (exprs : list Expr) : Par Body Expr :=
  mkPar (par_body par) (par_exprs par ++ exprs).

Lemma par_eta :
  forall (Body Expr : Type) (par : Par Body Expr),
    mkPar (par_body par) (par_exprs par) = par.
Proof. intros Body Expr [body exprs]. reflexivity. Qed.

Record Configuration (Host Term Handle : Type) := mkConfiguration {
  configuration_host : Host;
  configuration_slots : list (Slot Term Handle)
}.
Arguments mkConfiguration {Host Term Handle} _ _.
Arguments configuration_host {Host Term Handle} _.
Arguments configuration_slots {Host Term Handle} _.

(** A v4 claim [[["expr", position], grant, category, context]]. *)
Record Claim (Handle Category : Type) := mkClaim {
  claim_position : nat;
  claim_grant : Handle;
  claim_category : Category;
  claim_context : nat
}.
Arguments mkClaim {Handle Category} _ _ _ _.
Arguments claim_position {Handle Category} _.
Arguments claim_grant {Handle Category} _.
Arguments claim_category {Handle Category} _.
Arguments claim_context {Handle Category} _.

Inductive AdmissionError (Fingerprint : Type) :=
| ClaimsMalformed
| ClaimRefused (position : nat)
| RootGrantNotUnique (position : nat)
| SlotLacksRights (position : nat)
| DataGrantNotUnique (fingerprint : Fingerprint)
| DataGrantNotLive (fingerprint : Fingerprint)
| SplitRefused.
Arguments ClaimsMalformed {Fingerprint}.
Arguments ClaimRefused {Fingerprint} _.
Arguments RootGrantNotUnique {Fingerprint} _.
Arguments SlotLacksRights {Fingerprint} _.
Arguments DataGrantNotUnique {Fingerprint} _.
Arguments DataGrantNotLive {Fingerprint} _.
Arguments SplitRefused {Fingerprint}.

Inductive Failure (Fingerprint HostError GuestError : Type) :=
| AdmissionRefused (reason : AdmissionError Fingerprint)
| HostSaturationFailed (error : HostError)
| HostCommFailed (error : HostError)
| GuestRewriteFailed (slot : nat) (error : GuestError).
Arguments AdmissionRefused {Fingerprint HostError GuestError} _.
Arguments HostSaturationFailed {Fingerprint HostError GuestError} _.
Arguments HostCommFailed {Fingerprint HostError GuestError} _.
Arguments GuestRewriteFailed {Fingerprint HostError GuestError} _ _.

Inductive RosterEdge (Host HostError Term Handle Proof GuestError : Type) :=
| HostEdge (outcome : Host + HostError)
| GuestEdge (edge : SlotEdge Term Handle Proof GuestError).
Arguments HostEdge {Host HostError Term Handle Proof GuestError} _.
Arguments GuestEdge {Host HostError Term Handle Proof GuestError} _.

Section MultiSlot.
  Context {Host Body Expr Term Handle Fingerprint Category Proof HostError
           GuestError : Type}.

  Local Notation ParT := (Par Body Expr).
  Local Notation SlotT := (Slot Term Handle).
  Local Notation ConfigurationT := (Configuration Host Term Handle).
  Local Notation ClaimT := (Claim Handle Category).
  Local Notation AdmissionErrorT := (AdmissionError Fingerprint).
  Local Notation FailureT := (Failure Fingerprint HostError GuestError).
  Local Notation OutcomeT := (GuestOutcome Term Proof GuestError).
  Local Notation RosterEdgeT :=
    (RosterEdge Host HostError Term Handle Proof GuestError).
  Local Notation EdgeT := (@Bounded.Edge ParT ConfigurationT FailureT).
  Local Notation LeafT := (@Bounded.Leaf ParT ConfigurationT FailureT).

  (** The host semantics (RSpace, D9). *)
  Context (reify : Host -> ParT)
          (host_saturate : ParT -> Host + HostError)
          (host_edges : Host -> list (Host + HostError)).
  (** The reflected codec. *)
  Context (flt_root : Expr -> option Term)
          (slot_expr : Term -> Expr)
          (term_fingerprint : Term -> Fingerprint)
          (term_category : Term -> Category).
  (** Handles and their registry state for one request. *)
  Context (handle_fingerprint : Handle -> Fingerprint)
          (handle_eq_dec : forall left right : Handle,
             {left = right} + {left <> right})
          (fingerprint_eq_dec : forall left right : Fingerprint,
             {left = right} + {left <> right})
          (category_eq_dec : forall left right : Category,
             {left = right} + {left <> right})
          (grant_live : Handle -> bool)
          (grant_reduce : Handle -> bool).
  (** The fingerprints of the Data occurrences of a host part (the scan of
      LookaheadOccurrencePaths, class [Data]). *)
  Context (data_fingerprints : ParT -> list Fingerprint).
  (** The kernel roster of one slot under one handle, and the proof marker. *)
  Context (guest_edges : Handle -> Term -> list OutcomeT)
          (guest_marker : Locator.Locator -> Handle -> Proof -> ParT).

  (** The codec decodes what it encodes, and its encoding is canonical. *)
  Hypothesis flt_root_slot_expr :
    forall term, flt_root (slot_expr term) = Some term.
  Hypothesis slot_expr_flt_root :
    forall expr term, flt_root expr = Some term -> slot_expr term = expr.
  (** M0b scope: a reified host holds no top-level root.  Host steps that
      put a root in process position are latent activation, which
      LookaheadLatentActivation models. *)
  Hypothesis reify_holds_no_root :
    forall host expr, In expr (par_exprs (reify host)) -> flt_root expr = None.
  (** A saturated host and a COMM successor saturate to themselves. *)
  Hypothesis saturated_host_is_fixed :
    forall part host,
      host_saturate part = inl host -> host_saturate (reify host) = inl host.
  Hypothesis host_edge_is_saturated :
    forall host next,
      In (inl next) (host_edges host) -> host_saturate (reify next) = inl next.
  (** The reserved FLT tags are unforgeable (ruling 9290): host steps make
      no Data occurrence with a new fingerprint. *)
  Hypothesis saturation_forges_no_data :
    forall part host fingerprint,
      host_saturate part = inl host ->
      In fingerprint (data_fingerprints (reify host)) ->
      In fingerprint (data_fingerprints part).
  Hypothesis host_edge_forges_no_data :
    forall host next fingerprint,
      In (inl next) (host_edges host) ->
      In fingerprint (data_fingerprints (reify next)) ->
      In fingerprint (data_fingerprints (reify host)).
  (** A guest rewrite keeps the language and the sort of the term. *)
  Hypothesis guest_rewrite_keeps_language :
    forall handle term proof next,
      In (GuestFired proof next) (guest_edges handle term) ->
      term_fingerprint next = term_fingerprint term /\
      term_category next = term_category term.

  Local Notation select :=
    (select_grant handle_fingerprint handle_eq_dec fingerprint_eq_dec).

  (** *** The public configuration *)

  Definition slot_rights (handle : Handle) : bool :=
    grant_live handle && grant_reduce handle.

  Definition host_expr_count (host : Host) : nat :=
    length (par_exprs (reify host)).

  Definition slot_exprs (slots : list SlotT) : list Expr :=
    map (fun slot => slot_expr (slot_term slot)) slots.

  Definition view (configuration : ConfigurationT) : ParT :=
    par_append_exprs (reify (configuration_host configuration))
      (slot_exprs (configuration_slots configuration)).

  Definition slot_locator (configuration : ConfigurationT) (index : nat)
      : Locator.Locator :=
    Locator.TopLevelExpr
      (host_expr_count (configuration_host configuration) + index).

  (** *** Admission *)

  Fixpoint roots_from (offset : nat) (exprs : list Expr) : list (nat * Term) :=
    match exprs with
    | [] => []
    | expr :: later =>
        match flt_root expr with
        | Some term => (offset, term) :: roots_from (S offset) later
        | None => roots_from (S offset) later
        end
    end.

  Definition top_level_roots (subject : ParT) : list (nat * Term) :=
    roots_from 0 (par_exprs subject).

  Definition claim_at (claims : list ClaimT) (position : nat) : option ClaimT :=
    find (fun claim => Nat.eqb (claim_position claim) position) claims.

  Definition claim_names_root (roots : list (nat * Term)) (claim : ClaimT)
      : bool :=
    existsb (fun root => Nat.eqb (fst root) (claim_position claim)) roots.

  (** v3 and v4: claim positions increase strictly, and each claim names a
      top-level root. *)
  Definition claims_well_placed (claims : list ClaimT)
      (roots : list (nat * Term)) : bool :=
    Installed.increasing_orders (map claim_position claims) &&
    forallb (claim_names_root roots) claims.

  Definition claimed_grant (grants : list Handle) (claim : ClaimT)
      (position : nat) (term : Term) : Handle + AdmissionErrorT :=
    if Nat.eqb (claim_context claim) 0 then
      if in_dec handle_eq_dec (claim_grant claim) grants then
        if fingerprint_eq_dec (handle_fingerprint (claim_grant claim))
             (term_fingerprint term) then
          if category_eq_dec (claim_category claim) (term_category term)
          then inl (claim_grant claim)
          else inr (ClaimRefused position)
        else inr (ClaimRefused position)
      else inr (ClaimRefused position)
    else inr (ClaimRefused position).

  Definition root_grant (grants : list Handle) (claims : list ClaimT)
      (position : nat) (term : Term) : Handle + AdmissionErrorT :=
    match claim_at claims position with
    | Some claim => claimed_grant grants claim position term
    | None =>
        match select grants (term_fingerprint term) with
        | Some handle => inl handle
        | None => inr (RootGrantNotUnique position)
        end
    end.

  Definition accept_root (grants : list Handle) (claims : list ClaimT)
      (root : nat * Term) : SlotT + AdmissionErrorT :=
    match root_grant grants claims (fst root) (snd root) with
    | inl handle =>
        if slot_rights handle then inl (mkSlot handle (snd root))
        else inr (SlotLacksRights (fst root))
    | inr reason => inr reason
    end.

  Fixpoint accept_roots (grants : list Handle) (claims : list ClaimT)
      (roots : list (nat * Term)) : list SlotT + AdmissionErrorT :=
    match roots with
    | [] => inl []
    | root :: later =>
        match accept_root grants claims root with
        | inl slot =>
            match accept_roots grants claims later with
            | inl slots => inl (slot :: slots)
            | inr reason => inr reason
            end
        | inr reason => inr reason
        end
    end.

  Fixpoint check_data (grants : list Handle) (fingerprints : list Fingerprint)
      : option AdmissionErrorT :=
    match fingerprints with
    | [] => None
    | fingerprint :: later =>
        match select grants fingerprint with
        | Some handle =>
            if grant_live handle then check_data grants later
            else Some (DataGrantNotLive fingerprint)
        | None => Some (DataGrantNotUnique fingerprint)
        end
    end.

  Definition accept_subject (grants : list Handle) (claims : list ClaimT)
      (subject : ParT) : ConfigurationT + FailureT :=
    if claims_well_placed claims (top_level_roots subject) then
      match accept_roots grants claims (top_level_roots subject) with
      | inr reason => inr (AdmissionRefused reason)
      | inl slots =>
          match remove_all (map fst (top_level_roots subject))
                  (par_exprs subject) with
          | None => inr (AdmissionRefused SplitRefused)
          | Some (_, host_exprs) =>
              match check_data grants
                      (data_fingerprints (mkPar (par_body subject) host_exprs))
              with
              | Some reason => inr (AdmissionRefused reason)
              | None =>
                  match host_saturate (mkPar (par_body subject) host_exprs) with
                  | inl host => inl (mkConfiguration host slots)
                  | inr error => inr (HostSaturationFailed error)
                  end
              end
          end
      end
    else inr (AdmissionRefused ClaimsMalformed).

  (** *** Steps *)

  Definition multi_roster (configuration : ConfigurationT) : list RosterEdgeT :=
    map HostEdge (host_edges (configuration_host configuration)) ++
    map GuestEdge (slot_roster guest_edges (configuration_slots configuration)).

  Definition fire (configuration : ConfigurationT) (edge : RosterEdgeT) : EdgeT :=
    match edge with
    | HostEdge (inl next) =>
        Bounded.Fired [] (mkConfiguration next (configuration_slots configuration))
    | HostEdge (inr error) => Bounded.Aborts (HostCommFailed error)
    | GuestEdge (mkSlotEdge index handle (GuestFired proof next)) =>
        Bounded.Fired [guest_marker (slot_locator configuration index) handle proof]
          (mkConfiguration (configuration_host configuration)
             (Installed.replace_nth index (mkSlot handle next)
                (configuration_slots configuration)))
    | GuestEdge (mkSlotEdge index _ (GuestAborts error)) =>
        Bounded.Aborts (GuestRewriteFailed index error)
    end.

  Definition multi_steps (configuration : ConfigurationT) : list EdgeT :=
    map (fire configuration) (multi_roster configuration).

  (** [x!(subject)[bound]] with v4 grants and claims. *)
  Definition lookahead (grants : list Handle) (claims : list ClaimT)
      (bound : nat) (subject : ParT) : list LeafT :=
    Bounded.explore (accept_subject grants claims) multi_steps view bound subject.

  (** The breadth-first EveryTrace search of the same request. *)
  Definition every_trace_lookahead (grants : list Handle) (claims : list ClaimT)
      (bound : nat) (subject : ParT) : list LeafT :=
    every_trace_explore multi_steps view (accept_subject grants claims) bound subject.

  (** *** The roster *)

  Theorem roster_is_union :
    forall configuration edge,
      In edge (multi_roster configuration) <->
      (exists outcome,
         edge = HostEdge outcome /\
         In outcome (host_edges (configuration_host configuration))) \/
      (exists index slot outcome,
         nth_error (configuration_slots configuration) index = Some slot /\
         edge = GuestEdge (mkSlotEdge index (slot_handle slot) outcome) /\
         In outcome (guest_edges (slot_handle slot) (slot_term slot))).
  Proof.
    intros configuration edge. unfold multi_roster.
    rewrite in_app_iff, in_map_iff, in_map_iff. split.
    - intros [[outcome [Hedge Hin]]|[slot_edge [Hedge Hin]]].
      + left. exists outcome. split; [symmetry; exact Hedge|exact Hin].
      + right. unfold slot_roster in Hin. apply in_slot_roster_from in Hin.
        destruct Hin as [index [slot [outcome [Hnth [Hslot_edge Hin]]]]].
        exists index, slot, outcome. split; [exact Hnth|]. split; [|exact Hin].
        rewrite <- Hedge, Hslot_edge. reflexivity.
    - intros [[outcome [Hedge Hin]]|
              [index [slot [outcome [Hnth [Hedge Hin]]]]]].
      + left. exists outcome. split; [symmetry; exact Hedge|exact Hin].
      + right. exists (mkSlotEdge index (slot_handle slot) outcome).
        split; [symmetry; exact Hedge|].
        unfold slot_roster. apply in_slot_roster_from.
        exists index, slot, outcome. split; [exact Hnth|].
        split; [reflexivity|exact Hin].
  Qed.

  Theorem roster_lists_each_proof_once :
    forall configuration,
      length (multi_roster configuration) =
        length (host_edges (configuration_host configuration)) +
        list_sum (map (fun slot =>
          length (guest_edges (slot_handle slot) (slot_term slot)))
          (configuration_slots configuration)) /\
      (NoDup (host_edges (configuration_host configuration)) ->
       (forall slot, In slot (configuration_slots configuration) ->
          NoDup (guest_edges (slot_handle slot) (slot_term slot))) ->
       NoDup (multi_roster configuration)).
  Proof.
    intros configuration. split.
    - unfold multi_roster, slot_roster.
      rewrite length_app, !length_map, slot_roster_from_length. reflexivity.
    - intros Hhost Hguest. unfold multi_roster. apply NoDup_app.
      + apply FinFun.Injective_map_NoDup; [|exact Hhost].
        intros left right Hsame. congruence.
      + apply FinFun.Injective_map_NoDup.
        * intros left right Hsame. congruence.
        * unfold slot_roster. apply slot_roster_from_no_duplicates. exact Hguest.
      + intros edge Hhost_edge Hguest_edge.
        apply in_map_iff in Hhost_edge. destruct Hhost_edge as [outcome [Hedge _]].
        apply in_map_iff in Hguest_edge.
        destruct Hguest_edge as [slot_edge [Hslot _]].
        rewrite <- Hedge in Hslot. discriminate Hslot.
  Qed.

  (** Each fired edge of [multi_steps] is a host COMM or one guest rewrite. *)
  Lemma multi_step_cases :
    forall configuration label successor,
      In (Bounded.Fired label successor) (multi_steps configuration) ->
      (label = [] /\
       configuration_slots successor = configuration_slots configuration /\
       In (inl (configuration_host successor))
         (host_edges (configuration_host configuration))) \/
      (exists index before proof next,
         nth_error (configuration_slots configuration) index = Some before /\
         In (GuestFired proof next)
           (guest_edges (slot_handle before) (slot_term before)) /\
         label = [guest_marker (slot_locator configuration index)
                    (slot_handle before) proof] /\
         successor =
           mkConfiguration (configuration_host configuration)
             (Installed.replace_nth index (mkSlot (slot_handle before) next)
                (configuration_slots configuration))).
  Proof.
    intros configuration label successor Hin.
    unfold multi_steps in Hin. apply in_map_iff in Hin.
    destruct Hin as [edge [Hfire Hedge]].
    apply roster_is_union in Hedge.
    destruct Hedge as [[outcome [Hedge Hhost]]|
                       [index [before [outcome [Hnth [Hedge Hguest]]]]]];
      subst edge.
    - destruct outcome as [next|error]; simpl in Hfire; [|discriminate Hfire].
      injection Hfire as Hlabel Hsuccessor. subst label successor.
      left. simpl. split; [reflexivity|]. split; [reflexivity|exact Hhost].
    - destruct outcome as [proof next|error]; simpl in Hfire;
        [|discriminate Hfire].
      injection Hfire as Hlabel Hsuccessor. subst label successor.
      right. exists index, before, proof, next.
      split; [exact Hnth|]. split; [exact Hguest|].
      split; reflexivity.
  Qed.

  Theorem host_step_preserves_slots :
    forall configuration outcome label successor,
      In (HostEdge outcome) (multi_roster configuration) ->
      fire configuration (HostEdge outcome) = Bounded.Fired label successor ->
      label = [] /\
      configuration_slots successor = configuration_slots configuration /\
      outcome = inl (configuration_host successor) /\
      In (inl (configuration_host successor))
        (host_edges (configuration_host configuration)).
  Proof.
    intros configuration outcome label successor Hin Hfire.
    apply roster_is_union in Hin.
    destruct Hin as [[found [Hedge Hhost]]|
                     [index [slot [guest [_ [Hedge _]]]]]];
      [|discriminate Hedge].
    injection Hedge as Hfound. subst found.
    destruct outcome as [next|error]; simpl in Hfire; [|discriminate Hfire].
    injection Hfire as Hlabel Hsuccessor. subst label successor.
    simpl. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|exact Hhost].
  Qed.

  (** Design 25: [guest_step_frame] extends
      [guest_fire_preserves_owner_sort_and_host] of
      InstalledLookaheadEveryTrace to many slots. *)
  Theorem guest_step_frame :
    forall configuration index handle outcome label successor,
      In (GuestEdge (mkSlotEdge index handle outcome))
        (multi_roster configuration) ->
      fire configuration (GuestEdge (mkSlotEdge index handle outcome)) =
        Bounded.Fired label successor ->
      exists before proof next,
        outcome = GuestFired proof next /\
        nth_error (configuration_slots configuration) index = Some before /\
        handle = slot_handle before /\
        nth_error (configuration_slots successor) index =
          Some (mkSlot (slot_handle before) next) /\
        term_fingerprint next = term_fingerprint (slot_term before) /\
        term_category next = term_category (slot_term before) /\
        configuration_host successor = configuration_host configuration /\
        length (configuration_slots successor) =
          length (configuration_slots configuration) /\
        (forall other, other <> index ->
           nth_error (configuration_slots successor) other =
             nth_error (configuration_slots configuration) other).
  Proof.
    intros configuration index handle outcome label successor Hin Hfire.
    apply roster_is_union in Hin.
    destruct Hin as [[host_outcome [Hedge _]]|
                     [found_index [before [found_outcome
                       [Hnth [Hedge Hguest]]]]]];
      [discriminate Hedge|].
    injection Hedge as Hindex Hhandle Houtcome.
    subst found_index handle found_outcome.
    destruct outcome as [proof next|error]; simpl in Hfire;
      [|discriminate Hfire].
    injection Hfire as Hlabel Hsuccessor. subst label successor.
    destruct (guest_rewrite_keeps_language _ _ _ _ Hguest)
      as [Hprint Hcategory].
    exists before, proof, next. cbn [configuration_slots configuration_host].
    split; [reflexivity|]. split; [exact Hnth|]. split; [reflexivity|].
    split; [exact (Installed.nth_error_replace_nth _ _ _ before _ Hnth)|].
    split; [exact Hprint|]. split; [exact Hcategory|].
    split; [reflexivity|]. split; [apply length_replace_nth|].
    intros other Hother. apply nth_error_replace_nth_other. exact Hother.
  Qed.

  Theorem slot_dispatch_under_own_handle :
    forall configuration index handle outcome slot,
      In (GuestEdge (mkSlotEdge index handle outcome))
        (multi_roster configuration) ->
      nth_error (configuration_slots configuration) index = Some slot ->
      handle = slot_handle slot /\
      In outcome (guest_edges (slot_handle slot) (slot_term slot)) /\
      (forall proof next,
         outcome = GuestFired proof next ->
         exists successor,
           fire configuration (GuestEdge (mkSlotEdge index handle outcome)) =
             Bounded.Fired
               [guest_marker (slot_locator configuration index)
                  (slot_handle slot) proof] successor).
  Proof.
    intros configuration index handle outcome slot Hin Hnth.
    apply roster_is_union in Hin.
    destruct Hin as [[host_outcome [Hedge _]]|
                     [found_index [found [found_outcome
                       [Hfound [Hedge Hguest]]]]]];
      [discriminate Hedge|].
    injection Hedge as Hindex Hhandle Houtcome.
    subst found_index found_outcome.
    rewrite Hnth in Hfound. injection Hfound as Hfound. subst found.
    split; [exact Hhandle|]. split; [exact Hguest|].
    intros proof next Hfired. subst outcome handle. simpl.
    eexists. reflexivity.
  Qed.

  (** *** EveryTrace *)

  Theorem every_trace_multi :
    forall grants claims bound subject,
      Permutation (every_trace_lookahead grants claims bound subject)
        (lookahead grants claims bound subject).
  Proof.
    intros grants claims bound subject.
    apply every_trace_explore_is_explore.
  Qed.

  Theorem zero_bound_returns_accepted_composite :
    forall grants claims subject configuration,
      accept_subject grants claims subject = inl configuration ->
      lookahead grants claims 0 subject =
        [Bounded.Reached [subject; view configuration] configuration].
  Proof.
    intros grants claims subject configuration Haccept. unfold lookahead.
    exact (Bounded.zero_bound_is_one_saturated_trace (accept_subject grants claims)
      multi_steps view subject configuration Haccept).
  Qed.

  Theorem inadmissible_subject_is_one_failure :
    forall grants claims bound subject failure,
      accept_subject grants claims subject = inr failure ->
      lookahead grants claims bound subject =
        [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject failure Haccept. unfold lookahead.
    exact (Bounded.unsaturable_subject_is_one_failure (accept_subject grants claims)
      multi_steps view bound subject failure Haccept).
  Qed.

  (** *** Facts about admission *)

  Lemma accept_success :
    forall grants claims subject configuration,
      accept_subject grants claims subject = inl configuration ->
      exists slots picked host_exprs host,
        claims_well_placed claims (top_level_roots subject) = true /\
        accept_roots grants claims (top_level_roots subject) = inl slots /\
        remove_all (map fst (top_level_roots subject)) (par_exprs subject) =
          Some (picked, host_exprs) /\
        check_data grants
          (data_fingerprints (mkPar (par_body subject) host_exprs)) = None /\
        host_saturate (mkPar (par_body subject) host_exprs) = inl host /\
        configuration = mkConfiguration host slots.
  Proof.
    intros grants claims subject configuration Haccept. unfold accept_subject in Haccept.
    destruct (claims_well_placed claims (top_level_roots subject)) eqn:Hplaced;
      [|discriminate Haccept].
    destruct (accept_roots grants claims (top_level_roots subject))
      as [slots|reason] eqn:Hroots; [|discriminate Haccept].
    destruct (remove_all (map fst (top_level_roots subject)) (par_exprs subject))
      as [[picked host_exprs]|] eqn:Hsplit; [|discriminate Haccept].
    destruct (check_data grants
                (data_fingerprints (mkPar (par_body subject) host_exprs)))
      as [reason|] eqn:Hdata; [discriminate Haccept|].
    destruct (host_saturate (mkPar (par_body subject) host_exprs))
      as [host|error] eqn:Hsaturate; [|discriminate Haccept].
    injection Haccept as Hconfiguration.
    exists slots, picked, host_exprs, host.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hdata|]. split; [exact Hsaturate|].
    symmetry. exact Hconfiguration.
  Qed.

  Lemma accept_roots_pointwise :
    forall grants claims roots slots,
      accept_roots grants claims roots = inl slots ->
      length slots = length roots /\
      (forall index root slot,
         nth_error roots index = Some root ->
         nth_error slots index = Some slot ->
         accept_root grants claims root = inl slot).
  Proof.
    intros grants claims roots.
    induction roots as [|root later IH]; intros slots Haccept; simpl in Haccept.
    - injection Haccept as Hslots. subst slots. split; [reflexivity|].
      intros index root slot Hroot. rewrite nth_error_nil in Hroot.
      discriminate Hroot.
    - destruct (accept_root grants claims root) as [slot|reason] eqn:Hroot;
        [|discriminate Haccept].
      destruct (accept_roots grants claims later) as [found|reason] eqn:Hlater;
        [|discriminate Haccept].
      injection Haccept as Hslots. subst slots.
      destruct (IH found eq_refl) as [Hlength Hpoint].
      split; [simpl; rewrite Hlength; reflexivity|].
      intros [|index] other other_slot Hother Hother_slot;
        simpl in Hother, Hother_slot.
      + injection Hother as Hother. injection Hother_slot as Hother_slot.
        subst other other_slot. exact Hroot.
      + exact (Hpoint index other other_slot Hother Hother_slot).
  Qed.

  Lemma accept_roots_from_pointwise :
    forall grants claims roots slots,
      length slots = length roots ->
      (forall index root slot,
         nth_error roots index = Some root ->
         nth_error slots index = Some slot ->
         accept_root grants claims root = inl slot) ->
      accept_roots grants claims roots = inl slots.
  Proof.
    intros grants claims roots.
    induction roots as [|root later IH]; intros slots Hlength Hpoint.
    - destruct slots as [|slot rest]; [reflexivity|discriminate Hlength].
    - destruct slots as [|slot rest]; [discriminate Hlength|]. simpl.
      rewrite (Hpoint 0 root slot eq_refl eq_refl).
      rewrite (IH rest).
      + reflexivity.
      + simpl in Hlength. injection Hlength as Hlength. exact Hlength.
      + intros index other other_slot Hother Hother_slot.
        exact (Hpoint (S index) other other_slot Hother Hother_slot).
  Qed.

  Lemma accept_root_spec :
    forall grants claims position term slot,
      accept_root grants claims (position, term) = inl slot ->
      slot_term slot = term /\
      slot_rights (slot_handle slot) = true /\
      In (slot_handle slot) grants /\
      handle_fingerprint (slot_handle slot) = term_fingerprint term /\
      match claim_at claims position with
      | Some claim =>
          slot_handle slot = claim_grant claim /\
          claim_context claim = 0 /\
          claim_category claim = term_category term
      | None => select grants (term_fingerprint term) = Some (slot_handle slot)
      end.
  Proof.
    intros grants claims position term slot Haccept.
    unfold accept_root, root_grant in Haccept. cbn [fst snd] in Haccept.
    destruct (claim_at claims position) as [claim|] eqn:Hclaim.
    - unfold claimed_grant in Haccept.
      destruct (Nat.eqb (claim_context claim) 0) eqn:Hcontext;
        [|discriminate Haccept].
      destruct (in_dec handle_eq_dec (claim_grant claim) grants) as [Hin|Hout];
        [|discriminate Haccept].
      destruct (fingerprint_eq_dec (handle_fingerprint (claim_grant claim))
                  (term_fingerprint term)) as [Hprint|Hprint];
        [|discriminate Haccept].
      destruct (category_eq_dec (claim_category claim) (term_category term))
        as [Hcategory|Hcategory]; [|discriminate Haccept].
      destruct (slot_rights (claim_grant claim)) eqn:Hrights;
        [|discriminate Haccept].
      injection Haccept as Hslot. subst slot. cbn [slot_term slot_handle].
      apply Nat.eqb_eq in Hcontext.
      split; [reflexivity|]. split; [exact Hrights|]. split; [exact Hin|].
      split; [exact Hprint|].
      split; [reflexivity|]. split; [exact Hcontext|exact Hcategory].
    - destruct (select grants (term_fingerprint term)) as [handle|] eqn:Hselect;
        [|discriminate Haccept].
      destruct (slot_rights handle) eqn:Hrights; [|discriminate Haccept].
      injection Haccept as Hslot. subst slot. cbn [slot_term slot_handle].
      pose proof Hselect as Hunique.
      apply grant_selects_unique_handle in Hunique.
      destruct Hunique as [Hin [Hprint _]].
      split; [reflexivity|]. split; [exact Hrights|]. split; [exact Hin|].
      (* The destruct above also rewrote [select] in the goal. *)
      split; [exact Hprint|reflexivity].
  Qed.

  Lemma check_data_none :
    forall grants fingerprints,
      check_data grants fingerprints = None <->
      (forall fingerprint, In fingerprint fingerprints ->
         exists handle,
           select grants fingerprint = Some handle /\ grant_live handle = true).
  Proof.
    intros grants fingerprints.
    induction fingerprints as [|fingerprint later IH]; cbn [check_data].
    - split; [intros _ fingerprint []|reflexivity].
    - destruct (select grants fingerprint) as [handle|] eqn:Hselect.
      + destruct (grant_live handle) eqn:Hlive.
        * rewrite IH. split.
          -- intros Hlater other [Hsame|Hother].
             ++ subst other. exists handle. split; assumption.
             ++ exact (Hlater other Hother).
          -- intros Hall other Hother. apply Hall. right. exact Hother.
        * split; [discriminate|].
          intros Hall.
          destruct (Hall fingerprint (or_introl eq_refl))
            as [found [Hfound Hfound_live]].
          rewrite Hselect in Hfound. injection Hfound as Hfound. subst found.
          rewrite Hlive in Hfound_live. discriminate Hfound_live.
      + split; [discriminate|].
        intros Hall.
        destruct (Hall fingerprint (or_introl eq_refl)) as [found [Hfound _]].
        rewrite Hselect in Hfound. discriminate Hfound.
  Qed.

  (** An accepted slot has the authority of its root: the claimed grant,
      or else the one grant with its fingerprint.  Its grant is a request
      grant with the live and Reduce rights. *)
  Theorem accepted_slot_authority :
    forall grants claims subject configuration index position term slot,
      accept_subject grants claims subject = inl configuration ->
      nth_error (top_level_roots subject) index = Some (position, term) ->
      nth_error (configuration_slots configuration) index = Some slot ->
      slot_term slot = term /\
      slot_rights (slot_handle slot) = true /\
      In (slot_handle slot) grants /\
      handle_fingerprint (slot_handle slot) = term_fingerprint term /\
      match claim_at claims position with
      | Some claim =>
          slot_handle slot = claim_grant claim /\
          claim_context claim = 0 /\
          claim_category claim = term_category term
      | None => select grants (term_fingerprint term) = Some (slot_handle slot)
      end.
  Proof.
    intros grants claims subject configuration index position term slot
      Haccept Hroot Hslot.
    destruct (accept_success _ _ _ _ Haccept)
      as [slots [picked [host_exprs [host [_ [Hroots [_ [_ [_ Hconfiguration]]]]]]]]].
    subst configuration. cbn [configuration_slots] in Hslot.
    destruct (accept_roots_pointwise _ _ _ _ Hroots) as [_ Hpoint].
    exact (accept_root_spec _ _ _ _ _ (Hpoint index (position, term) slot Hroot
      Hslot)).
  Qed.

  Theorem admission_makes_one_slot_per_root :
    forall grants claims subject configuration,
      accept_subject grants claims subject = inl configuration ->
      length (configuration_slots configuration) =
        length (top_level_roots subject).
  Proof.
    intros grants claims subject configuration Haccept.
    destruct (accept_success _ _ _ _ Haccept)
      as [slots [picked [host_exprs [host [_ [Hroots [_ [_ [_ Hconfiguration]]]]]]]]].
    subst configuration. cbn [configuration_slots].
    exact (proj1 (accept_roots_pointwise _ _ _ _ Hroots)).
  Qed.

  (** *** The exact split of admission *)

  Lemma roots_from_bounds :
    forall exprs offset,
      StronglySorted lt (map fst (roots_from offset exprs)) /\
      Forall (fun position => offset <= position)
        (map fst (roots_from offset exprs)).
  Proof.
    induction exprs as [|expr later IH]; intros offset; simpl.
    - split; constructor.
    - destruct (IH (S offset)) as [Hsorted Habove].
      destruct (flt_root expr) as [term|]; simpl.
      + split.
        * constructor; [exact Hsorted|].
          eapply Forall_impl; [|exact Habove].
          intros position Hposition. cbv beta in Hposition |- *. lia.
        * constructor; [lia|].
          eapply Forall_impl; [|exact Habove].
          intros position Hposition. cbv beta in Hposition |- *. lia.
      + split; [exact Hsorted|].
        eapply Forall_impl; [|exact Habove].
        intros position Hposition. cbv beta in Hposition |- *. lia.
  Qed.

  Lemma roots_from_found :
    forall exprs offset position term,
      In (position, term) (roots_from offset exprs) ->
      offset <= position /\
      exists expr,
        nth_error exprs (position - offset) = Some expr /\
        flt_root expr = Some term.
  Proof.
    induction exprs as [|expr later IH]; intros offset position term Hin;
      simpl in Hin; [destruct Hin|].
    destruct (flt_root expr) as [found|] eqn:Hroot.
    - destruct Hin as [Hsame|Hin].
      + injection Hsame as Hposition Hterm. subst position found.
        split; [lia|]. exists expr. rewrite Nat.sub_diag.
        split; [reflexivity|exact Hroot].
      + destruct (IH (S offset) position term Hin)
          as [Hbound [other [Hnth Hother]]].
        split; [lia|]. exists other. split; [|exact Hother].
        replace (position - offset) with (S (position - S offset)) by lia.
        exact Hnth.
    - destruct (IH (S offset) position term Hin)
        as [Hbound [other [Hnth Hother]]].
      split; [lia|]. exists other. split; [|exact Hother].
      replace (position - offset) with (S (position - S offset)) by lia.
      exact Hnth.
  Qed.

  Lemma picked_are_root_exprs :
    forall exprs roots picked,
      Forall2 (fun index value => nth_error exprs index = Some value)
        (map fst roots) picked ->
      (forall root, In root roots ->
         nth_error exprs (fst root) = Some (slot_expr (snd root))) ->
      picked = map (fun root => slot_expr (snd root)) roots.
  Proof.
    intros exprs roots.
    induction roots as [|root later IH]; intros picked Hpicked Hroots;
      simpl in Hpicked.
    - inversion Hpicked. reflexivity.
    - destruct picked as [|value rest]; [inversion Hpicked|].
      assert (Hvalue : nth_error exprs (fst root) = Some value)
        by (inversion Hpicked; assumption).
      assert (Hrest : Forall2 (fun index value => nth_error exprs index = Some value)
                        (map fst later) rest)
        by (inversion Hpicked; assumption).
      simpl. f_equal.
      + rewrite (Hroots root (or_introl eq_refl)) in Hvalue.
        injection Hvalue as Hvalue. symmetry. exact Hvalue.
      + apply IH; [exact Hrest|].
        intros other Hother. apply Hroots. right. exact Hother.
  Qed.

  Lemma accept_roots_terms :
    forall grants claims roots slots,
      accept_roots grants claims roots = inl slots ->
      map slot_term slots = map snd roots.
  Proof.
    intros grants claims roots.
    induction roots as [|root later IH]; intros slots Haccept; simpl in Haccept.
    - injection Haccept as Hslots. subst slots. reflexivity.
    - destruct (accept_root grants claims root) as [slot|reason] eqn:Hroot;
        [|discriminate Haccept].
      destruct (accept_roots grants claims later) as [found|reason] eqn:Hlater;
        [|discriminate Haccept].
      injection Haccept as Hslots. subst slots. simpl.
      destruct root as [position term].
      destruct (accept_root_spec _ _ _ _ _ Hroot) as [Hterm _].
      rewrite Hterm, (IH found eq_refl). reflexivity.
  Qed.

  (** Design 25: admission applies [multi_split_rejoin].  The subject is
      exactly its host expressions with the slot expressions put back at the
      root positions, and the slots hold the root terms in order. *)
  Theorem admission_split_is_exact :
    forall grants claims subject configuration,
      accept_subject grants claims subject = inl configuration ->
      exists host_exprs,
        remove_all (map fst (top_level_roots subject)) (par_exprs subject) =
          Some (slot_exprs (configuration_slots configuration), host_exprs) /\
        insert_all (map fst (top_level_roots subject))
          (slot_exprs (configuration_slots configuration)) host_exprs =
          par_exprs subject /\
        map slot_term (configuration_slots configuration) =
          map snd (top_level_roots subject).
  Proof.
    intros grants claims subject configuration Haccept.
    destruct (accept_success _ _ _ _ Haccept)
      as [slots [picked [host_exprs [host
           [_ [Hroots [Hsplit [_ [_ Hconfiguration]]]]]]]]].
    subst configuration. cbn [configuration_slots].
    pose proof (accept_roots_terms _ _ _ _ Hroots) as Hterms.
    assert (Hpicked : picked = slot_exprs slots).
    { destruct (roots_from_bounds (par_exprs subject) 0) as [Hsorted _].
      destruct (multi_split_picks_positions _ _ _ _ Hsorted Hsplit)
        as [Hforall _].
      rewrite (picked_are_root_exprs (par_exprs subject)
                 (top_level_roots subject) picked Hforall).
      - unfold slot_exprs. rewrite <- (map_map snd slot_expr), <- Hterms.
        rewrite map_map. reflexivity.
      - intros [position term] Hin. cbn [fst snd].
        destruct (roots_from_found (par_exprs subject) 0 position term Hin)
          as [_ [expr [Hnth Hexpr]]].
        rewrite Nat.sub_0_r in Hnth. rewrite Hnth.
        rewrite (slot_expr_flt_root expr term Hexpr). reflexivity. }
    subst picked. exists host_exprs.
    split; [exact Hsplit|]. split; [|exact Hterms].
    exact (multi_split_rejoin _ _ _ _ Hsplit).
  Qed.

  (** *** Re-rooting *)

  Definition data_granted (grants : list Handle) (part : ParT) : Prop :=
    forall fingerprint, In fingerprint (data_fingerprints part) ->
      exists handle,
        select grants fingerprint = Some handle /\ grant_live handle = true.

  Definition slot_granted (grants : list Handle) (slot : SlotT) : Prop :=
    In (slot_handle slot) grants /\
    handle_fingerprint (slot_handle slot) = term_fingerprint (slot_term slot) /\
    slot_rights (slot_handle slot) = true.

  (** The invariant of every reached configuration of one request. *)
  Definition well_formed (grants : list Handle) (configuration : ConfigurationT)
      : Prop :=
    host_saturate (reify (configuration_host configuration)) =
      inl (configuration_host configuration) /\
    data_granted grants (reify (configuration_host configuration)) /\
    (forall slot, In slot (configuration_slots configuration) ->
       slot_granted grants slot).

  Definition slots_selected (grants : list Handle)
      (configuration : ConfigurationT) : Prop :=
    forall slot, In slot (configuration_slots configuration) ->
      select grants (term_fingerprint (slot_term slot)) = Some (slot_handle slot).

  Definition grants_unambiguous (grants : list Handle) : Prop :=
    forall left right, In left grants -> In right grants ->
      handle_fingerprint left = handle_fingerprint right -> left = right.

  Fixpoint slot_roots (offset : nat) (slots : list SlotT) : list (nat * Term) :=
    match slots with
    | [] => []
    | slot :: later => (offset, slot_term slot) :: slot_roots (S offset) later
    end.

  Fixpoint claims_from (offset : nat) (slots : list SlotT) : list ClaimT :=
    match slots with
    | [] => []
    | slot :: later =>
        mkClaim offset (slot_handle slot) (term_category (slot_term slot)) 0 ::
        claims_from (S offset) later
    end.

  (** The claims that name every slot of a configuration under its handle. *)
  Definition state_claims (configuration : ConfigurationT) : list ClaimT :=
    claims_from (host_expr_count (configuration_host configuration))
      (configuration_slots configuration).

  Lemma roots_from_app_rootless :
    forall (rootless rest : list Expr) offset,
      (forall expr, In expr rootless -> flt_root expr = None) ->
      roots_from offset (rootless ++ rest) =
        roots_from (offset + length rootless) rest.
  Proof.
    induction rootless as [|expr rootless IH]; intros rest offset Hnone; simpl.
    - rewrite Nat.add_0_r. reflexivity.
    - rewrite (Hnone expr (or_introl eq_refl)).
      rewrite IH.
      + f_equal. lia.
      + intros other Hother. apply Hnone. right. exact Hother.
  Qed.

  Lemma roots_from_slot_exprs :
    forall slots offset,
      roots_from offset (slot_exprs slots) = slot_roots offset slots.
  Proof.
    unfold slot_exprs.
    induction slots as [|slot later IH]; intros offset; simpl; [reflexivity|].
    rewrite flt_root_slot_expr, IH. reflexivity.
  Qed.

  Lemma composite_roots :
    forall host slots,
      top_level_roots (view (mkConfiguration host slots)) =
        slot_roots (host_expr_count host) slots.
  Proof.
    intros host slots.
    unfold top_level_roots, view, par_append_exprs, host_expr_count.
    cbn [configuration_host configuration_slots par_exprs].
    rewrite (roots_from_app_rootless (par_exprs (reify host)) (slot_exprs slots) 0).
    - apply roots_from_slot_exprs.
    - intros expr Hexpr. exact (reify_holds_no_root host expr Hexpr).
  Qed.

  Lemma slot_roots_positions :
    forall slots offset,
      map fst (slot_roots offset slots) = seq offset (length slots).
  Proof.
    induction slots as [|slot later IH]; intros offset; simpl; [reflexivity|].
    rewrite IH. reflexivity.
  Qed.

  Lemma slot_roots_length :
    forall slots offset, length (slot_roots offset slots) = length slots.
  Proof.
    induction slots as [|slot later IH]; intros offset; simpl; [reflexivity|].
    rewrite IH. reflexivity.
  Qed.

  Lemma slot_roots_nth :
    forall slots offset index root,
      nth_error (slot_roots offset slots) index = Some root ->
      exists slot,
        nth_error slots index = Some slot /\
        root = (offset + index, slot_term slot).
  Proof.
    induction slots as [|slot later IH]; intros offset index root Hroot.
    - simpl in Hroot. rewrite nth_error_nil in Hroot. discriminate Hroot.
    - destruct index as [|index]; simpl in Hroot.
      + injection Hroot as Hroot. subst root. exists slot.
        split; [reflexivity|]. rewrite Nat.add_0_r. reflexivity.
      + destruct (IH (S offset) index root Hroot) as [found [Hfound Hsame]].
        exists found. split; [exact Hfound|]. rewrite Hsame. f_equal. lia.
  Qed.

  Lemma claims_from_positions :
    forall slots offset,
      map claim_position (claims_from offset slots) = seq offset (length slots).
  Proof.
    induction slots as [|slot later IH]; intros offset; simpl; [reflexivity|].
    rewrite IH. reflexivity.
  Qed.

  Lemma claim_at_claims_from :
    forall slots offset index slot,
      nth_error slots index = Some slot ->
      claim_at (claims_from offset slots) (offset + index) =
        Some (mkClaim (offset + index) (slot_handle slot)
                (term_category (slot_term slot)) 0).
  Proof.
    induction slots as [|first later IH]; intros offset index slot Hslot.
    - rewrite nth_error_nil in Hslot. discriminate Hslot.
    - destruct index as [|index]; simpl in Hslot.
      + injection Hslot as Hslot. subst first. unfold claim_at. simpl.
        rewrite Nat.add_0_r, Nat.eqb_refl. reflexivity.
      + unfold claim_at. simpl.
        replace (Nat.eqb offset (offset + S index)) with false
          by (symmetry; apply Nat.eqb_neq; lia).
        replace (offset + S index) with (S offset + index) by lia.
        exact (IH (S offset) index slot Hslot).
  Qed.

  Lemma claims_from_well_placed :
    forall slots offset,
      claims_well_placed (claims_from offset slots) (slot_roots offset slots) =
        true.
  Proof.
    intros slots offset. unfold claims_well_placed.
    rewrite claims_from_positions, Installed.increasing_seq. simpl.
    apply forallb_forall. intros claim Hclaim. apply existsb_exists.
    assert (Hposition : In (claim_position claim)
                          (map fst (slot_roots offset slots))).
    { rewrite slot_roots_positions, <- claims_from_positions.
      apply in_map. exact Hclaim. }
    apply in_map_iff in Hposition. destruct Hposition as [root [Hroot Hin]].
    exists root. split; [exact Hin|]. rewrite Hroot. apply Nat.eqb_refl.
  Qed.

  (** The common end of both re-rooting laws: the split, the Data check and
      the saturation of a well-formed published composite. *)
  Lemma accept_composite :
    forall grants claims host slots,
      well_formed grants (mkConfiguration host slots) ->
      claims_well_placed claims (slot_roots (host_expr_count host) slots) = true ->
      accept_roots grants claims (slot_roots (host_expr_count host) slots) =
        inl slots ->
      accept_subject grants claims (view (mkConfiguration host slots)) =
        inl (mkConfiguration host slots).
  Proof.
    intros grants claims host slots [Hsaturated [Hdata _]] Hplaced Hroots.
    cbn [configuration_host configuration_slots] in Hsaturated, Hdata.
    unfold accept_subject. rewrite composite_roots, Hplaced, Hroots.
    assert (Hexprs : par_exprs (view (mkConfiguration host slots)) =
                     par_exprs (reify host) ++ slot_exprs slots) by reflexivity.
    assert (Hbody : par_body (view (mkConfiguration host slots)) =
                    par_body (reify host)) by reflexivity.
    rewrite Hexprs, Hbody, slot_roots_positions.
    replace (host_expr_count host) with (length (par_exprs (reify host)))
      by reflexivity.
    replace (length slots) with (length (slot_exprs slots))
      by (unfold slot_exprs; apply length_map).
    rewrite remove_all_suffix. cbv beta iota.
    rewrite par_eta.
    rewrite (proj2 (check_data_none grants (data_fingerprints (reify host)))
      Hdata).
    rewrite Hsaturated. reflexivity.
  Qed.

  (** Design 25: [reroot_roundtrip] discharges the design 23 premise
      [saturate (view f) = inl f] for the reached configurations.  A
      claim-free re-send with the same grants accepts the published composite
      as the same configuration. *)
  Theorem reroot_roundtrip :
    forall grants configuration,
      well_formed grants configuration ->
      slots_selected grants configuration ->
      accept_subject grants [] (view configuration) = inl configuration.
  Proof.
    intros grants [host slots] Hwell Hselected.
    apply accept_composite; [exact Hwell|reflexivity|].
    destruct Hwell as [_ [_ Hslots]].
    cbn [configuration_slots] in Hslots, Hselected.
    apply accept_roots_from_pointwise; [symmetry; apply slot_roots_length|].
    intros index root slot Hroot Hslot.
    destruct (slot_roots_nth slots (host_expr_count host) index root Hroot)
      as [found [Hfound Hsame]].
    rewrite Hslot in Hfound. injection Hfound as Hfound. subst found root.
    destruct (Hslots slot (nth_error_In _ _ Hslot)) as [_ [_ Hrights]].
    unfold accept_root, root_grant. cbn [fst snd claim_at find].
    rewrite (Hselected slot (nth_error_In _ _ Hslot)), Hrights.
    apply f_equal. apply slot_eta.
  Qed.

  (** With claims that name every slot under its handle, the request
      accepts every well-formed composite again, also when two grants share
      a fingerprint. *)
  Theorem reroot_roundtrip_claimed :
    forall grants configuration,
      well_formed grants configuration ->
      accept_subject grants (state_claims configuration) (view configuration) =
        inl configuration.
  Proof.
    intros grants [host slots] Hwell. unfold state_claims.
    cbn [configuration_host configuration_slots].
    apply accept_composite; [exact Hwell|apply claims_from_well_placed|].
    destruct Hwell as [_ [_ Hslots]].
    cbn [configuration_slots] in Hslots.
    apply accept_roots_from_pointwise; [symmetry; apply slot_roots_length|].
    intros index root slot Hroot Hslot.
    destruct (slot_roots_nth slots (host_expr_count host) index root Hroot)
      as [found [Hfound Hsame]].
    rewrite Hslot in Hfound. injection Hfound as Hfound. subst found root.
    destruct (Hslots slot (nth_error_In _ _ Hslot)) as [Hin [Hprint Hrights]].
    unfold accept_root, root_grant. cbn [fst snd].
    rewrite (claim_at_claims_from slots (host_expr_count host) index slot Hslot).
    unfold claimed_grant. cbn [claim_context claim_grant claim_category].
    rewrite Nat.eqb_refl.
    destruct (in_dec handle_eq_dec (slot_handle slot) grants) as [_|Hout];
      [|contradiction].
    destruct (fingerprint_eq_dec (handle_fingerprint (slot_handle slot))
                (term_fingerprint (slot_term slot))) as [_|Hdiffer];
      [|contradiction].
    destruct (category_eq_dec (term_category (slot_term slot))
                (term_category (slot_term slot))) as [_|Hdiffer];
      [|exfalso; exact (Hdiffer eq_refl)].
    rewrite Hrights. apply f_equal. apply slot_eta.
  Qed.

  (** *** Invariants of a run *)

  Lemma accept_roots_granted :
    forall grants claims roots slots,
      accept_roots grants claims roots = inl slots ->
      forall slot, In slot slots -> slot_granted grants slot.
  Proof.
    intros grants claims roots.
    induction roots as [|root later IH]; intros slots Haccept slot Hslot;
      simpl in Haccept.
    - injection Haccept as Hslots. subst slots. destruct Hslot.
    - destruct (accept_root grants claims root) as [first|reason] eqn:Hroot;
        [|discriminate Haccept].
      destruct (accept_roots grants claims later) as [rest|reason] eqn:Hlater;
        [|discriminate Haccept].
      injection Haccept as Hslots. subst slots.
      destruct Hslot as [Hsame|Hslot];
        [subst slot|exact (IH rest eq_refl slot Hslot)].
      destruct root as [position term].
      destruct (accept_root_spec _ _ _ _ _ Hroot)
        as [Hterm [Hrights [Hin [Hprint _]]]].
      split; [exact Hin|]. split; [rewrite Hterm; exact Hprint|exact Hrights].
  Qed.

  Lemma accept_roots_claim_free_selected :
    forall grants roots slots,
      accept_roots grants [] roots = inl slots ->
      forall slot, In slot slots ->
        select grants (term_fingerprint (slot_term slot)) =
          Some (slot_handle slot).
  Proof.
    intros grants roots.
    induction roots as [|root later IH]; intros slots Haccept slot Hslot;
      simpl in Haccept.
    - injection Haccept as Hslots. subst slots. destruct Hslot.
    - destruct (accept_root grants [] root) as [first|reason] eqn:Hroot;
        [|discriminate Haccept].
      destruct (accept_roots grants [] later) as [rest|reason] eqn:Hlater;
        [|discriminate Haccept].
      injection Haccept as Hslots. subst slots.
      destruct Hslot as [Hsame|Hslot];
        [subst slot|exact (IH rest eq_refl slot Hslot)].
      destruct root as [position term].
      destruct (accept_root_spec _ _ _ _ _ Hroot)
        as [Hterm [_ [_ [_ Hselect]]]].
      cbn [claim_at find] in Hselect. rewrite Hterm. exact Hselect.
  Qed.

  Lemma admission_well_formed :
    forall grants claims subject configuration,
      accept_subject grants claims subject = inl configuration ->
      well_formed grants configuration.
  Proof.
    intros grants claims subject configuration Haccept.
    destruct (accept_success _ _ _ _ Haccept)
      as [slots [picked [host_exprs [host
           [_ [Hroots [_ [Hdata [Hsaturate Hconfiguration]]]]]]]]].
    subst configuration. cbn [configuration_host configuration_slots].
    split; [exact (saturated_host_is_fixed _ _ Hsaturate)|]. split.
    - intros fingerprint Hfingerprint.
      apply (proj1 (check_data_none grants _) Hdata).
      exact (saturation_forges_no_data _ _ _ Hsaturate Hfingerprint).
    - exact (accept_roots_granted _ _ _ _ Hroots).
  Qed.

  Lemma claim_free_admission_selects :
    forall grants subject configuration,
      accept_subject grants [] subject = inl configuration ->
      slots_selected grants configuration.
  Proof.
    intros grants subject configuration Haccept.
    destruct (accept_success _ _ _ _ Haccept)
      as [slots [picked [host_exprs [host
           [_ [Hroots [_ [_ [_ Hconfiguration]]]]]]]]].
    subst configuration. intros slot Hslot. cbn [configuration_slots] in Hslot.
    exact (accept_roots_claim_free_selected _ _ _ Hroots slot Hslot).
  Qed.

  Lemma unambiguous_grants_select_every_slot :
    forall grants configuration,
      grants_unambiguous grants ->
      well_formed grants configuration ->
      slots_selected grants configuration.
  Proof.
    intros grants configuration Hunambiguous [_ [_ Hslots]] slot Hslot.
    destruct (Hslots slot Hslot) as [Hin [Hprint _]].
    apply grant_selects_unique_handle.
    split; [exact Hin|]. split; [exact Hprint|].
    intros other Hother Hother_print.
    apply Hunambiguous; [exact Hother|exact Hin|].
    rewrite Hother_print, Hprint. reflexivity.
  Qed.

  Lemma multi_step_preserves_well_formed :
    forall grants configuration label successor,
      well_formed grants configuration ->
      In (Bounded.Fired label successor) (multi_steps configuration) ->
      well_formed grants successor.
  Proof.
    intros grants configuration label successor [Hsaturated [Hdata Hslots]]
      Hstep.
    destruct (multi_step_cases _ _ _ Hstep)
      as [[_ [Hsame Hhost]]|
          [index [before [proof [next [Hnth [Hguest [_ Hsuccessor]]]]]]]].
    - split; [exact (host_edge_is_saturated _ _ Hhost)|]. split.
      + intros fingerprint Hfingerprint. apply Hdata.
        exact (host_edge_forges_no_data _ _ _ Hhost Hfingerprint).
      + rewrite Hsame. exact Hslots.
    - subst successor. cbn [configuration_host configuration_slots].
      split; [exact Hsaturated|]. split; [exact Hdata|].
      intros slot Hslot. apply in_replace_nth in Hslot.
      destruct Hslot as [Hslot|Hslot]; [|exact (Hslots slot Hslot)].
      subst slot.
      destruct (Hslots before (nth_error_In _ _ Hnth)) as [Hin [Hprint Hrights]].
      destruct (guest_rewrite_keeps_language _ _ _ _ Hguest)
        as [Hnext_print _].
      split; [exact Hin|]. cbn [slot_handle slot_term].
      split; [rewrite Hnext_print; exact Hprint|exact Hrights].
  Qed.

  Lemma multi_step_preserves_selection :
    forall grants configuration label successor,
      slots_selected grants configuration ->
      In (Bounded.Fired label successor) (multi_steps configuration) ->
      slots_selected grants successor.
  Proof.
    intros grants configuration label successor Hselected Hstep.
    destruct (multi_step_cases _ _ _ Hstep)
      as [[_ [Hsame _]]|
          [index [before [proof [next [Hnth [Hguest [_ Hsuccessor]]]]]]]].
    - intros slot Hslot. rewrite Hsame in Hslot. exact (Hselected slot Hslot).
    - subst successor. intros slot Hslot.
      cbn [configuration_slots] in Hslot.
      apply in_replace_nth in Hslot.
      destruct Hslot as [Hslot|Hslot]; [|exact (Hselected slot Hslot)].
      subst slot. cbn [slot_handle slot_term].
      destruct (guest_rewrite_keeps_language _ _ _ _ Hguest)
        as [Hnext_print _].
      rewrite Hnext_print.
      exact (Hselected before (nth_error_In _ _ Hnth)).
  Qed.

  Lemma reached_well_formed :
    forall grants claims bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      well_formed grants final.
  Proof.
    intros grants claims bound subject trace final Hin.
    exact (explore_reached_invariant multi_steps view (accept_subject grants claims)
      (well_formed grants) bound subject
      (fun initial Haccept => admission_well_formed _ _ _ _ Haccept)
      (fun state label next Hstate Hstep =>
         multi_step_preserves_well_formed _ _ _ _ Hstate Hstep)
      trace final Hin).
  Qed.

  Lemma reached_selected :
    forall grants claims bound subject trace final,
      claims = [] \/ grants_unambiguous grants ->
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      slots_selected grants final.
  Proof.
    intros grants claims bound subject trace final Hclaims Hin.
    destruct Hclaims as [Hnone|Hunambiguous].
    - subst claims.
      exact (explore_reached_invariant multi_steps view (accept_subject grants [])
        (slots_selected grants) bound subject
        (fun initial Haccept => claim_free_admission_selects _ _ _ Haccept)
        (fun state label next Hstate Hstep =>
           multi_step_preserves_selection _ _ _ _ Hstate Hstep)
        trace final Hin).
    - apply unambiguous_grants_select_every_slot; [exact Hunambiguous|].
      exact (reached_well_formed _ _ _ _ _ _ Hin).
  Qed.

  (** *** The continuation law (design 23 risk 4, design 25 section 3.5) *)

  (** A claim-free re-send with the same grants continues every reached
      configuration, when the first request had no claims or no two grants
      share a fingerprint. *)
  Theorem continuation_law_multi :
    forall grants claims bound extra subject,
      claims = [] \/ grants_unambiguous grants ->
      lookahead grants claims (bound + extra) subject =
        flat_map (fun leaf =>
          match leaf with
          | Bounded.Reached trace _ =>
              map (Bounded.splice trace)
                (lookahead grants [] extra (last trace subject))
          | Bounded.Failed trace error => [Bounded.Failed trace error]
          end) (lookahead grants claims bound subject).
  Proof.
    intros grants claims bound extra subject Hclaims. unfold lookahead.
    rewrite (continuation_law_resent multi_steps view (accept_subject grants claims)
               (fun _ => accept_subject grants []) bound extra subject).
    - reflexivity.
    - intros trace final Hin. cbv beta.
      apply reroot_roundtrip.
      + exact (reached_well_formed _ _ _ _ _ _ Hin).
      + exact (reached_selected _ _ _ _ _ _ Hclaims Hin).
  Qed.

  (** A re-send whose claims name every slot under its handle continues
      every reached configuration of every request. *)
  Theorem continuation_law_multi_claimed :
    forall grants claims bound extra subject,
      lookahead grants claims (bound + extra) subject =
        flat_map (fun leaf =>
          match leaf with
          | Bounded.Reached trace final =>
              map (Bounded.splice trace)
                (lookahead grants (state_claims final) extra (last trace subject))
          | Bounded.Failed trace error => [Bounded.Failed trace error]
          end) (lookahead grants claims bound subject).
  Proof.
    intros grants claims bound extra subject. unfold lookahead.
    rewrite (continuation_law_resent multi_steps view (accept_subject grants claims)
               (fun final => accept_subject grants (state_claims final)) bound extra
               subject).
    - reflexivity.
    - intros trace final Hin. cbv beta.
      apply reroot_roundtrip_claimed.
      exact (reached_well_formed _ _ _ _ _ _ Hin).
  Qed.

  (** *** Data occurrences *)

  (** Every guest edge rewrites a top-level slot expression of the published
      composite, after the host expressions.  The host part, which holds
      every Data occurrence, does not change.  So no Data occurrence fires. *)
  Theorem data_occurrence_never_fires :
    forall configuration index handle outcome,
      In (GuestEdge (mkSlotEdge index handle outcome))
        (multi_roster configuration) ->
      exists slot,
        nth_error (configuration_slots configuration) index = Some slot /\
        nth_error (par_exprs (view configuration))
          (host_expr_count (configuration_host configuration) + index) =
          Some (slot_expr (slot_term slot)) /\
        flt_root (slot_expr (slot_term slot)) = Some (slot_term slot) /\
        (forall label successor,
           fire configuration (GuestEdge (mkSlotEdge index handle outcome)) =
             Bounded.Fired label successor ->
           configuration_host successor = configuration_host configuration).
  Proof.
    intros configuration index handle outcome Hin.
    apply roster_is_union in Hin.
    destruct Hin as [[host_outcome [Hedge _]]|
                     [found_index [slot [found_outcome [Hnth [Hedge _]]]]]];
      [discriminate Hedge|].
    injection Hedge as Hindex Hhandle Houtcome.
    subst found_index handle found_outcome.
    exists slot. split; [exact Hnth|]. split.
    - destruct configuration as [host slots].
      cbn [configuration_host configuration_slots] in *.
      unfold view, par_append_exprs, host_expr_count.
      cbn [configuration_host configuration_slots par_exprs].
      rewrite nth_error_app2 by lia.
      replace (length (par_exprs (reify host)) + index -
               length (par_exprs (reify host))) with index by lia.
      unfold slot_exprs. rewrite nth_error_map, Hnth. reflexivity.
    - split; [apply flt_root_slot_expr|].
      intros label successor Hfire.
      destruct outcome as [proof next|error]; simpl in Hfire;
        [|discriminate Hfire].
      injection Hfire as _ Hsuccessor. subst successor. reflexivity.
  Qed.

  (** Along every run, each Data fingerprint keeps one live request grant. *)
  Theorem data_occurrence_keeps_live_grant :
    forall grants claims bound subject trace final fingerprint,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      In fingerprint (data_fingerprints (reify (configuration_host final))) ->
      exists handle,
        select grants fingerprint = Some handle /\ grant_live handle = true.
  Proof.
    intros grants claims bound subject trace final fingerprint Hin Hfingerprint.
    destruct (reached_well_formed _ _ _ _ _ _ Hin) as [_ [Hdata _]].
    exact (Hdata fingerprint Hfingerprint).
  Qed.

  (** Two different grants for the fingerprint of a Data occurrence refuse
      the request. *)
  Theorem ambiguous_data_grant_refuses :
    forall grants claims subject picked host_exprs first second fingerprint,
      remove_all (map fst (top_level_roots subject)) (par_exprs subject) =
        Some (picked, host_exprs) ->
      In fingerprint (data_fingerprints (mkPar (par_body subject) host_exprs)) ->
      In first grants -> In second grants -> first <> second ->
      handle_fingerprint first = fingerprint ->
      handle_fingerprint second = fingerprint ->
      forall configuration, accept_subject grants claims subject <> inl configuration.
  Proof.
    intros grants claims subject picked host_exprs first second fingerprint
      Hsplit Hdata Hfirst Hsecond Hdiffer Hprint_first Hprint_second
      configuration Haccept.
    destruct (accept_success _ _ _ _ Haccept)
      as [slots [picked' [host_exprs' [host
           [_ [_ [Hsplit' [Hcheck _]]]]]]]].
    rewrite Hsplit in Hsplit'. injection Hsplit' as _ Hhost. subst host_exprs'.
    destruct (proj1 (check_data_none grants _) Hcheck fingerprint Hdata)
      as [handle [Hselect _]].
    rewrite (ambiguous_fingerprint_selects_nothing handle_fingerprint
               handle_eq_dec fingerprint_eq_dec grants fingerprint first second
               Hfirst Hsecond Hdiffer Hprint_first Hprint_second) in Hselect.
    discriminate Hselect.
  Qed.
End MultiSlot.

Print Assumptions flat_map_app_split.
Print Assumptions flat_map_permutation_pointwise.
Print Assumptions multi_split_rejoin.
Print Assumptions multi_split_picks_positions.
Print Assumptions remove_all_suffix.
Print Assumptions every_trace_is_grow.
Print Assumptions every_trace_explore_is_explore.
Print Assumptions every_trace_order_differs_from_grow.
Print Assumptions continuation_law_resent.
Print Assumptions grow_reached_invariant.
Print Assumptions explore_reached_invariant.
Print Assumptions grant_selects_unique_handle.
Print Assumptions ambiguous_fingerprint_selects_nothing.
Print Assumptions select_grant_reads_the_set.
Print Assumptions equal_handles_count_once.
Print Assumptions in_slot_roster_from.
Print Assumptions slot_roster_from_length.
Print Assumptions slot_roster_from_no_duplicates.
Print Assumptions canonical_insert_permutation.
Print Assumptions canonical_insert_all_permutation.
Print Assumptions roster_is_union.
Print Assumptions roster_lists_each_proof_once.
Print Assumptions multi_step_cases.
Print Assumptions host_step_preserves_slots.
Print Assumptions guest_step_frame.
Print Assumptions slot_dispatch_under_own_handle.
Print Assumptions every_trace_multi.
Print Assumptions zero_bound_returns_accepted_composite.
Print Assumptions inadmissible_subject_is_one_failure.
Print Assumptions accepted_slot_authority.
Print Assumptions admission_makes_one_slot_per_root.
Print Assumptions admission_split_is_exact.
Print Assumptions reroot_roundtrip.
Print Assumptions reroot_roundtrip_claimed.
Print Assumptions admission_well_formed.
Print Assumptions multi_step_preserves_well_formed.
Print Assumptions continuation_law_multi.
Print Assumptions continuation_law_multi_claimed.
Print Assumptions data_occurrence_never_fires.
Print Assumptions data_occurrence_keeps_live_grant.
Print Assumptions ambiguous_data_grant_refuses.
