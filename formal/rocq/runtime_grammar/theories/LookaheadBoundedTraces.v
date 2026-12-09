(** * LookaheadBoundedTraces: bounded every-trace lookahead with continuations

    This file states the F1R3Lang language semantics of the bounded lookahead
    forms [x!(P)[n]] and [x!(P)[*]].  It follows two owner rulings of
    2026-12-09.

    - Q2-FIPS.  Lookahead follows the approved FIPS.  The form [x!(P)[n]]
      returns on [x], in success, every branch that still runs at step [n]
      and every branch that finished earlier.  The last state of a trace is
      the continuation of that trace.  A program continues a trace when it
      runs the last state, or when it sends the last state again with a new
      bound [k].  Failure does not change.
    - ZERO-BOUND.  The form [x!(P)[0]] returns the single trace [[P; S]].
      [S] is [P] after administrative reduction, and [S] is the
      continuation.

    Owner ruling D9 (2026-12-08) applies.  The file states language semantics
    only and models no Rust code.  The property map
    formal/rocq/runtime_grammar/property-maps/LookaheadBoundedTraces.json
    records which generated properties and examples carry each law to the
    implementation.

    ** The abstract language

    [Process] is the syntax of a process.  [State] is an internal
    configuration.  [Error] is the reason of an abort, for example exhausted
    phlogiston.  Three section variables give the semantics.

    - [saturate] is administrative reduction.  It turns a submitted process
      into its initial configuration, or it aborts.  Administrative reduction
      is not a step.
    - [steps] lists EVERY enabled step of a configuration: each host COMM and
      each guest rewrite.  Nothing is merged or pruned; this is the
      every-trace mode.  A [Fired label next] edge reaches the configuration
      [next].  Its [label] is [[]] for a host COMM and [[marker]] for a guest
      rewrite, where [marker] is the public proof marker of the rewrite.  An
      [Aborts error] edge stops its branch with [error].
    - [view] is reification.  It turns a configuration back into a process.

    A configuration with no edge is quiescent: its branch has finished.

    ** Traces and leaves

    A trace has the shape [[input; view initial; (marker?; view state)...]].
    [grow bound path state] follows every branch from [state] for at most
    [bound] steps, and [path] is the trace so far.  Each branch ends in one
    leaf.

    - [Reached trace state] is a success member.  Either [state] is quiescent
      and the branch finished before the bound, or the branch used all
      [bound] steps and still runs.  In both cases [state] is the
      continuation.  For a trace of [explore], the last node of [trace] is
      [view state] (law 6).
    - [Failed trace error] is a failure member.  An [Aborts error] edge of
      the last configuration of [trace] fired.

    [explore bound input] saturates [input] and then grows.  [success] and
    [failure] project the leaves onto the two PathMap names of the reply.

    ** Laws

    1. [zero_bound_is_one_saturated_trace] and its corollary
       [zero_bound_first_node_is_the_subject]: the zero bound gives the one
       trace [[P; view s0]].  Its head is [P] (ruling ZERO-BOUND).
    2. [unsaturable_subject_is_one_failure]: a subject that administrative
       reduction aborts gives the one failure [[P]] for every bound.
    3. [success_is_running_or_quiescent]: a success member is a run of
       [depth <= bound] fired edges that used the whole bound or that ends in
       a quiescent configuration.
    4. [failure_is_one_aborted_edge]: a failure member is a run of
       [depth < bound] fired edges, followed by one aborting edge.
    5. [grow_compose]: [bound + extra] steps are [bound] steps, then [extra]
       more steps from each success leaf.  Failures pass through.
    6. [grow_relabel]: exploration does not read the trace prefix.  The
       lemmas [leaf_trace_extends_start] and [reached_trace_ends_in_view]
       give the shape of each leaf trace.
    7. [continuation_law]: the program sends the last node of each success
       trace again with the bound [extra] and splices the results.  This
       gives the result of the bound [bound + extra].  Its hypothesis
       [forall f, saturate (view f) = inl f] is the re-rooting law:
       reification denotes the configuration.  Configurations are taken
       modulo alpha-renaming of unforgeable names.  The law therefore holds
       up to fresh names, and that qualification is exactly the gap between
       this hypothesis and the bytes of a runtime.
    8. [grow_stable], [explore_all_is_functional] and
       [explore_all_success_is_quiescent]: the unbounded form [[*]] is the
       bounded form at a bound where every branch has settled.  Its success
       members are quiescent.

    ** Two restatements of the design text

    - The design asks for a lemma that the last node of each [Reached t f]
      is [view f].  For an arbitrary start path of [grow] this is false:
      [grow 0 [] s = [Reached [] s]], and [[]] has no last node.  The lemma
      [reached_trace_ends_in_view] therefore requires a start path that ends
      in [view state].  Every start path of [explore] has this form, so
      [explored_success_ends_in_view] has no extra premise.
    - The design says that a configuration settles in [bound] when it is
      quiescent, or when every fired successor settles in [bound - 1].  The
      second constructor of [settles] uses [S bound] and [bound].  With
      truncated subtraction, [settles 0] would accept a configuration that
      can still step, and [grow_stable] would be false.

    The model is constructive and finite.  It has no axioms.  Its only
    section variables are the three types and the three semantic functions
    above, and each law states its own premises. *)

From Stdlib Require Import List Lia PeanoNat.
Import ListNotations.

Module LookaheadBoundedTraces.

(** ** List lemmas

    The Stdlib has [flat_map_app] and [flat_map_ext].  It has no law for a
    [flat_map] of a [flat_map], no law for a [map] of a [flat_map], and no
    member-wise extensionality for [flat_map].  This section proves them. *)

Lemma flat_map_flat_map :
  forall (A B C : Type) (outer : B -> list C) (inner : A -> list B)
         (items : list A),
    flat_map outer (flat_map inner items) =
      flat_map (fun item => flat_map outer (inner item)) items.
Proof.
  intros A B C outer inner items.
  induction items as [|item rest IH]; simpl; [reflexivity|].
  rewrite flat_map_app, IH. reflexivity.
Qed.

Lemma map_flat_map :
  forall (A B C : Type) (convert : B -> C) (inner : A -> list B)
         (items : list A),
    map convert (flat_map inner items) =
      flat_map (fun item => map convert (inner item)) items.
Proof.
  intros A B C convert inner items.
  induction items as [|item rest IH]; simpl; [reflexivity|].
  rewrite map_app, IH. reflexivity.
Qed.

Lemma flat_map_ext_on_members :
  forall (A B : Type) (original replacement : A -> list B) (items : list A),
    (forall item, In item items -> original item = replacement item) ->
    flat_map original items = flat_map replacement items.
Proof.
  intros A B original replacement items Hsame.
  induction items as [|item rest IH]; simpl; [reflexivity|].
  rewrite (Hsame item (or_introl eq_refl)).
  rewrite IH; [reflexivity|].
  intros other Hother. apply Hsame. right. exact Hother.
Qed.

Section Semantics.
  Context {Process State Error : Type}.

  (** An enabled step of a configuration. *)
  Inductive Edge :=
  | Fired (label : list Process) (next : State)
  | Aborts (error : Error).

  Context (saturate : Process -> State + Error)   (* administrative reduction *)
          (steps : State -> list Edge)            (* EVERY enabled host COMM / guest rewrite *)
          (view : State -> Process).              (* reification *)

  Inductive Leaf :=
  | Reached (trace : list Process) (state : State)
  | Failed (trace : list Process) (error : Error).

  Fixpoint grow (bound : nat) (path : list Process) (state : State)
      : list Leaf :=
    match bound with
    | 0 => [Reached path state]
    | S rest =>
        match steps state with
        | [] => [Reached path state]
        | edges =>
            flat_map (fun edge =>
              match edge with
              | Fired label next =>
                  grow rest (path ++ label ++ [view next]) next
              | Aborts error => [Failed path error]
              end) edges
        end
    end.

  Definition explore (bound : nat) (input : Process) : list Leaf :=
    match saturate input with
    | inl initial => grow bound [input; view initial] initial
    | inr error => [Failed [input] error]
    end.

  (** The two PathMap names of the reply are projections of the leaves. *)
  Definition leaf_success (leaf : Leaf) : list (list Process) :=
    match leaf with
    | Reached trace _ => [trace]
    | Failed _ _ => []
    end.

  Definition leaf_failure (leaf : Leaf) : list (list Process * Error) :=
    match leaf with
    | Reached _ _ => []
    | Failed trace error => [(trace, error)]
    end.

  Definition success (leaves : list Leaf) : list (list Process) :=
    flat_map leaf_success leaves.

  Definition failure (leaves : list Leaf) : list (list Process * Error) :=
    flat_map leaf_failure leaves.

  (** *** One step of [grow]

      [edge_leaves continue path edge] explores one edge of the current
      configuration with [continue].  The two unfolding lemmas name the two
      cases of a positive bound. *)
  Definition edge_leaves (continue : list Process -> State -> list Leaf)
      (path : list Process) (edge : Edge) : list Leaf :=
    match edge with
    | Fired label next => continue (path ++ label ++ [view next]) next
    | Aborts error => [Failed path error]
    end.

  (** A case split that rewrites no hypothesis.  A [destruct] of
      [steps state] would also rewrite each hypothesis that mentions it. *)
  Lemma steps_cases :
    forall state, steps state = [] \/ steps state <> [].
  Proof.
    intros state. destruct (steps state) as [|edge edges].
    - left. reflexivity.
    - right. discriminate.
  Qed.

  Lemma grow_succ_quiescent :
    forall rest path state,
      steps state = [] ->
      grow (S rest) path state = [Reached path state].
  Proof.
    intros rest path state Hquiet. simpl. rewrite Hquiet. reflexivity.
  Qed.

  Lemma grow_succ_enabled :
    forall rest path state,
      steps state <> [] ->
      grow (S rest) path state =
        flat_map (edge_leaves (grow rest) path) (steps state).
  Proof.
    intros rest path state Henabled. simpl.
    destruct (steps state) as [|edge edges] eqn:Hsteps;
      [congruence|reflexivity].
  Qed.

  Lemma quiescent_state_is_fixed :
    forall bound path state,
      steps state = [] -> grow bound path state = [Reached path state].
  Proof.
    intros [|rest] path state Hquiet; [reflexivity|].
    exact (grow_succ_quiescent rest path state Hquiet).
  Qed.

  Lemma explore_saturated :
    forall bound input initial,
      saturate input = inl initial ->
      explore bound input = grow bound [input; view initial] initial.
  Proof.
    intros bound input initial Hsaturate. unfold explore.
    rewrite Hsaturate. reflexivity.
  Qed.

  (** *** Law 1: the zero bound (ruling ZERO-BOUND) *)

  Theorem zero_bound_is_one_saturated_trace :
    forall input initial,
      saturate input = inl initial ->
      explore 0 input = [Reached [input; view initial] initial].
  Proof.
    intros input initial Hsaturate.
    exact (explore_saturated 0 input initial Hsaturate).
  Qed.

  (** The unique success trace of [[0]] starts with the subject itself, and
      its last node is the saturated configuration, which is the
      continuation.  This is the isomorphism with a plain send. *)
  Corollary zero_bound_first_node_is_the_subject :
    forall input initial,
      saturate input = inl initial ->
      exists trace,
        success (explore 0 input) = [trace] /\
        hd_error trace = Some input /\
        last trace input = view initial /\
        failure (explore 0 input) = [].
  Proof.
    intros input initial Hsaturate.
    rewrite (zero_bound_is_one_saturated_trace input initial Hsaturate).
    exists [input; view initial].
    repeat split; reflexivity.
  Qed.

  (** *** Law 2: a subject that cannot be saturated *)

  Theorem unsaturable_subject_is_one_failure :
    forall bound input error,
      saturate input = inr error ->
      explore bound input = [Failed [input] error].
  Proof.
    intros bound input error Hsaturate. unfold explore.
    rewrite Hsaturate. reflexivity.
  Qed.

  (** *** Runs of fired edges

      [path_run path state depth trace final] holds when [depth] fired edges
      lead from [state], reached with the trace [path], to [final], reached
      with the trace [trace].  Each step takes one [Fired] edge that [steps]
      lists. *)
  Inductive path_run :
      list Process -> State -> nat -> list Process -> State -> Prop :=
  | path_run_here :
      forall path state, path_run path state 0 path state
  | path_run_fire :
      forall path state label next depth trace final,
        In (Fired label next) (steps state) ->
        path_run (path ++ label ++ [view next]) next depth trace final ->
        path_run path state (S depth) trace final.

  Lemma path_run_zero_inv :
    forall path state trace final,
      path_run path state 0 trace final -> trace = path /\ final = state.
  Proof.
    intros path state trace final Hrun.
    inversion Hrun; subst. split; reflexivity.
  Qed.

  Lemma path_run_succ_inv :
    forall path state depth trace final,
      path_run path state (S depth) trace final ->
      exists label next,
        In (Fired label next) (steps state) /\
        path_run (path ++ label ++ [view next]) next depth trace final.
  Proof.
    intros path state depth trace final Hrun.
    inversion Hrun; subst.
    eexists. eexists. split; eassumption.
  Qed.

  (** *** Law 3: success holds the running and the quiescent branches *)

  Theorem success_is_running_or_quiescent :
    forall bound path state trace final,
      In (Reached trace final) (grow bound path state) <->
      exists depth,
        depth <= bound /\
        path_run path state depth trace final /\
        (depth = bound \/ steps final = []).
  Proof.
    induction bound as [|rest IH]; intros path state trace final.
    - simpl. split.
      + intros [Hleaf|[]]. injection Hleaf as <- <-.
        exists 0. split; [lia|]. split; [apply path_run_here|].
        left. reflexivity.
      + intros [depth [Hdepth [Hrun _]]].
        assert (depth = 0) as -> by lia.
        destruct (path_run_zero_inv _ _ _ _ Hrun) as [-> ->].
        left. reflexivity.
    - destruct (steps_cases state) as [Hquiet|Henabled].
      + rewrite (grow_succ_quiescent rest path state Hquiet). simpl. split.
        * intros [Hleaf|[]]. injection Hleaf as <- <-.
          exists 0. split; [lia|]. split; [apply path_run_here|].
          right. exact Hquiet.
        * intros [[|depth] [_ [Hrun _]]].
          -- destruct (path_run_zero_inv _ _ _ _ Hrun) as [-> ->].
             left. reflexivity.
          -- destruct (path_run_succ_inv _ _ _ _ _ Hrun)
               as [label [next [Hin _]]].
             rewrite Hquiet in Hin. destruct Hin.
      + rewrite (grow_succ_enabled rest path state Henabled), in_flat_map.
        split.
        * intros [[label next|error] [Hin Hleaf]]; simpl in Hleaf.
          -- apply IH in Hleaf.
             destruct Hleaf as [depth [Hdepth [Hrun Hend]]].
             exists (S depth). split; [lia|]. split.
             ++ exact (path_run_fire _ _ _ _ _ _ _ Hin Hrun).
             ++ destruct Hend as [Hfull|Hquiet];
                  [left; lia|right; exact Hquiet].
          -- destruct Hleaf as [Hleaf|[]]. discriminate Hleaf.
        * intros [[|depth] [Hdepth [Hrun Hend]]].
          -- destruct (path_run_zero_inv _ _ _ _ Hrun) as [-> ->].
             destruct Hend as [Hzero|Hquiet]; [discriminate Hzero|].
             contradiction.
          -- destruct (path_run_succ_inv _ _ _ _ _ Hrun)
               as [label [next [Hin Hrest]]].
             exists (Fired label next). split; [exact Hin|]. simpl.
             apply IH. exists depth. split; [lia|]. split; [exact Hrest|].
             destruct Hend as [Hfull|Hquiet];
               [left; lia|right; exact Hquiet].
  Qed.

  Corollary success_traces_are_running_or_quiescent :
    forall bound path state trace,
      In trace (success (grow bound path state)) <->
      exists depth final,
        depth <= bound /\
        path_run path state depth trace final /\
        (depth = bound \/ steps final = []).
  Proof.
    intros bound path state trace. unfold success.
    rewrite in_flat_map. split.
    - intros [[reached final|failed error] [Hin Htrace]]; simpl in Htrace.
      + destruct Htrace as [<-|[]].
        apply success_is_running_or_quiescent in Hin.
        destruct Hin as [depth Hdepth]. exists depth, final. exact Hdepth.
      + destruct Htrace.
    - intros [depth [final Hrun]].
      exists (Reached trace final). split.
      + apply success_is_running_or_quiescent. exists depth. exact Hrun.
      + simpl. left. reflexivity.
  Qed.

  (** *** Law 4: failure is one aborted edge; failure rules do not change *)

  Theorem failure_is_one_aborted_edge :
    forall bound path state trace error,
      In (Failed trace error) (grow bound path state) <->
      exists depth final,
        depth < bound /\
        path_run path state depth trace final /\
        In (Aborts error) (steps final).
  Proof.
    induction bound as [|rest IH]; intros path state trace error.
    - simpl. split.
      + intros [Hleaf|[]]. discriminate Hleaf.
      + intros [depth [final [Hdepth _]]]. lia.
    - destruct (steps_cases state) as [Hquiet|Henabled].
      + rewrite (grow_succ_quiescent rest path state Hquiet). simpl. split.
        * intros [Hleaf|[]]. discriminate Hleaf.
        * intros [[|depth] [final [_ [Hrun Habort]]]].
          -- destruct (path_run_zero_inv _ _ _ _ Hrun) as [-> ->].
             rewrite Hquiet in Habort. destruct Habort.
          -- destruct (path_run_succ_inv _ _ _ _ _ Hrun)
               as [label [next [Hin _]]].
             rewrite Hquiet in Hin. destruct Hin.
      + rewrite (grow_succ_enabled rest path state Henabled), in_flat_map.
        split.
        * intros [[label next|abort] [Hin Hleaf]]; simpl in Hleaf.
          -- apply IH in Hleaf.
             destruct Hleaf as [depth [final [Hdepth [Hrun Habort]]]].
             exists (S depth), final. split; [lia|].
             split; [|exact Habort].
             exact (path_run_fire _ _ _ _ _ _ _ Hin Hrun).
          -- destruct Hleaf as [Hleaf|[]]. injection Hleaf as <- <-.
             exists 0, state. split; [lia|].
             split; [apply path_run_here|exact Hin].
        * intros [[|depth] [final [Hdepth [Hrun Habort]]]].
          -- destruct (path_run_zero_inv _ _ _ _ Hrun) as [-> ->].
             exists (Aborts error). split; [exact Habort|].
             simpl. left. reflexivity.
          -- destruct (path_run_succ_inv _ _ _ _ _ Hrun)
               as [label [next [Hin Hrest]]].
             exists (Fired label next). split; [exact Hin|]. simpl.
             apply IH. exists depth, final.
             split; [lia|]. split; [exact Hrest|exact Habort].
  Qed.

  Corollary failure_entries_are_aborted_edges :
    forall bound path state trace error,
      In (trace, error) (failure (grow bound path state)) <->
      exists depth final,
        depth < bound /\
        path_run path state depth trace final /\
        In (Aborts error) (steps final).
  Proof.
    intros bound path state trace error. unfold failure.
    rewrite in_flat_map. split.
    - intros [[reached final|failed abort] [Hin Hentry]]; simpl in Hentry.
      + destruct Hentry.
      + destruct Hentry as [Hentry|[]]. injection Hentry as <- <-.
        apply failure_is_one_aborted_edge. exact Hin.
    - intros Hrun. exists (Failed trace error). split.
      + apply failure_is_one_aborted_edge. exact Hrun.
      + simpl. left. reflexivity.
  Qed.

  (** *** Law 5: composition of bounds *)

  Definition continue_leaf (extra : nat) (leaf : Leaf) : list Leaf :=
    match leaf with
    | Reached trace final => grow extra trace final
    | Failed trace error => [Failed trace error]
    end.

  Theorem grow_compose :
    forall bound extra path state,
      grow (bound + extra) path state =
        flat_map (continue_leaf extra) (grow bound path state).
  Proof.
    induction bound as [|rest IH]; intros extra path state.
    - simpl. rewrite app_nil_r. reflexivity.
    - change (S rest + extra) with (S (rest + extra)).
      destruct (steps_cases state) as [Hquiet|Henabled].
      + rewrite (grow_succ_quiescent (rest + extra) path state Hquiet).
        rewrite (grow_succ_quiescent rest path state Hquiet).
        simpl. rewrite app_nil_r. symmetry.
        exact (quiescent_state_is_fixed extra path state Hquiet).
      + rewrite (grow_succ_enabled (rest + extra) path state Henabled).
        rewrite (grow_succ_enabled rest path state Henabled).
        rewrite flat_map_flat_map. apply flat_map_ext.
        intros [label next|error]; simpl.
        * apply IH.
        * reflexivity.
  Qed.

  (** *** Law 6: exploration does not read the trace prefix *)

  Definition relabel (prefix : list Process) (leaf : Leaf) : Leaf :=
    match leaf with
    | Reached trace final => Reached (prefix ++ trace) final
    | Failed trace error => Failed (prefix ++ trace) error
    end.

  Theorem grow_relabel :
    forall bound prefix path state,
      grow bound (prefix ++ path) state =
        map (relabel prefix) (grow bound path state).
  Proof.
    induction bound as [|rest IH]; intros prefix path state.
    - reflexivity.
    - destruct (steps_cases state) as [Hquiet|Henabled].
      + rewrite (grow_succ_quiescent rest (prefix ++ path) state Hquiet).
        rewrite (grow_succ_quiescent rest path state Hquiet).
        reflexivity.
      + rewrite (grow_succ_enabled rest (prefix ++ path) state Henabled).
        rewrite (grow_succ_enabled rest path state Henabled).
        rewrite map_flat_map. apply flat_map_ext.
        intros [label next|error]; simpl.
        * rewrite <- app_assoc. apply IH.
        * reflexivity.
  Qed.

  Definition leaf_trace (leaf : Leaf) : list Process :=
    match leaf with
    | Reached trace _ => trace
    | Failed trace _ => trace
    end.

  (** Each leaf trace extends the start path of [grow]. *)
  Lemma leaf_trace_extends_start :
    forall bound path state leaf,
      In leaf (grow bound path state) ->
      exists suffix, leaf_trace leaf = path ++ suffix.
  Proof.
    intros bound path state leaf Hin.
    rewrite <- (app_nil_r path), grow_relabel in Hin.
    apply in_map_iff in Hin. destruct Hin as [original [<- _]].
    exists (leaf_trace original).
    destruct original; reflexivity.
  Qed.

  (** The last node of a success trace is the view of its configuration,
      when the start path ends in the view of the start configuration.  The
      premise is needed: [grow 0 [] s = [Reached [] s]]. *)
  Lemma reached_trace_ends_in_view :
    forall bound prefix state trace final,
      In (Reached trace final) (grow bound (prefix ++ [view state]) state) ->
      exists earlier, trace = earlier ++ [view final].
  Proof.
    induction bound as [|rest IH]; intros prefix state trace final Hin.
    - simpl in Hin. destruct Hin as [Hleaf|[]].
      injection Hleaf as <- <-. exists prefix. reflexivity.
    - destruct (steps_cases state) as [Hquiet|Henabled].
      + rewrite (grow_succ_quiescent rest _ state Hquiet) in Hin.
        destruct Hin as [Hleaf|[]].
        injection Hleaf as <- <-. exists prefix. reflexivity.
      + rewrite (grow_succ_enabled rest _ state Henabled), in_flat_map in Hin.
        destruct Hin as [[label next|error] [_ Hleaf]]; simpl in Hleaf.
        * rewrite app_assoc in Hleaf.
          exact (IH _ next trace final Hleaf).
        * destruct Hleaf as [Hleaf|[]]. discriminate Hleaf.
  Qed.

  Corollary reached_trace_last_is_view :
    forall bound prefix state trace final default,
      In (Reached trace final) (grow bound (prefix ++ [view state]) state) ->
      last trace default = view final.
  Proof.
    intros bound prefix state trace final default Hin.
    destruct (reached_trace_ends_in_view _ _ _ _ _ Hin) as [earlier ->].
    apply last_last.
  Qed.

  (** For [explore] the premise holds: the start path is
      [[input; view initial]]. *)
  Theorem explored_success_ends_in_view :
    forall bound input trace final,
      In (Reached trace final) (explore bound input) ->
      last trace input = view final.
  Proof.
    intros bound input trace final Hin. unfold explore in Hin.
    destruct (saturate input) as [initial|error].
    - exact (reached_trace_last_is_view bound [input] initial trace final
        input Hin).
    - destruct Hin as [Hleaf|[]]. discriminate Hleaf.
  Qed.

  (** *** Law 7: the continuation law (the program view)

      A program reads [trace.last()] from a success trace and sends it again
      with the bound [extra].  The continuation result starts with the root
      pair [[view f; view f]].  [splice trace] drops that pair and puts the
      original [trace] in front. *)

  Definition splice (trace : list Process) (leaf : Leaf) : Leaf :=
    match leaf with
    | Reached continued final => Reached (trace ++ skipn 2 continued) final
    | Failed continued error => Failed (trace ++ skipn 2 continued) error
    end.

  Lemma splice_relabel :
    forall trace submitted saturated leaf,
      splice trace (relabel [submitted; saturated] leaf) = relabel trace leaf.
  Proof.
    intros trace submitted saturated [continued final|continued error];
      reflexivity.
  Qed.

  Lemma grow_from_root_pair :
    forall bound trace state submitted saturated,
      grow bound trace state =
        map (splice trace) (grow bound [submitted; saturated] state).
  Proof.
    intros bound trace state submitted saturated.
    assert (Htrace : grow bound trace state =
                     map (relabel trace) (grow bound [] state)).
    { rewrite <- grow_relabel, app_nil_r. reflexivity. }
    assert (Hroot : grow bound [submitted; saturated] state =
                    map (relabel [submitted; saturated]) (grow bound [] state)).
    { rewrite <- grow_relabel, app_nil_r. reflexivity. }
    rewrite Htrace, Hroot, map_map.
    apply map_ext. intros leaf. symmetry. apply splice_relabel.
  Qed.

  Theorem continuation_law :
    forall bound extra input,
      (forall final, saturate (view final) = inl final) ->
      explore (bound + extra) input =
        flat_map (fun leaf =>
          match leaf with
          | Reached trace _ =>
              map (splice trace) (explore extra (last trace input))
          | Failed trace error => [Failed trace error]
          end) (explore bound input).
  Proof.
    intros bound extra input Hreroot.
    destruct (saturate input) as [initial|error] eqn:Hsaturate.
    - rewrite (explore_saturated (bound + extra) input initial Hsaturate).
      rewrite (explore_saturated bound input initial Hsaturate).
      rewrite grow_compose.
      apply flat_map_ext_on_members.
      intros [trace final|trace error] Hin; [|reflexivity].
      simpl.
      rewrite (reached_trace_last_is_view bound [input] initial trace final
        input Hin).
      rewrite (explore_saturated extra (view final) final (Hreroot final)).
      apply grow_from_root_pair.
    - rewrite (unsaturable_subject_is_one_failure (bound + extra) input error
        Hsaturate).
      rewrite (unsaturable_subject_is_one_failure bound input error
        Hsaturate).
      reflexivity.
  Qed.

  (** *** Law 8: the unbounded form [[*]]

      [settles bound state] holds when every branch from [state] stops within
      [bound] fired edges: [state] is quiescent, or the bound is [S bound]
      and every fired successor settles in [bound].  A configuration with
      only aborting edges settles in every positive bound. *)
  Inductive settles : nat -> State -> Prop :=
  | settles_quiescent :
      forall bound state, steps state = [] -> settles bound state
  | settles_after_successors :
      forall bound state,
        (forall label next,
           In (Fired label next) (steps state) -> settles bound next) ->
        settles (S bound) state.

  Theorem grow_stable :
    forall bound extra path state,
      settles bound state ->
      grow (bound + extra) path state = grow bound path state.
  Proof.
    intros bound extra path state Hsettles. revert extra path.
    induction Hsettles as [bound state Hquiet|bound state Hnext IH];
      intros extra path.
    - rewrite (quiescent_state_is_fixed (bound + extra) path state Hquiet).
      rewrite (quiescent_state_is_fixed bound path state Hquiet).
      reflexivity.
    - change (S bound + extra) with (S (bound + extra)).
      destruct (steps_cases state) as [Hquiet|Henabled].
      + rewrite (grow_succ_quiescent (bound + extra) path state Hquiet).
        rewrite (grow_succ_quiescent bound path state Hquiet).
        reflexivity.
      + rewrite (grow_succ_enabled (bound + extra) path state Henabled).
        rewrite (grow_succ_enabled bound path state Henabled).
        apply flat_map_ext_on_members.
        intros [label next|error] Hin; simpl; [|reflexivity].
        exact (IH label next Hin extra _).
  Qed.

  Theorem explore_stable :
    forall bound extra input,
      (forall initial, saturate input = inl initial -> settles bound initial) ->
      explore (bound + extra) input = explore bound input.
  Proof.
    intros bound extra input Hsettles.
    destruct (saturate input) as [initial|error] eqn:Hsaturate.
    - rewrite (explore_saturated (bound + extra) input initial Hsaturate).
      rewrite (explore_saturated bound input initial Hsaturate).
      (* The destruct above also rewrote [saturate input] in [Hsettles]. *)
      exact (grow_stable bound extra _ initial (Hsettles initial eq_refl)).
    - rewrite (unsaturable_subject_is_one_failure (bound + extra) input error
        Hsaturate).
      rewrite (unsaturable_subject_is_one_failure bound input error
        Hsaturate).
      reflexivity.
  Qed.

  (** [explore_all input outcome] is the meaning of [x!(input)[*]]: the
      bounded result at a bound where the saturated subject settles.  No
      outcome exists when some branch never stops. *)
  Definition explore_all (input : Process) (outcome : list Leaf) : Prop :=
    exists bound,
      (forall initial, saturate input = inl initial -> settles bound initial) /\
      outcome = explore bound input.

  Theorem explore_all_is_functional :
    forall input one_outcome other_outcome,
      explore_all input one_outcome ->
      explore_all input other_outcome ->
      one_outcome = other_outcome.
  Proof.
    intros input one_outcome other_outcome
      [one_bound [Hone ->]] [other_bound [Hother ->]].
    destruct (Nat.le_ge_cases one_bound other_bound) as [Hle|Hge].
    - replace other_bound with (one_bound + (other_bound - one_bound))
        by lia.
      symmetry. apply explore_stable. exact Hone.
    - replace one_bound with (other_bound + (one_bound - other_bound))
        by lia.
      apply explore_stable. exact Hother.
  Qed.

  (** [[*]] equals [[n]] for each bound [n] at which the subject settles. *)
  Corollary explore_all_is_each_settled_bound :
    forall input outcome bound,
      explore_all input outcome ->
      (forall initial, saturate input = inl initial -> settles bound initial) ->
      outcome = explore bound input.
  Proof.
    intros input outcome bound Hall Hsettles.
    apply (explore_all_is_functional input outcome (explore bound input) Hall).
    exists bound. split; [exact Hsettles|reflexivity].
  Qed.

  Lemma settles_successor :
    forall bound state label next,
      settles bound state ->
      In (Fired label next) (steps state) ->
      exists rest, bound = S rest /\ settles rest next.
  Proof.
    intros bound state label next Hsettles.
    destruct Hsettles as [any_bound any_state Hquiet|rest any_state Hnext];
      intros Hin.
    - rewrite Hquiet in Hin. destruct Hin.
    - exists rest. split; [reflexivity|]. exact (Hnext label next Hin).
  Qed.

  Lemma settles_zero_is_quiescent :
    forall state, settles 0 state -> steps state = [].
  Proof.
    intros state Hsettles. inversion Hsettles. assumption.
  Qed.

  Lemma settles_along_run :
    forall path state depth trace final,
      path_run path state depth trace final ->
      forall bound, settles bound state ->
        depth <= bound /\ settles (bound - depth) final.
  Proof.
    induction 1 as [path state
                   |path state label next depth trace final Hin Hrun IH];
      intros bound Hsettles.
    - split; [lia|]. rewrite Nat.sub_0_r. exact Hsettles.
    - destruct (settles_successor bound state label next Hsettles Hin)
        as [rest [-> Hnext]].
      destruct (IH rest Hnext) as [Hdepth Hfinal].
      split; [lia|]. exact Hfinal.
  Qed.

  Theorem explore_all_success_is_quiescent :
    forall input outcome trace final,
      explore_all input outcome ->
      In (Reached trace final) outcome ->
      steps final = [].
  Proof.
    intros input outcome trace final [bound [Hsettles ->]] Hin.
    destruct (saturate input) as [initial|error] eqn:Hsaturate.
    - rewrite (explore_saturated bound input initial Hsaturate) in Hin.
      apply success_is_running_or_quiescent in Hin.
      destruct Hin as [depth [_ [Hrun [Hfull|Hquiet]]]]; [|exact Hquiet].
      subst depth.
      (* The destruct above also rewrote [saturate input] in [Hsettles]. *)
      destruct (settles_along_run _ _ _ _ _ Hrun bound
        (Hsettles initial eq_refl)) as [_ Hfinal].
      rewrite Nat.sub_diag in Hfinal.
      exact (settles_zero_is_quiescent final Hfinal).
    - rewrite (unsaturable_subject_is_one_failure bound input error
        Hsaturate) in Hin.
      destruct Hin as [Hleaf|[]]. discriminate Hleaf.
  Qed.
End Semantics.

Print Assumptions flat_map_flat_map.
Print Assumptions map_flat_map.
Print Assumptions flat_map_ext_on_members.
Print Assumptions zero_bound_is_one_saturated_trace.
Print Assumptions zero_bound_first_node_is_the_subject.
Print Assumptions unsaturable_subject_is_one_failure.
Print Assumptions success_is_running_or_quiescent.
Print Assumptions success_traces_are_running_or_quiescent.
Print Assumptions failure_is_one_aborted_edge.
Print Assumptions failure_entries_are_aborted_edges.
Print Assumptions grow_compose.
Print Assumptions grow_relabel.
Print Assumptions leaf_trace_extends_start.
Print Assumptions reached_trace_ends_in_view.
Print Assumptions reached_trace_last_is_view.
Print Assumptions explored_success_ends_in_view.
Print Assumptions grow_from_root_pair.
Print Assumptions continuation_law.
Print Assumptions grow_stable.
Print Assumptions explore_stable.
Print Assumptions explore_all_is_functional.
Print Assumptions explore_all_is_each_settled_bound.
Print Assumptions explore_all_success_is_quiescent.

End LookaheadBoundedTraces.
