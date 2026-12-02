From Stdlib Require Import List Arith Bool.
From PrattailWpdaRuntime Require Import OwnedSynthesizedActions OwnedReductionSourceProjection.
Import ListNotations.
Set Implicit Arguments.

Module AccountedRuntimeSourceView.
Module S := OwnedSynthesizedActions.OwnedSynthesizedActions.
Module R := OwnedReductionSourceProjection.OwnedReductionSourceProjection.

Inductive ViewError := MissingArgument | InvalidField | InvalidScope
  | MissingCollectionItem | IndexOverflow | Allocation.

Inductive Event := TermEvent (category head span width : nat)
  | SequenceEvent (width : nat) | CollectionEvent (kind width : nat)
  | ScopeEvent (variables : list S.Name) (multiple : bool)
  | OptionalEvent (present : bool) | VariableEvent (category : nat) (leaf : S.Leaf)
  | ScalarEvent (handle : nat) | TextEvent (handle : nat) | UnitEvent | EndEvent.

Inductive Task := SourceTask (handle : nat) (projection : R.SourceProjection) (frame : option nat)
  | DynamicTask (handle : nat) (origin frame : option nat)
  | FieldTask (source index : nat) (projection : R.SourceProjection) (frame : option nat)
  | RawFieldTask (source index : nat) (projection : R.SourceProjection) (frame : option nat)
  | RawInputTask (input wrappers : nat) (projection : R.SourceProjection) (frame : option nat)
  | ScopeTask (variables : list S.Name) (body : nat) (multiple : bool)
      (projection : R.SourceProjection) (parent : option nat)
  | EmitTask (value : Event) | EndTask.

Record Frame := frame { frame_parent : option nat; frame_binders : list S.Name }.
Record State := state {
  pending : list Task;
  frames : list Frame;
  stopped : bool
}.
Definition with_pending s tasks := state tasks (frames s) false.
Definition fuse s := state [] (frames s) true.
Definition initial_state := state [] [] false.

Record SourceRow := source_row {
  source_tag : nat;
  arguments : list (S.Path * S.Payload);
  selected_fields : list S.Selection;
  raw_inputs : list S.Path;
  raw_captures : list S.Path;
  raw_fields : list S.Field;
  item_order : list nat;
  items : list nat
}.
Record DynamicRow := dynamic_row { dynamic_tag : nat; dynamic_children : list nat }.
Record Store := store {
  source_at : nat -> option SourceRow;
  dynamic_at : nat -> option DynamicRow;
  name_bytes : S.Name -> nat
}.

Inductive Reservation := TaskSlots (count : nat) | FrameSlots (count : nat)
  | BinderSlots (count : nat).
Inductive Site := ReadSource | ReadDynamic | ReadField | ReadArgument | ReadFrame | ReadName
  | ComparePath (candidate requested : nat)
  | CloseVariable (binders pretty_bytes : nat)
  | ReserveTasks (count : nat) | PushTask | PopTask
  | ReserveFrames (count : nat) | PushFrame
  | ReserveBinders (count : nat) | CopyBinder (pretty_bytes : nat) | EmitEvent.

Inductive Call :=
  | Pop
  | SourceRead (handle : nat)
  | DynamicRead (handle : nat)
  | SelectedRead (source index : nat)
  | RawRead (source index : nat)
  | RawInputPathRead (source index : nat)
  | RawCapturePathRead (source index : nat)
  | ArgumentRead (source index : nat)
  | ExactPath (wanted candidate : S.Path)
  | PrefixPath (prefix path : S.Path)
  | CollectionRead (source index : nat)
  | DynamicChildRead (dynamic index : nat)
  | FrameRead (index : nat)
  | Close (roster : list S.Name) (depth : nat) (variable : S.Name)
  | NameRead (variable : S.Name)
  | Reserve (reservation : Reservation)
  | Push (task : Task)
  | AppendFrame (parent : option nat) (variables : list S.Name)
  | Copy (variable : S.Name)
  | ReturnEvent (event : Event).

Inductive Observation := ObservedUnit | ObservedTask (task : Task)
  | ObservedSource (row : SourceRow) | ObservedDynamic (row : DynamicRow)
  | ObservedSelected (field : S.Selection) | ObservedRaw (field : S.Field)
  | ObservedPath (path : S.Path)
  | ObservedArgument (row : option (S.Path * S.Payload))
  | ObservedBool (answer : bool) | ObservedHandle (handle : nat)
  | ObservedFrame (value : Frame) | ObservedLeaf (value : S.Leaf)
  | ObservedName (name : S.Name) | ObservedLength (bytes : nat).

Inductive LocalResult := Continue (observed : Observation) (next : State)
  | Returned (event : option Event) (next : State) | ViewRefused (error : ViewError).

Definition call_site source call :=
  match call with
  | Pop => PopTask
  | SourceRead _ => ReadSource
  | DynamicRead _ => ReadDynamic
  | SelectedRead _ _ | RawRead _ _ | RawInputPathRead _ _ | RawCapturePathRead _ _
  | CollectionRead _ _ | DynamicChildRead _ _ => ReadField
  | ArgumentRead _ _ => ReadArgument
  | ExactPath wanted candidate => ComparePath (length candidate) (length wanted)
  | PrefixPath prefix path => ComparePath (length prefix) (length path)
  | FrameRead _ => ReadFrame
  | Close roster _ variable => CloseVariable (length roster) (name_bytes source variable)
  | NameRead _ => ReadName
  | Reserve (TaskSlots count) => ReserveTasks count
  | Reserve (FrameSlots count) => ReserveFrames count
  | Reserve (BinderSlots count) => ReserveBinders count
  | Push _ => PushTask
  | AppendFrame _ _ => PushFrame
  | Copy variable => CopyBinder (name_bytes source variable)
  | ReturnEvent _ => EmitEvent
  end.

Definition perform (source : Store) (maximum : nat)
  (allocate : Reservation -> bool) (call : Call) (before : State) : LocalResult :=
  match call with
  | Pop => match pending before with
      | [] => Returned None before
      | task :: rest => Continue (ObservedTask task) (with_pending before rest)
      end
  | SourceRead handle => match source_at source handle with
      | Some row => Continue (ObservedSource row) before
      | None => ViewRefused InvalidField end
  | DynamicRead handle => match dynamic_at source handle with
      | Some row => Continue (ObservedDynamic row) before
      | None => ViewRefused InvalidField end
  | SelectedRead handle index => match source_at source handle with
      | Some row => match nth_error (selected_fields row) index with
          | Some field => Continue (ObservedSelected field) before
          | None => ViewRefused InvalidField end
      | None => ViewRefused InvalidField end
  | RawRead handle index => match source_at source handle with
      | Some row => match nth_error (raw_fields row) index with
          | Some field => Continue (ObservedRaw field) before
          | None => ViewRefused MissingArgument end
      | None => ViewRefused InvalidField end
  | RawInputPathRead handle index => match source_at source handle with
      | Some row => match nth_error (raw_inputs row) index with
          | Some path => Continue (ObservedPath path) before
          | None => ViewRefused MissingArgument end
      | None => ViewRefused InvalidField end
  | RawCapturePathRead handle index => match source_at source handle with
      | Some row => match nth_error (raw_captures row) index with
          | Some path => Continue (ObservedPath path) before
          | None => ViewRefused MissingArgument end
      | None => ViewRefused InvalidField end
  | ArgumentRead handle index => match source_at source handle with
      | Some row => Continue (ObservedArgument (nth_error (arguments row) index)) before
      | None => ViewRefused InvalidField end
  | ExactPath wanted candidate =>
      Continue (ObservedBool (if S.path_eq_dec wanted candidate then true else false)) before
  | PrefixPath prefix path => Continue (ObservedBool (S.path_prefix prefix path)) before
  | CollectionRead handle index => match source_at source handle with
      | Some row => match nth_error (item_order row) index with
          | Some selected => match nth_error (items row) selected with
              | Some child => Continue (ObservedHandle child) before
              | None => ViewRefused MissingCollectionItem end
          | None => ViewRefused MissingCollectionItem end
      | None => ViewRefused InvalidField end
  | DynamicChildRead handle index => match dynamic_at source handle with
      | Some row => match nth_error (dynamic_children row) index with
          | Some child => Continue (ObservedHandle child) before
          | None => ViewRefused InvalidField end
      | None => ViewRefused InvalidField end
  | FrameRead index => match nth_error (frames before) index with
      | Some value => Continue (ObservedFrame value) before
      | None => ViewRefused InvalidScope end
  | Close roster depth variable =>
      if (length roster <=? maximum) && (depth <=? maximum)
      then match S.L.checked_close maximum depth roster (S.L.Free variable) with
        | Some result => Continue (ObservedLeaf result) before
        | None => ViewRefused IndexOverflow end
      else ViewRefused IndexOverflow
  | NameRead variable => Continue (ObservedLength (name_bytes source variable)) before
  | Reserve reservation =>
      let count := match reservation with TaskSlots n | FrameSlots n | BinderSlots n => n end in
      if count <=? maximum
      then if allocate reservation then Continue ObservedUnit before else ViewRefused Allocation
      else ViewRefused IndexOverflow
  | Push task =>
      if length (pending before) <? maximum
      then Continue ObservedUnit (with_pending before (task :: pending before))
      else ViewRefused IndexOverflow
  | AppendFrame parent variables =>
      if (length (frames before) <? maximum) && (length variables <=? maximum)
      then Continue (ObservedHandle (length (frames before)))
        (state (pending before) (frames before ++ [frame parent variables]) false)
      else ViewRefused IndexOverflow
  | Copy variable => Continue (ObservedName variable) before
  | ReturnEvent event => Returned (Some event) before
  end.

Inductive Attempt := Accepted (site : Site) | Refused (site : Site)
  | Effect (call : Call) | FailedEffect (call : Call) (error : ViewError).
Definition succeeded attempt := match attempt with Accepted _ | Effect _ => true | _ => false end.
Fixpoint effects attempts := match attempts with
  | [] => []
  | Effect call :: rest | FailedEffect call _ :: rest => call :: effects rest
  | _ :: rest => effects rest end.
Definition ends_at_first_failure attempts := exists prefix last,
  attempts = prefix ++ [last] /\ Forall (fun attempt => succeeded attempt = true) prefix /\
  succeeded last = false.

Inductive Outcome := Value (event : option Event) (next : State)
  | AdmissionRefused (site : Site) (next : State)
  | InvalidView (error : ViewError) (next : State).

Section LocalExecution.
Variable source : Store.
Variable maximum : nat.
Variable allocate : Reservation -> bool.

Inductive PlainStep : State -> list Call -> option Event -> State -> Prop :=
| plain_stopped : forall before,
    stopped before = true -> PlainStep before [] None before
| plain_return : forall before call event after,
    stopped before = false -> perform source maximum allocate call before = Returned event after ->
    PlainStep before [call] event after
| plain_continue : forall before call observation middle rest event after,
    stopped before = false -> perform source maximum allocate call before = Continue observation middle ->
    PlainStep middle rest event after -> PlainStep before (call :: rest) event after.

Context {Context : Type}.
Variable admit : Site -> Context -> option Context.

Inductive GuardedStep : State -> Context -> list Attempt -> Outcome -> Context -> Prop :=
| guarded_stopped : forall before context,
    stopped before = true -> GuardedStep before context [] (Value None before) context
| guarded_refusal : forall before context call,
    stopped before = false -> admit (call_site source call) context = None ->
    GuardedStep before context [Refused (call_site source call)]
      (AdmissionRefused (call_site source call) (fuse before)) context
| guarded_invalid : forall before context call next error,
    stopped before = false -> admit (call_site source call) context = Some next ->
    perform source maximum allocate call before = ViewRefused error ->
    GuardedStep before context [Accepted (call_site source call); FailedEffect call error]
      (InvalidView error (fuse before)) next
| guarded_return : forall before context call next event after,
    stopped before = false -> admit (call_site source call) context = Some next ->
    perform source maximum allocate call before = Returned event after ->
    GuardedStep before context [Accepted (call_site source call); Effect call]
      (Value event after) next
| guarded_continue : forall before context call next observation middle attempts outcome after,
    stopped before = false -> admit (call_site source call) context = Some next ->
    perform source maximum allocate call before = Continue observation middle ->
    GuardedStep middle next attempts outcome after ->
    GuardedStep before context (Accepted (call_site source call) :: Effect call :: attempts)
      outcome after.

Theorem guarded_view_step_erases_admission : forall before context attempts event after final,
  GuardedStep before context attempts (Value event after) final ->
  PlainStep before (effects attempts) event after.
Proof.
  intros before context attempts event after final H.
  remember (Value event after) as outcome eqn:E.
  induction H; inversion E; subst; simpl; eauto using PlainStep.
Qed.

Theorem view_refusal_stops_before_later_effects : forall before context attempts outcome final,
  GuardedStep before context attempts outcome final ->
  match outcome with
  | Value _ _ => True
  | AdmissionRefused _ after | InvalidView _ after =>
      ends_at_first_failure attempts /\ stopped after = true
  end.
Proof.
  intros before context attempts outcome final H. induction H; simpl; auto.
  - split; [|reflexivity]. exists [], (Refused (call_site source call)).
    simpl. repeat split; constructor.
  - split; [|reflexivity].
    exists [Accepted (call_site source call)], (FailedEffect call error).
    simpl. repeat split; repeat constructor.
  - destruct outcome; simpl in *; auto.
    all: destruct IHGuardedStep as [[prefix [last [Htrace [Hprefix Hlast]]]] Hstopped].
    all: split; [|exact Hstopped].
    all: exists (Accepted (call_site source call) :: Effect call :: prefix), last.
    all: split; [simpl; now rewrite Htrace|].
    all: split; [|exact Hlast].
    all: constructor; [reflexivity|].
    all: constructor; [reflexivity|exact Hprefix].
Qed.

Corollary refused_initial_reservation_has_no_push : forall context,
  admit (ReserveTasks 1) context = None ->
  GuardedStep initial_state context [Refused (ReserveTasks 1)]
    (AdmissionRefused (ReserveTasks 1) (fuse initial_state)) context.
Proof.
  intros context H. eapply guarded_refusal with (call := Reserve (TaskSlots 1)).
  - reflexivity.
  - exact H.
Qed.

Corollary refused_view_is_terminal : forall before context,
  GuardedStep (fuse before) context [] (Value None (fuse before)) context.
Proof. intros. apply guarded_stopped. reflexivity. Qed.

Inductive GuardedStream : State -> Context -> list (list Attempt) -> list Event -> State -> Context -> Prop :=
| stream_done : forall before context attempts after final,
    GuardedStep before context attempts (Value None after) final ->
    GuardedStream before context [attempts] [] after final
| stream_more : forall before context attempts event middle next traces events after final,
    GuardedStep before context attempts (Value (Some event) middle) next ->
    GuardedStream middle next traces events after final ->
    GuardedStream before context (attempts :: traces) (event :: events) after final.

Inductive PlainStream : State -> list (list Call) -> list Event -> State -> Prop :=
| plain_stream_done : forall before calls after,
    PlainStep before calls None after -> PlainStream before [calls] [] after
| plain_stream_more : forall before calls event middle traces events after,
    PlainStep before calls (Some event) middle -> PlainStream middle traces events after ->
    PlainStream before (calls :: traces) (event :: events) after.

Corollary complete_guarded_stream_erases_admission : forall before context traces events after final,
  GuardedStream before context traces events after final ->
  PlainStream before (map effects traces) events after.
Proof.
  intros before context traces events after final H. induction H; simpl;
    eauto using PlainStream, guarded_view_step_erases_admission.
Qed.

End LocalExecution.
End AccountedRuntimeSourceView.
