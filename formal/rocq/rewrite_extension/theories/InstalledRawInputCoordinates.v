From Stdlib Require Import List Arith Bool.
Import ListNotations.
Set Implicit Arguments.

Module InstalledRawInputCoordinates.

Definition Path := list nat.
Definition Coordinate := (nat * nat)%type.
Record Component := component {
  source_path : Path;
  source_payload : nat;
  whole_eligible : bool
}.
Definition Groups := list (list Component).

Definition lookup (groups : Groups) (coordinate : Coordinate) :=
  match nth_error groups (fst coordinate) with
  | Some group => nth_error group (snd coordinate)
  | None => None
  end.

Definition connect_one path groups coordinate :=
  match lookup groups coordinate with
  | Some value =>
      if list_eq_dec Nat.eq_dec path (source_path value)
      then Some value else None
  | None => None
  end.

Fixpoint connect (paths : list Path) groups (coordinates : list Coordinate) :=
  match paths, coordinates with
  | [], [] => Some []
  | path :: paths, coordinate :: coordinates =>
      match connect_one path groups coordinate, connect paths groups coordinates with
      | Some value, Some values => Some (value :: values)
      | _, _ => None
      end
  | _, _ => None
  end.

Fixpoint resolve groups (coordinates : list Coordinate) :=
  match coordinates with
  | [] => Some []
  | coordinate :: coordinates =>
      match lookup groups coordinate, resolve groups coordinates with
      | Some value, Some values => Some (value :: values)
      | _, _ => None
      end
  end.

Theorem connection_keeps_exact_path_and_original_component :
  forall path groups coordinate value,
  connect_one path groups coordinate = Some value ->
  lookup groups coordinate = Some value /\ source_path value = path.
Proof.
  intros path groups coordinate value H. unfold connect_one in H.
  destruct (lookup groups coordinate) as [found|] eqn:E; try discriminate.
  destruct (list_eq_dec Nat.eq_dec path (source_path found)) as [P|]; try discriminate.
  inversion H; subst. split; reflexivity.
Qed.

Theorem unavailable_component_refuses_connection : forall path groups coordinate,
  lookup groups coordinate = None -> connect_one path groups coordinate = None.
Proof. intros. unfold connect_one. now rewrite H. Qed.

Theorem changed_full_path_refuses_connection : forall path groups coordinate value,
  lookup groups coordinate = Some value -> path <> source_path value ->
  connect_one path groups coordinate = None.
Proof.
  intros. unfold connect_one. rewrite H.
  destruct (list_eq_dec Nat.eq_dec path (source_path value)); congruence.
Qed.

Theorem complete_connection_preserves_width_and_order :
  forall paths groups coordinates values,
  connect paths groups coordinates = Some values ->
  length paths = length coordinates /\ length values = length paths /\
  Forall2 (fun row value =>
    connect_one (fst row) groups (snd row) = Some value)
    (combine paths coordinates) values.
Proof.
  induction paths as [|path paths IH]; intros groups [|coordinate coordinates] values H;
    simpl in H; try discriminate.
  - inversion H; subst. repeat split; constructor.
  - destruct (connect_one path groups coordinate) as [value|] eqn:E; try discriminate.
    destruct (connect paths groups coordinates) as [tail|] eqn:T; try discriminate.
    inversion H; subst values. specialize (IH groups coordinates tail T).
    destruct IH as [W [L R]]. simpl. split; [now rewrite W|].
    split; [now rewrite L|]. constructor; assumption.
Qed.

Theorem raw_index_keeps_its_exact_full_path :
  forall paths groups coordinates values index path value,
  connect paths groups coordinates = Some values ->
  nth_error paths index = Some path -> nth_error values index = Some value ->
  exists coordinate, nth_error coordinates index = Some coordinate /\
    lookup groups coordinate = Some value /\ source_path value = path.
Proof.
  induction paths as [|head paths IH]; intros groups coordinates values
    index path value H P V.
  - destruct index; discriminate.
  - destruct coordinates as [|coordinate coordinates]; simpl in H; try discriminate.
    destruct (connect_one head groups coordinate) as [found|] eqn:E; try discriminate.
    destruct (connect paths groups coordinates) as [tail|] eqn:T; try discriminate.
    inversion H; subst values. destruct index as [|index]; simpl in P, V.
    + inversion P; inversion V; subst.
      exists coordinate. split; [reflexivity|].
      now apply connection_keeps_exact_path_and_original_component in E.
    + destruct (IH groups coordinates tail index path value T P V)
        as [selected [C [L S]]].
      exists selected. split; [exact C|]. split; assumption.
Qed.

Theorem failed_pair_refuses_the_complete_roster :
  forall paths groups coordinates index path coordinate,
  nth_error paths index = Some path ->
  nth_error coordinates index = Some coordinate ->
  connect_one path groups coordinate = None ->
  connect paths groups coordinates = None.
Proof.
  induction paths as [|head paths IH]; intros groups [|first coordinates]
    [|index] path coordinate P C E; simpl in P, C; try discriminate.
  - inversion P; inversion C; subst. simpl. now rewrite E.
  - simpl. rewrite (IH groups coordinates index path coordinate P C E).
    destruct (connect_one head groups first); reflexivity.
Qed.

Definition prefix_component prefix value :=
  component (prefix :: source_path value) (source_payload value) (whole_eligible value).
Definition prefix_groups prefix := map (map (prefix_component prefix)).

Lemma prefixed_lookup : forall prefix groups coordinate,
  lookup (prefix_groups prefix groups) coordinate =
  option_map (prefix_component prefix) (lookup groups coordinate).
Proof.
  intros prefix groups [group index]. unfold lookup, prefix_groups; simpl.
  rewrite nth_error_map. destruct (nth_error groups group); simpl; [|reflexivity].
  apply nth_error_map.
Qed.

Lemma prefixed_connection : forall prefix path groups coordinate,
  connect_one (prefix :: path) (prefix_groups prefix groups) coordinate =
  option_map (prefix_component prefix) (connect_one path groups coordinate).
Proof.
  intros. unfold connect_one. rewrite prefixed_lookup.
  destruct (lookup groups coordinate) as [value|]; [|reflexivity].
  change
    ((if list_eq_dec Nat.eq_dec (prefix :: path) (prefix :: source_path value)
     then Some (prefix_component prefix value) else None) =
    option_map (prefix_component prefix)
      (if list_eq_dec Nat.eq_dec path (source_path value) then Some value else None)).
  destruct (list_eq_dec Nat.eq_dec path (source_path value)) as [E|N].
  - subst path. destruct (list_eq_dec Nat.eq_dec (prefix :: source_path value)
      (prefix :: source_path value)); [reflexivity|contradiction].
  - destruct (list_eq_dec Nat.eq_dec (prefix :: path)
      (prefix :: source_path value)) as [E|]; [|reflexivity].
    inversion E. contradiction.
Qed.

Theorem optional_prefix_preserves_raw_positions_and_payloads :
  forall prefix paths groups coordinates,
  connect (map (cons prefix) paths) (prefix_groups prefix groups) coordinates =
  option_map (map (prefix_component prefix)) (connect paths groups coordinates).
Proof.
  intros prefix paths. induction paths as [|path paths IH]; intros groups [|coordinate coordinates];
    simpl; try reflexivity.
  rewrite prefixed_connection, IH.
  destruct (connect_one path groups coordinate), (connect paths groups coordinates); reflexivity.
Qed.

Theorem connection_preserves_the_resolved_roster_and_eligibility :
  forall paths groups coordinates values,
  connect paths groups coordinates = Some values ->
  resolve groups coordinates = Some values /\
  option_map (forallb whole_eligible) (resolve groups coordinates) =
    Some (forallb whole_eligible values).
Proof.
  assert (R : forall paths groups coordinates values,
    connect paths groups coordinates = Some values -> resolve groups coordinates = Some values).
  { induction paths as [|path paths IH]; intros groups [|coordinate coordinates] values H;
      simpl in H; try discriminate.
    - inversion H; reflexivity.
    - destruct (connect_one path groups coordinate) as [value|] eqn:E; try discriminate.
      destruct (connect paths groups coordinates) as [tail|] eqn:T; try discriminate.
      inversion H; subst values.
      apply connection_keeps_exact_path_and_original_component in E.
      destruct E as [E _]. simpl. rewrite E, (IH groups coordinates tail T). reflexivity. }
  intros. pose proof (R _ _ _ _ H) as E. split; [exact E|now rewrite E].
Qed.

End InstalledRawInputCoordinates.
