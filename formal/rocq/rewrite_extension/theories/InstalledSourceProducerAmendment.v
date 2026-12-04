From Stdlib Require Import List String Bool PeanoNat.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Set Implicit Arguments.

Module InstalledSourceProducerAmendment.

Inductive TypeShape (Name : Type) :=
| Base (name : Name)
| MultiBinder (inner : TypeShape Name)
| Arrow (domain codomain : TypeShape Name).
Arguments Base {Name} _.
Arguments MultiBinder {Name} _.
Arguments Arrow {Name} _ _.

Record MultipleParameter (Name : Type) := multiple_parameter {
  binder_name : Name;
  body_name : Name;
  parameter_type : TypeShape Name
}.
Arguments multiple_parameter {Name} _ _ _.

Inductive Syntax := Literal (text : string)
  | ParameterRef (name : string) | Separator (name separator : string).

Record Recipe := recipe {
  recipe_home : string;
  recipe_binder : string;
  recipe_body : string;
  recipe_domain : string;
  recipe_codomain : string;
  recipe_syntax : list Syntax
}.

Definition mlam_recipe home := recipe home "x" "p" home home
  [Literal "^"; Literal "["; Separator "x" ","; Literal "]";
   Literal "."; Literal "{"; ParameterRef "p"; Literal "}"].

Inductive SourceRow := ExistingRow (payload : nat) | MultipleRow (value : Recipe).
Definition append_mlam before home := before ++ [MultipleRow (mlam_recipe home)].

Definition materialize_macro value :=
  multiple_parameter (recipe_binder value) (recipe_body value)
    (Arrow (MultiBinder (Base (recipe_domain value))) (Base (recipe_codomain value))).

Section Materialization.
Context {State NameId : Type}.
Variable resolve : string -> State -> option (State * NameId).

Definition materialize_owned value before :=
  match resolve (recipe_binder value) before with
  | None => None
  | Some (s1, binder) => match resolve (recipe_body value) s1 with
    | None => None
    | Some (s2, body) => match resolve (recipe_domain value) s2 with
      | None => None
      | Some (s3, domain) => match resolve (recipe_codomain value) s3 with
        | None => None
        | Some (s4, codomain) => Some (s4,
            multiple_parameter binder body (Arrow (MultiBinder (Base domain)) (Base codomain)))
        end
      end
    end
  end.

Theorem appended_mlam_recipe_materializes_exactly :
  forall before home s0 s1 s2 s3 s4 binder body domain codomain,
  resolve "x" s0 = Some (s1, binder) ->
  resolve "p" s1 = Some (s2, body) ->
  resolve home s2 = Some (s3, domain) ->
  resolve home s3 = Some (s4, codomain) ->
  firstn (List.length before) (append_mlam before home) = before /\
  nth_error (append_mlam before home) (List.length before) =
    Some (MultipleRow (mlam_recipe home)) /\
  materialize_macro (mlam_recipe home) =
    multiple_parameter "x" "p" (Arrow (MultiBinder (Base home)) (Base home)) /\
  materialize_owned (mlam_recipe home) s0 =
    Some (s4, multiple_parameter binder body
      (Arrow (MultiBinder (Base domain)) (Base codomain))).
Proof.
  intros before home s0 s1 s2 s3 s4 binder body domain codomain H1 H2 H3 H4.
  split.
  - unfold append_mlam. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
    apply app_nil_r.
  - split.
    + unfold append_mlam. rewrite nth_error_app2 by apply Nat.le_refl.
      now rewrite Nat.sub_diag.
    + split; [reflexivity|].
      unfold materialize_owned, mlam_recipe; simpl. now rewrite H1, H2, H3, H4.
Qed.
End Materialization.

Inductive Role := OriginalRole (tag : nat) | MultipleLambda (home : nat).
Record Row := row {
  row_owner : nat;
  row_authored : nat;
  row_role : Role
}.

Section Construction.
Context {Name Var State Body : Type}.
Variable original_pattern : list Name -> State -> option (list Var * State).

Record ScopeField := scope_field {
  scope_roster : list Var;
  scope_body : Body;
  scope_multiple : bool;
  scope_optional : bool
}.
Record Publication := publication {
  source_row : Row;
  selected_fields : list ScopeField;
  source_production : option nat
}.

Definition execute_mlam rows index owner authored home names body_category body before :=
  match nth_error rows index with
  | None => None
  | Some selected => match row_role selected with
    | OriginalRole _ => None
    | MultipleLambda declared_home =>
      if Nat.eqb (row_owner selected) owner &&
        (Nat.eqb (row_authored selected) authored &&
          (Nat.eqb declared_home home && Nat.eqb body_category home)) then
        match original_pattern names before with
        | None => None
        | Some (variables, after) => Some
            (publication selected [scope_field variables body true false] None, after)
        end
      else None
    end
  end.

Theorem authorized_mlam_keeps_original_roster_and_body :
  forall rows index owner authored home names body_category body before result after,
  execute_mlam rows index owner authored home names body_category body before =
    Some (result, after) ->
  exists selected variables,
    nth_error rows index = Some selected /\
    row_owner selected = owner /\ row_authored selected = authored /\
    row_role selected = MultipleLambda home /\ body_category = home /\
    original_pattern names before = Some (variables, after) /\
    result = publication selected [scope_field variables body true false] None.
Proof.
  intros rows index owner authored home names body_category body before result after H.
  unfold execute_mlam in H.
  destruct (nth_error rows index) as [selected|] eqn:Hrow; try discriminate.
  destruct (row_role selected) as [tag|declared_home] eqn:Hrole; try discriminate.
  destruct (Nat.eqb (row_owner selected) owner &&
    (Nat.eqb (row_authored selected) authored &&
      (Nat.eqb declared_home home && Nat.eqb body_category home))) eqn:Hguard;
    try discriminate.
  destruct (original_pattern names before) as [[variables final]|] eqn:Hpattern;
    try discriminate.
  inversion H; subst result final.
  apply andb_true_iff in Hguard as [Howner Hguard].
  apply andb_true_iff in Hguard as [Hauthored Hguard].
  apply andb_true_iff in Hguard as [Hhome Hbody].
  apply Nat.eqb_eq in Howner. apply Nat.eqb_eq in Hauthored.
  apply Nat.eqb_eq in Hhome. apply Nat.eqb_eq in Hbody.
  subst declared_home. exists selected, variables. repeat split; assumption || reflexivity.
Qed.
End Construction.

Record FreeObservation := free_observation {
  free_sort : nat;
  free_identity : nat;
  free_pretty : option string
}.

Inductive Scalar := IdentityScalar (identity : nat)
  | PrettyScalar (pretty : option string) | InvalidScalar.
Record PublicFree := public_free {
  public_sort : nat;
  public_children : list Scalar
}.
Record KernelFree := kernel_free {
  kernel_sort : nat;
  kernel_children : list Scalar
}.

Definition emit_free value := public_free (free_sort value)
  [IdentityScalar (free_identity value); PrettyScalar (free_pretty value)].

Definition decode_free sort children :=
  match children with
  | [IdentityScalar identity; PrettyScalar pretty] =>
      Some (free_observation sort identity pretty)
  | _ => None
  end.

Definition public_observation value :=
  decode_free (public_sort value) (public_children value).
Definition kernel_observation value :=
  decode_free (kernel_sort value) (kernel_children value).
Definition adopt_free value := kernel_free (public_sort value) (public_children value).

Inductive KeyHead := ExistingHead (tag : nat)
  | FreeHead (sort : nat) | IdentityHead (identity : nat).
Inductive Key := key_node (head : KeyHead) (children : list Key).
Definition free_key value := key_node (FreeHead (free_sort value))
  [key_node (IdentityHead (free_identity value)) []].

Inductive KeyContext := KeyHole
  | KeyParent (head : KeyHead) (prefix : list Key)
      (inside : KeyContext) (suffix : list Key).
Fixpoint in_context context value :=
  match context with
  | KeyHole => value
  | KeyParent head prefix inside suffix =>
      key_node head (prefix ++ in_context inside value :: suffix)
  end.

Theorem free_transport_retains_physical_data_and_identity_observation :
  forall sort identity pretty other_pretty other_identity context,
  let value := free_observation sort identity pretty in
  public_observation (emit_free value) = Some value /\
  kernel_observation (adopt_free (emit_free value)) = Some value /\
  kernel_children (adopt_free (emit_free value)) =
    [IdentityScalar identity; PrettyScalar pretty] /\
  in_context context (free_key value) =
    in_context context (free_key (free_observation sort identity other_pretty)) /\
  (identity <> other_identity ->
    free_key value <> free_key (free_observation sort other_identity other_pretty)).
Proof.
  intros sort identity pretty other_pretty other_identity context value.
  unfold value. repeat split; try reflexivity.
  intros Hdifferent Hequal. apply Hdifferent. now inversion Hequal.
Qed.

Inductive ScalarRole := IdentityRole | PrettyRole.
Record FreeAdmission (Frame : Type) := free_admission {
  admitted_frame : Frame;
  admitted_observation : FreeObservation;
  admitted_children : list Scalar;
  admitted_roles : list ScalarRole
}.
Arguments free_admission {Frame} _ _ _ _.

Definition check_free {Frame} expected (frame : Frame) value :=
  if Nat.eqb (kernel_sort value) expected then
    match kernel_observation value with
    | None => None
    | Some observed => Some (free_admission frame observed
        (kernel_children value) [IdentityRole; PrettyRole])
    end
  else None.

Theorem checked_free_keeps_exact_sort_frame_and_all_physical_children :
  forall (Frame : Type) expected (frame : Frame) value,
  (forall result, check_free expected frame value = Some result ->
    exists identity pretty,
      kernel_sort value = expected /\
      kernel_children value = [IdentityScalar identity; PrettyScalar pretty] /\
      result = free_admission frame (free_observation expected identity pretty)
        [IdentityScalar identity; PrettyScalar pretty] [IdentityRole; PrettyRole]) /\
  (kernel_sort value <> expected -> check_free expected frame value = None) /\
  (kernel_observation value = None -> check_free expected frame value = None).
Proof.
  intros Frame expected frame [sort children]. split.
  - intros result H. unfold check_free in H; simpl in H.
    destruct (Nat.eqb sort expected) eqn:Hsort; try discriminate.
    apply Nat.eqb_eq in Hsort. subst sort.
    unfold kernel_observation, decode_free in H; simpl in H.
    destruct children as [|first remaining]; try discriminate.
    destruct first; try discriminate.
    destruct remaining as [|second remaining]; try discriminate.
    destruct second; try discriminate.
    destruct remaining; try discriminate.
    inversion H; subst result. eexists; eexists. repeat split; reflexivity.
  - split.
    + intros Hsort. cbn [kernel_sort] in Hsort.
      unfold check_free; simpl.
      apply Nat.eqb_neq in Hsort. now rewrite Hsort.
    + intros Hdecode. unfold check_free.
      destruct (Nat.eqb (kernel_sort (kernel_free sort children)) expected);
        [now rewrite Hdecode|reflexivity].
Qed.

End InstalledSourceProducerAmendment.
