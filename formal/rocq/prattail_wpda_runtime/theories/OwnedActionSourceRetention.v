From Stdlib Require Import List Arith.
From PrattailWpdaRuntime Require Import RewriteScopeActionAssociation.
From PrattailWpdaRuntime Require Import OwnedActionAdapter.
Import ListNotations.
Set Implicit Arguments.

Module OwnedActionSourceRetention.
Module S := RewriteScopeActionAssociation.RewriteScopeActionAssociation.
Module O := OwnedActionAdapter.OwnedActionAdapter.

Definition Path := list nat.
Inductive Selection :=
| ValueField (path : Path)
| CaptureField (path : Path)
| ScopeField (binder body : Path) (multiple optional : bool).

Definition selected_paths field :=
  match field with
  | ValueField path | CaptureField path => [path]
  | ScopeField binder body _ _ => [binder; body]
  end.

Section Retention.
Context {Payload Constructed : Type}.
Definition Lookup := Path -> option (option Payload).
Definition Constructor := Selection -> list (option Payload) -> option Constructed.

Fixpoint read_paths (lookup : Lookup) (paths : list Path) :=
  match paths with
  | [] => Some []
  | path :: rest =>
      match lookup path with
      | None => None
      | Some value =>
          match read_paths lookup rest with
          | None => None
          | Some values => Some (value :: values)
          end
      end
  end.

Record RetainedField := retained_field {
  selected_field : Selection;
  original_payloads : list (option Payload);
  constructed_field : Constructed
}.

Definition original_field (lookup : Lookup) (construct : Constructor) field :=
  match read_paths lookup (selected_paths field) with
  | None => None
  | Some values => construct field values
  end.

Definition retain_field (lookup : Lookup) (construct : Constructor) field :=
  match read_paths lookup (selected_paths field) with
  | None => None
  | Some values =>
      match construct field values with
      | None => None
      | Some output => Some (retained_field field values output)
      end
  end.

Theorem reads_preserve_every_exact_source_payload : forall lookup paths values,
  read_paths lookup paths = Some values ->
  Forall2 (fun path value => lookup path = Some value) paths values.
Proof.
  intros lookup paths. induction paths as [|path rest IH]; intros values H; simpl in H.
  - inversion H; constructor.
  - destruct (lookup path) eqn:E; try discriminate.
    destruct (read_paths lookup rest) eqn:R; try discriminate.
    inversion H; subst. constructor; auto.
Qed.

Theorem a_missing_selected_path_refuses_the_field : forall lookup paths path,
  In path paths -> lookup path = None -> read_paths lookup paths = None.
Proof.
  intros lookup paths. induction paths as [|first rest IH]; intros path Hin H; [contradiction|].
  simpl. destruct Hin as [<-|Hin].
  - now rewrite H.
  - rewrite (IH path Hin H). destruct (lookup first); reflexivity.
Qed.

Theorem present_absence_is_not_a_missing_source : forall lookup path,
  lookup path = Some None -> read_paths lookup [path] = Some [None].
Proof. intros; simpl; now rewrite H. Qed.

Theorem retention_uses_the_original_constructor_result : forall lookup construct field,
  option_map constructed_field (retain_field lookup construct field) =
  original_field lookup construct field.
Proof.
  intros; unfold retain_field, original_field.
  destruct (read_paths lookup (selected_paths field)); [|reflexivity].
  destruct (construct field l); reflexivity.
Qed.

Theorem retained_fields_keep_exact_paths_payloads_and_construction :
  forall lookup construct field retained,
  retain_field lookup construct field = Some retained ->
  selected_field retained = field /\
  Forall2 (fun path value => lookup path = Some value)
    (selected_paths field) (original_payloads retained) /\
  construct field (original_payloads retained) = Some (constructed_field retained).
Proof.
  intros lookup construct field retained H. unfold retain_field in H.
  destruct (read_paths lookup (selected_paths field)) eqn:R; try discriminate.
  destruct (construct field l) eqn:C; try discriminate.
  inversion H; subst. simpl. repeat split; auto using reads_preserve_every_exact_source_payload.
Qed.

Theorem scope_retention_keeps_binder_and_body_separate :
  forall lookup construct binder body multiple optional retained,
  retain_field lookup construct (ScopeField binder body multiple optional) = Some retained ->
  exists pattern payload,
    original_payloads retained = [pattern; payload] /\
    lookup binder = Some pattern /\ lookup body = Some payload /\
    selected_field retained = ScopeField binder body multiple optional.
Proof.
  intros lookup construct binder body multiple optional retained H.
  unfold retain_field in H. simpl in H.
  destruct (lookup binder) as [pattern|] eqn:B; try discriminate.
  destruct (lookup body) as [payload|] eqn:T; try discriminate.
  destruct (construct (ScopeField binder body multiple optional) [pattern; payload]) eqn:C; try discriminate.
  inversion H; subst. exists pattern, payload. repeat split; reflexivity.
Qed.

Theorem capture_retention_keeps_the_actual_source_payload :
  forall lookup construct path retained,
  retain_field lookup construct (CaptureField path) = Some retained ->
  exists payload, original_payloads retained = [payload] /\
    lookup path = Some payload /\ selected_field retained = CaptureField path.
Proof.
  intros lookup construct path retained H. unfold retain_field in H. simpl in H.
  destruct (lookup path) as [payload|] eqn:P; try discriminate.
  destruct (construct (CaptureField path) [payload]) eqn:C; try discriminate.
  inversion H; subst. exists payload. repeat split; reflexivity.
Qed.

Fixpoint retain_fields lookup construct fields :=
  match fields with
  | [] => Some []
  | field :: rest =>
      match retain_field lookup construct field with
      | None => None
      | Some retained =>
          match retain_fields lookup construct rest with
          | None => None
          | Some retained_rest => Some (retained :: retained_rest)
          end
      end
  end.

Theorem complete_retention_erases_to_the_original_assembly :
  forall lookup construct fields,
  option_map (map constructed_field) (retain_fields lookup construct fields) =
  S.assemble (original_field lookup construct) fields.
Proof.
  intros lookup construct fields. induction fields as [|field rest IH]; [reflexivity|].
  simpl.
  pose proof (retention_uses_the_original_constructor_result lookup construct field) as E.
  destruct (retain_field lookup construct field) as [retained|] eqn:F; simpl in E; rewrite <- E.
  - destruct (retain_fields lookup construct rest) as [tail|] eqn:R; simpl in IH;
      rewrite <- IH; reflexivity.
  - destruct (S.assemble (original_field lookup construct) rest); reflexivity.
Qed.

Theorem complete_retention_preserves_order_and_multiplicity :
  forall lookup construct fields retained,
  retain_fields lookup construct fields = Some retained ->
  map selected_field retained = fields.
Proof.
  intros lookup construct fields. induction fields as [|field rest IH]; intros retained H; simpl in H.
  - inversion H; reflexivity.
  - destruct (retain_field lookup construct field) eqn:F; try discriminate.
    destruct (retain_fields lookup construct rest) eqn:R; try discriminate.
    inversion H; subst. simpl.
    pose proof (retained_fields_keep_exact_paths_payloads_and_construction _ _ _ F) as [E _].
    rewrite E, (IH l eq_refl). reflexivity.
Qed.

Theorem complete_retention_has_no_unobserved_field :
  forall lookup construct fields retained,
  retain_fields lookup construct fields = Some retained ->
  Forall2 (fun field value => retain_field lookup construct field = Some value) fields retained.
Proof.
  intros lookup construct fields. induction fields as [|field rest IH]; intros retained H; simpl in H.
  - inversion H; constructor.
  - destruct (retain_field lookup construct field) eqn:F; try discriminate.
    destruct (retain_fields lookup construct rest) eqn:R; try discriminate.
    inversion H; subst. constructor; auto.
Qed.

Theorem one_refused_source_field_prevents_complete_publication :
  forall lookup construct fields field,
  In field fields -> retain_field lookup construct field = None ->
  retain_fields lookup construct fields = None.
Proof.
  intros lookup construct fields. induction fields as [|first rest IH]; intros field Hin H; [contradiction|].
  simpl. destruct Hin as [<-|Hin].
  - now rewrite H.
  - rewrite (IH field Hin H). destruct (retain_field lookup construct first); reflexivity.
Qed.
End Retention.

Section Transport.
Context {Syntax Value Source Owner Production Weight Fault Trace State : Type}.
Record ActionCarrier := action_carrier {
  source_owner : Owner;
  source_production : Production;
  syntax_payload : Syntax;
  evaluated_payload : Value;
  complete_source : Source
}.
Record ParseResult := parse_result {
  parse_syntax : Syntax;
  parse_value : Value;
  parse_weight : Weight;
  parse_production : Production;
  parse_owner : Owner;
  parse_source : Source
}.
Definition return_parse carrier weight :=
  parse_result (syntax_payload carrier) (evaluated_payload carrier) weight
    (source_production carrier) (source_owner carrier) (complete_source carrier).

Theorem the_actual_return_preserves_the_complete_source :
  forall carrier weight,
  parse_source (return_parse carrier weight) = complete_source carrier /\
  parse_owner (return_parse carrier weight) = source_owner carrier /\
  parse_production (return_parse carrier weight) = source_production carrier /\
  parse_syntax (return_parse carrier weight) = syntax_payload carrier /\
  parse_value (return_parse carrier weight) = evaluated_payload carrier /\
  parse_weight (return_parse carrier weight) = weight.
Proof. intros; repeat split; reflexivity. Qed.

Definition attach_source owner production source
    (observation : (Fault + (Syntax * Value)) * (Trace * State)) :=
  let '(result, history) := observation in
  (match result with
   | inl fault => inl fault
   | inr (syntax, value) => inr (action_carrier owner production syntax value source)
   end, history).

Definition erase_source
    (observation : (Fault + ActionCarrier) * (Trace * State)) :=
  let '(result, history) := observation in
  (match result with
   | inl fault => inl fault
   | inr carrier => inr (syntax_payload carrier, evaluated_payload carrier)
   end, history).

Theorem retention_preserves_original_fault_trace_and_state :
  forall owner production source observation,
  erase_source (attach_source owner production source observation) = observation.
Proof. intros owner production source [[fault|[syntax value]] history]; reflexivity. Qed.

Theorem original_reduction_failure_publishes_no_source_carrier :
  forall owner production source fault history,
  attach_source owner production source (inl fault, history) = (inl fault, history).
Proof. reflexivity. Qed.

Theorem native_result_cannot_replace_the_retained_syntax_or_source :
  forall owner production source syntax value history carrier,
  attach_source owner production source (inr (syntax, value), history) =
    (inr carrier, history) ->
  syntax_payload carrier = syntax /\ evaluated_payload carrier = value /\
  complete_source carrier = source.
Proof. intros; inversion H; repeat split; reflexivity. Qed.
End Transport.

End OwnedActionSourceRetention.
