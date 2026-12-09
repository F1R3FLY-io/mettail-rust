From Stdlib Require Import List Arith Bool.
Import ListNotations.
Set Implicit Arguments.

Module GeneratedCollectionSourceBinding.

Record Authority := {
  home : nat;
  engine_category : nat;
  engine_rule : nat;
  literal_tag : nat;
  collection_kind : nat;
  key_category : nat;
  value_category : option nat
}.

Inductive Role := CollectionRole | OtherRole.
Record Row := {
  row_role : Role;
  row_synthetic : bool;
  row_authority : Authority;
  row_inputs : list nat;
  row_output : nat
}.
Inductive Argument := CollectionArgument (identifier : nat) | OtherArgument.

Definition authority_equal (actual expected : Authority) : bool :=
  Nat.eqb (home actual) (home expected) &&
  Nat.eqb (engine_category actual) (engine_category expected) &&
  Nat.eqb (engine_rule actual) (engine_rule expected) &&
  Nat.eqb (literal_tag actual) (literal_tag expected) &&
  Nat.eqb (collection_kind actual) (collection_kind expected) &&
  Nat.eqb (key_category actual) (key_category expected) &&
  match value_category actual, value_category expected with
  | None, None => true
  | Some actual_value, Some expected_value => Nat.eqb actual_value expected_value
  | _, _ => false
  end.

Definition admitted_row (any_category : nat) (expected : Authority) (row : Row) : bool :=
  match row_role row, row_inputs row with
  | CollectionRole, [input] =>
      row_synthetic row && authority_equal (row_authority row) expected &&
      Nat.eqb input any_category && Nat.eqb (row_output row) (home expected)
  | _, _ => false
  end.

Definition collection_argument (args : list Argument) : option nat :=
  match args with [CollectionArgument identifier] => Some identifier | _ => None end.

Section Binding.
Context {Payload Source Fault State : Type}.

Record Item := {
  item_category : nat;
  item_syntax : Payload;
  item_value : Payload
}.
Record Normalized := { normalized_payload : Payload; normalized_order : list nat }.

Fixpoint valid_positions (key : nat) (value : option nat) (items : list Item) : bool :=
  match items with
  | [] => true
  | first :: rest =>
      Nat.eqb (item_category first) key &&
      match value with
      | None => valid_positions key None rest
      | Some category =>
          match rest with
          | [] => false
          | second :: tail =>
              Nat.eqb (item_category second) category && valid_positions key value tail
          end
      end
  end.

Fixpoint grouped {T : Type} (pair : T -> T -> T) (keyed : bool) (items : list T) : list T :=
  match items with
  | [] => []
  | first :: rest =>
      if keyed then
        match rest with
        | [] => []
        | second :: tail => pair first second :: grouped pair keyed tail
        end
      else first :: grouped pair keyed rest
  end.

Definition keyed (authority : Authority) : bool :=
  match value_category authority with Some _ => true | None => false end.

Record CollectionField := {
  field_kind : nat;
  field_sources : list Source;
  field_syntax_order : list nat;
  field_value_order : list nat
}.
Inductive Head := LiteralHead (kind : nat).
Record Published := {
  published_authority : Authority;
  published_head : Head;
  published_category : nat;
  published_production : option nat;
  published_fields : list CollectionField;
  published_syntax : Payload;
  published_value : Payload
}.

Definition complete (authority : Authority) (sources : list Source)
    (syntax value : Normalized) : Published :=
  {| published_authority := authority;
     published_head := LiteralHead (collection_kind authority);
     published_category := home authority;
     published_production := None;
     published_fields :=
       [{| field_kind := collection_kind authority;
           field_sources := sources;
           field_syntax_order := normalized_order syntax;
           field_value_order := normalized_order value |}];
     published_syntax := normalized_payload syntax;
     published_value := normalized_payload value |}.

Inductive Call := Drain (identifier : nat) | FinalizeSyntax | FinalizeValue | RetainSources.
Definition Observation : Type := ((Fault + option Published) * (list Call * State))%type.

Variable any_category : nat.
Variable row_fault : Fault.
Variable drain : nat -> State -> (Fault + list Item) * State.
Variable pair_payload : Payload -> Payload -> Payload.
Variable pair_source : Source -> Source -> Source.
Variable finalize : nat -> list Payload -> Fault + Normalized.
Variable source_of : Item -> Fault + Source.

Fixpoint retain_sources (items : list Item) : Fault + list Source :=
  match items with
  | [] => inr []
  | item :: rest =>
      match source_of item with
      | inl fault => inl fault
      | inr source =>
          match retain_sources rest with
          | inl fault => inl fault
          | inr sources => inr (source :: sources)
          end
      end
  end.

Definition syntax_input authority items :=
  grouped pair_payload (keyed authority) (map item_syntax items).
Definition value_input authority items :=
  grouped pair_payload (keyed authority) (map item_value items).
Definition source_input authority sources := grouped pair_source (keyed authority) sources.

Definition execute (authority : Authority) (row : Row) (args : list Argument)
    (state : State) : Observation :=
  if admitted_row any_category authority row then
    match collection_argument args with
    | None => (inr None, ([], state))
    | Some identifier =>
        let '(drained, next) := drain identifier state in
        match drained with
        | inl fault => (inl fault, ([Drain identifier], next))
        | inr items =>
            if valid_positions (key_category authority) (value_category authority) items then
              match finalize (collection_kind authority) (syntax_input authority items) with
              | inl fault => (inl fault, ([Drain identifier; FinalizeSyntax], next))
              | inr syntax =>
                  match finalize (collection_kind authority) (value_input authority items) with
                  | inl fault => (inl fault, ([Drain identifier; FinalizeSyntax; FinalizeValue], next))
                  | inr value =>
                      match retain_sources items with
                      | inl fault => (inl fault, ([Drain identifier; FinalizeSyntax; FinalizeValue; RetainSources], next))
                      | inr sources =>
                          (inr (Some (complete authority (source_input authority sources) syntax value)),
                           ([Drain identifier; FinalizeSyntax; FinalizeValue; RetainSources], next))
                      end
                  end
              end
            else (inr None, ([Drain identifier], next))
        end
    end
  else (inl row_fault, ([], state)).

Inductive CompleteBinding (authority : Authority) (row : Row) (args : list Argument)
    (state : State) : Observation -> Prop :=
| RejectRow : admitted_row any_category authority row = false ->
    CompleteBinding authority row args state (inl row_fault, ([], state))
| RejectArguments : admitted_row any_category authority row = true ->
    collection_argument args = None ->
    CompleteBinding authority row args state (inr None, ([], state))
| RejectDrain : forall identifier next fault,
    admitted_row any_category authority row = true -> collection_argument args = Some identifier ->
    drain identifier state = (inl fault, next) ->
    CompleteBinding authority row args state (inl fault, ([Drain identifier], next))
| RejectPositions : forall identifier next items,
    admitted_row any_category authority row = true -> collection_argument args = Some identifier ->
    drain identifier state = (inr items, next) ->
    valid_positions (key_category authority) (value_category authority) items = false ->
    CompleteBinding authority row args state (inr None, ([Drain identifier], next))
| RejectSyntax : forall identifier next items fault,
    admitted_row any_category authority row = true -> collection_argument args = Some identifier ->
    drain identifier state = (inr items, next) ->
    valid_positions (key_category authority) (value_category authority) items = true ->
    finalize (collection_kind authority) (syntax_input authority items) = inl fault ->
    CompleteBinding authority row args state (inl fault, ([Drain identifier; FinalizeSyntax], next))
| RejectValue : forall identifier next items syntax fault,
    admitted_row any_category authority row = true -> collection_argument args = Some identifier ->
    drain identifier state = (inr items, next) ->
    valid_positions (key_category authority) (value_category authority) items = true ->
    finalize (collection_kind authority) (syntax_input authority items) = inr syntax ->
    finalize (collection_kind authority) (value_input authority items) = inl fault ->
    CompleteBinding authority row args state (inl fault, ([Drain identifier; FinalizeSyntax; FinalizeValue], next))
| RejectSources : forall identifier next items syntax value fault,
    admitted_row any_category authority row = true -> collection_argument args = Some identifier ->
    drain identifier state = (inr items, next) ->
    valid_positions (key_category authority) (value_category authority) items = true ->
    finalize (collection_kind authority) (syntax_input authority items) = inr syntax ->
    finalize (collection_kind authority) (value_input authority items) = inr value ->
    retain_sources items = inl fault ->
    CompleteBinding authority row args state
      (inl fault, ([Drain identifier; FinalizeSyntax; FinalizeValue; RetainSources], next))
| PublishComplete : forall identifier next items syntax value sources,
    admitted_row any_category authority row = true -> collection_argument args = Some identifier ->
    drain identifier state = (inr items, next) ->
    valid_positions (key_category authority) (value_category authority) items = true ->
    finalize (collection_kind authority) (syntax_input authority items) = inr syntax ->
    finalize (collection_kind authority) (value_input authority items) = inr value ->
    retain_sources items = inr sources ->
    CompleteBinding authority row args state
      (inr (Some (complete authority (source_input authority sources) syntax value)),
       ([Drain identifier; FinalizeSyntax; FinalizeValue; RetainSources], next)).

Theorem generated_collection_binding_is_complete : forall authority row args state,
  CompleteBinding authority row args state (execute authority row args state).
Proof.
  intros authority row args state. unfold execute.
  destruct (admitted_row any_category authority row) eqn:RowCheck.
  - destruct (collection_argument args) as [identifier |] eqn:Arguments.
    + destruct (drain identifier state) as [drained next] eqn:Drained.
      destruct drained as [fault | items].
      * eapply RejectDrain; eauto.
      * destruct (valid_positions (key_category authority) (value_category authority) items) eqn:Positions.
        -- destruct (finalize (collection_kind authority) (syntax_input authority items)) as [fault | syntax] eqn:Syntax.
           ++ eapply RejectSyntax; eauto.
           ++ destruct (finalize (collection_kind authority) (value_input authority items)) as [fault | value] eqn:Value.
              ** eapply RejectValue; eauto.
              ** destruct (retain_sources items) as [fault | sources] eqn:Sources.
                 --- eapply RejectSources; eauto.
                 --- eapply PublishComplete; eauto.
        -- eapply RejectPositions; eauto.
    + apply RejectArguments; assumption.
  - apply RejectRow; assumption.
Qed.

End Binding.
End GeneratedCollectionSourceBinding.
