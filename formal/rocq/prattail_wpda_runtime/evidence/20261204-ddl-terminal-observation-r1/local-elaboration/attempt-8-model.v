From Stdlib Require Import List String Bool Arith Lia.
From PrattailWpdaRuntime Require Import SeparatedTerminalObservation.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Module DdlTerminalObservation.
Module E := SeparatedTerminalObservation.SeparatedTerminalObservation.

Inductive SepKind := MultipleBinder | Collection (key_value : option string).
Record NativeRecipe := {
  opening : string;
  closing : string;
  separator : string;
  key_value : option string
}.
Inductive Form :=
| Literal (text : string)
| ParamField | TokenCapture | GuestCapture | Zip
| DirectSep (name : nat) (text : string)
| OptionalBody | MapBody
| ChainedMapZipSep (text : string)
| UnsupportedChain
| Native (fields : NativeRecipe).
Inductive Source := SourceNode (form : Form) (children : list Source).

Inductive Spec :=
| Atom (observation : E.Observation)
| Block (items : list Spec)
| OptionalSpec (items : list Spec)
| MapSpec (items : list Spec)
| ZipSpec (body : Spec)
| SepSpec (text : string) (body : Spec)
| Refused.

Fixpoint concatenate (parts : list (option (list string))) : option (list string) :=
  match parts with
  | [] => Some []
  | None :: _ => None
  | Some prefix :: rest =>
      match concatenate rest with
      | None => None
      | Some suffix => Some (List.app prefix suffix)
      end
  end.

Fixpoint erase (item : Spec) : option (list string) :=
  match item with
  | Atom observation => Some (E.emit observation)
  | Block items | OptionalSpec items | MapSpec items =>
      concatenate (map erase items)
  | ZipSpec body => erase body
  | SepSpec text body => option_map (List.app (E.nonempty text)) (erase body)
  | Refused => None
  end.

Definition flat_chain_member node :=
  match node with
  | SourceNode (Literal _) [] | SourceNode ParamField []
  | SourceNode TokenCapture [] | SourceNode GuestCapture [] => true
  | _ => false
  end.
Definition flat_chain children := forallb flat_chain_member children.

Section Connection.
Variable lookup : nat -> option SepKind.
Variable original_trim : string -> string.

Definition native_rows fields : list E.Observation :=
  let trimmed := original_trim (opening fields) in
  [E.Terminal trimmed] ++
  (if String.eqb (opening fields) trimmed then [] else [E.Terminal "("]) ++
  [E.Collection (separator fields) (key_value fields); E.Terminal (closing fields)].

Fixpoint original_bridge (node : Source) : Spec :=
  match node with SourceNode form children =>
    match form with
    | Literal text => Atom (E.Terminal text)
    | ParamField | TokenCapture | GuestCapture | Zip => Atom E.Other
    | DirectSep name text =>
        match lookup name with
        | Some MultipleBinder => Atom (E.BinderCollection text)
        | Some (Collection kv) => Atom (E.Collection text kv)
        | None => Refused
        end
    | OptionalBody => OptionalSpec (map original_bridge children)
    | MapBody => MapSpec (map original_bridge children)
    | ChainedMapZipSep text =>
        if flat_chain children then
          SepSpec text (ZipSpec (MapSpec (map original_bridge children)))
        else Refused
    | UnsupportedChain => Refused
    | Native fields => Block (map Atom (native_rows fields))
    end
  end.

Definition step (node : Source) : option (list E.Observation * list Source) :=
  match node with SourceNode form children =>
    match form with
    | Literal text => Some ([E.Terminal text], [])
    | ParamField | TokenCapture | GuestCapture | Zip => Some ([], [])
    | DirectSep name text =>
        match lookup name with
        | Some MultipleBinder => Some ([E.BinderCollection text], [])
        | Some (Collection kv) => Some ([E.Collection text kv], [])
        | None => None
        end
    | OptionalBody | MapBody => Some ([], children)
    | ChainedMapZipSep text =>
        if flat_chain children then Some ([E.Sep text], children) else None
    | UnsupportedChain => None
    | Native fields => Some (native_rows fields, [])
    end
  end.

Definition original_roster (work : list Source) :=
  concatenate (map (fun node => erase (original_bridge node)) work).

Fixpoint run (fuel : nat) (work : list Source) : option (list string) :=
  match work with
  | [] => Some []
  | node :: rest =>
      match fuel with
      | 0 => None
      | S available =>
          match step node with
          | None => None
          | Some (rows, children) =>
              option_map (List.app (E.collected rows))
                (run available (List.app children rest))
          end
      end
  end.

Fixpoint size (node : Source) : nat :=
  match node with SourceNode _ children =>
    S (fold_right (fun child total => size child + total) 0 children)
  end.
Definition work_size := fold_right (fun node total => size node + total) 0.

Local Lemma concatenate_append : forall first second,
  concatenate (first ++ second) =
  match concatenate first with
  | None => None
  | Some prefix => option_map (List.app prefix) (concatenate second)
  end.
Proof.
  induction first as [|head rest IH]; intros second.
  - cbn. destruct (concatenate second); reflexivity.
  - destruct head as [prefix|]; cbn; [|reflexivity].
    rewrite IH. destruct (concatenate rest), (concatenate second); cbn; auto.
    now rewrite app_assoc.
Qed.

Local Lemma erased_atoms : forall rows,
  concatenate (map erase (map Atom rows)) = Some (E.collected rows).
Proof.
  induction rows as [|row rest IH]; cbn; auto.
  rewrite IH. reflexivity.
Qed.

Local Lemma original_step : forall node,
  erase (original_bridge node) =
  match step node with
  | None => None
  | Some (rows, children) =>
      option_map (List.app (E.collected rows)) (original_roster children)
  end.
Proof.
  intros [form children]; destruct form; cbn [step original_bridge erase].
  all: try reflexivity.
  - destruct (lookup name) as [[|kv]|]; cbn; now rewrite ?app_nil_r.
  - unfold original_roster. rewrite map_map.
    destruct (concatenate (map (fun child => erase (original_bridge child)) children)); reflexivity.
  - unfold original_roster. rewrite map_map.
    destruct (concatenate (map (fun child => erase (original_bridge child)) children)); reflexivity.
  - destruct (flat_chain children); cbn; auto.
    unfold original_roster. rewrite map_map.
    cbn [E.collected E.emit]. now rewrite app_nil_r.
  - rewrite erased_atoms. cbn. now rewrite app_nil_r.
Qed.

Local Lemma step_size : forall node rows children,
  step node = Some (rows, children) -> work_size children < size node.
Proof.
  intros [form nested] rows children H; destruct form; cbn [step] in H.
  all: repeat match type of H with
    | context [lookup ?name] => destruct (lookup name) as [[|kv]|]
    | context [flat_chain ?items] => destruct (flat_chain items)
    end.
  all: inversion H; subst; unfold work_size; cbn; lia.
Qed.

Local Lemma work_size_append : forall first second,
  work_size (first ++ second) = work_size first + work_size second.
Proof.
  unfold work_size; induction first; intros; cbn; [lia|].
  rewrite IHfirst; lia.
Qed.

Theorem admitted_worklist_preserves_original_terminal_erasure : forall fuel work,
  work_size work <= fuel -> run fuel work = original_roster work.
Proof.
  induction fuel as [|available IH]; intros work Hsize.
  - destruct work as [|node rest]; [reflexivity|].
    unfold work_size in Hsize; destruct node; cbn in Hsize; lia.
  - destruct work as [|node rest]; [reflexivity|].
    cbn [run]. unfold original_roster; cbn [map concatenate].
    rewrite original_step.
    destruct (step node) as [[rows children]|] eqn:Hstep; cbn; auto.
    rewrite IH.
    + unfold original_roster. rewrite map_app, concatenate_append.
      destruct (concatenate (map (fun node => erase (original_bridge node)) children)); cbn; auto.
      destruct (concatenate (map (fun node => erase (original_bridge node)) rest)); cbn; auto.
      now rewrite app_assoc.
    + pose proof (step_size node rows children Hstep).
      rewrite work_size_append. unfold work_size in *; cbn in Hsize. lia.
Qed.

End Connection.
Print Assumptions admitted_worklist_preserves_original_terminal_erasure.
End DdlTerminalObservation.
