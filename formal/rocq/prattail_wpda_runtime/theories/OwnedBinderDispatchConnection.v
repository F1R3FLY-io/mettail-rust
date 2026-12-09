From Stdlib Require Import List Bool Arith Lia.
From PrattailWpdaRuntime Require Import BinderTraversalFrames TransitionBodyRelocation.
Import ListNotations.
Module B := BinderTraversalFrames.

Module OwnedBinderDispatchConnection.

Record DispatchObservation := {
  dispatch_category : nat;
  dispatch_rule : nat;
  dispatch_frame : option nat;
  dispatch_position : nat;
  dispatch_body_category : nat;
  dispatch_outer_bp : nat;
  dispatch_child_bp : nat;
  dispatch_worker : nat;
  dispatch_payload : list nat;
  dispatch_resume : B.Resume
}.

Record CachedObservation := {
  cached_original : DispatchObservation
}.

Definition retain_observation observation :=
  {| cached_original := observation |}.

Definition retained_at rows index :=
  option_map cached_original (nth_error (map retain_observation rows) index).

Theorem cached_dispatch_retains_the_complete_observation : forall rows index,
  retained_at rows index = nth_error rows index.
Proof.
  intros rows index. unfold retained_at.
  rewrite nth_error_map. destruct (nth_error rows index); reflexivity.
Qed.

Definition dispatch {Output} (worker : DispatchObservation -> Output) rows index :=
  option_map worker (retained_at rows index).

Theorem cached_dispatch_calls_the_original_worker : forall Output
  (worker : DispatchObservation -> Output) rows index,
  dispatch worker rows index = option_map worker (nth_error rows index).
Proof.
  intros. unfold dispatch.
  rewrite cached_dispatch_retains_the_complete_observation. reflexivity.
Qed.

Definition same_shared_dispatch {Output} (worker : DispatchObservation -> Output)
  rows index :=
  option_map (shared_transition worker) (retained_at rows index).

Theorem shared_dispatch_requires_no_rederived_transition : forall Output
  (worker : DispatchObservation -> Output) rows index,
  same_shared_dispatch worker rows index = option_map worker (nth_error rows index).
Proof.
  intros. unfold same_shared_dispatch.
  rewrite cached_dispatch_retains_the_complete_observation.
  destruct (nth_error rows index); reflexivity.
Qed.

Definition cached_after_classification {Error}
  (classified : (list DispatchObservation + Error)%type) :=
  match classified with
  | inl rows => inl (map retain_observation rows)
  | inr error => inr error
  end.

Theorem classifier_failure_has_no_cached_rows : forall Error (error : Error),
  cached_after_classification (inr error) = inr error.
Proof. reflexivity. Qed.

Inductive InnerPosition :=
| InnerParameter (collection : option nat)
| InnerOther.

Record ListSite := {
  site_category : nat;
  site_rule : nat;
  site_frame : nat;
  site_collection : option nat;
  site_slot : nat;
  site_inner : list InnerPosition
}.

Definition class3_slot site :=
  match site_collection site with
  | Some _ => Some (site_category site, site_rule site, site_slot site)
  | None => None
  end.

Definition source_post_splice site completed_index :=
  match site_collection site, nth_error (site_inner site) completed_index with
  | Some _, Some (InnerParameter (Some _)) =>
      Some (site_category site, site_rule site, site_frame site,
            completed_index + 2, site_slot site)
  | _, _ => None
  end.

Definition owned_post_splice site next_position :=
  match site_collection site with
  | None => None
  | Some _ =>
      if 2 <=? next_position then
        match nth_error (site_inner site) (next_position - 2) with
        | Some (InnerParameter (Some _)) =>
            Some (site_category site, site_rule site, site_frame site,
                  next_position, site_slot site)
        | _ => None
        end
      else None
  end.

Theorem class3_scope_uses_the_exact_collection_slot : forall site element,
  site_collection site = Some element ->
  class3_slot site = Some (site_category site, site_rule site, site_slot site).
Proof. intros site element H. unfold class3_slot. now rewrite H. Qed.

Theorem post_splice_keeps_frame_and_outer_slot : forall site index,
  owned_post_splice site (index + 2) = source_post_splice site index.
Proof.
  intros site index. unfold owned_post_splice, source_post_splice.
  destruct (site_collection site); [|reflexivity].
  assert (H : (2 <=? index + 2) = true) by (apply Nat.leb_le; lia).
  rewrite H.
  replace (index + 2 - 2) with index by lia.
  destruct (nth_error (site_inner site) index) as [[collection|]|];
    reflexivity.
Qed.

Theorem plain_list_never_emits_a_collection_splice : forall site next,
  site_collection site = None -> owned_post_splice site next = None.
Proof. intros site next H. unfold owned_post_splice. now rewrite H. Qed.

Inductive SourceType :=
| SBase (name : nat)
| SArrow (domain codomain : nat)
| SMultiBinder (inner : nat)
| SCollection (kind element : nat)
| SMap (key value : nat)
| SRefined (variable base predicate : nat)
| SAlias (name : nat)
| SCanonicalMulti (inner : nat)
| SKeyedPathMap (key value : nat).

Inductive OwnedType :=
| OBase (name : nat)
| OArrow (domain codomain : nat)
| OMultiBinder (inner : nat)
| OCollection (kind element : nat)
| OMap (key value : nat)
| ORefined (variable base predicate : nat)
| OUnsupported (tag : nat)
| OCanonicalMulti (inner : nat)
| OKeyedPathMap (key value : nat).

Definition own_type ty := match ty with
| SBase name => OBase name
| SArrow domain codomain => OArrow domain codomain
| SMultiBinder inner => OMultiBinder inner
| SCollection kind element => OCollection kind element
| SMap key value => OMap key value
| SRefined variable base predicate => ORefined variable base predicate
| SAlias name => OUnsupported name
| SCanonicalMulti inner => OCanonicalMulti inner
| SKeyedPathMap key value => OKeyedPathMap key value
end.

Inductive TypeObservation :=
| BaseName (name : nat)
| TypeChildren (children : list nat)
| TypeRefusal.

Definition source_type_observation ty := match ty with
| SBase name => BaseName name
| SArrow domain codomain => TypeChildren [domain; codomain]
| SMultiBinder inner => TypeChildren [inner]
| SCollection _ element => TypeChildren [element]
| SMap key value => TypeChildren [key; value]
| SRefined _ base _ => TypeChildren [base]
| SAlias _ => TypeRefusal
| SCanonicalMulti inner => TypeChildren [inner]
| SKeyedPathMap key value => TypeChildren [key; value]
end.

Definition owned_type_observation ty := match ty with
| OBase name => BaseName name
| OArrow domain codomain => TypeChildren [domain; codomain]
| OMultiBinder inner => TypeChildren [inner]
| OCollection _ element => TypeChildren [element]
| OMap key value => TypeChildren [key; value]
| ORefined _ base _ => TypeChildren [base]
| OCanonicalMulti inner => TypeChildren [inner]
| OKeyedPathMap key value => TypeChildren [key; value]
| OUnsupported _ => TypeRefusal
end.

Definition source_arrow ty := match ty with
| SArrow domain codomain => Some (domain, codomain)
| _ => None
end.

Definition owned_arrow ty := match ty with
| OArrow domain codomain => Some (domain, codomain)
| _ => None
end.

Theorem full_type_observation_retains_every_original_child : forall ty,
  owned_type_observation (own_type ty) = source_type_observation ty.
Proof. destruct ty; reflexivity. Qed.

Theorem direct_arrow_observation_keeps_both_slots : forall ty,
  owned_arrow (own_type ty) = source_arrow ty.
Proof. destruct ty; reflexivity. Qed.

Theorem canonical_collection_keeps_its_source_kind : forall inner key value,
  own_type (SCanonicalMulti inner) <> OMultiBinder inner /\
  owned_type_observation (OCanonicalMulti inner) = TypeChildren [inner] /\
  owned_type_observation (OKeyedPathMap key value) = TypeChildren [key; value] /\
  owned_arrow (OCanonicalMulti inner) = None.
Proof. intros. repeat split; discriminate || reflexivity. Qed.

Fixpoint visit_types fuel (observe : nat -> TypeObservation)
  (pending names : list nat) : option (list nat) :=
  match pending with
  | [] => Some names
  | handle :: rest =>
      match fuel with
      | 0 => None
      | S fuel' =>
          match observe handle with
          | BaseName name => visit_types fuel' observe rest (names ++ [name])
          | TypeChildren children => visit_types fuel' observe (children ++ rest) names
          | TypeRefusal => None
          end
      end
  end.

Definition source_observer (store : nat -> SourceType) handle :=
  source_type_observation (store handle).
Definition owned_observer (store : nat -> SourceType) handle :=
  owned_type_observation (own_type (store handle)).

Theorem finite_type_visits_keep_order_and_refusal : forall fuel store pending names,
  visit_types fuel (owned_observer store) pending names =
  visit_types fuel (source_observer store) pending names.
Proof.
  induction fuel as [|fuel IH]; intros store pending names; destruct pending;
    try reflexivity.
  cbn [visit_types]. unfold owned_observer, source_observer.
  rewrite full_type_observation_retains_every_original_child.
  destruct (source_type_observation (store n)); try reflexivity; apply IH.
Qed.

Inductive ParamLeaf :=
| SimpleLeaf (ty : nat)
| ScopeLeaf (ty : nat)
| GuardLeaf.

Record RuleScopeObservation := {
  reference_names : list nat;
  opens_scope : bool;
  domain_names : list nat;
  body_names : list nat
}.

Definition empty_rule_scope :=
  {| reference_names := []; opens_scope := false;
     domain_names := []; body_names := [] |}.

Definition append_scope left right :=
  {| reference_names := reference_names left ++ reference_names right;
     opens_scope := opens_scope left || opens_scope right;
     domain_names := domain_names left ++ domain_names right;
     body_names := body_names left ++ body_names right |}.

Definition observe_leaf fuel observe arrow leaf :=
  match leaf with
  | GuardLeaf => Some empty_rule_scope
  | SimpleLeaf ty =>
      match visit_types fuel observe [ty] [] with
      | Some names => Some {| reference_names := names; opens_scope := false;
                               domain_names := []; body_names := [] |}
      | None => None
      end
  | ScopeLeaf ty =>
      match visit_types fuel observe [ty] [] with
      | None => None
      | Some names =>
          match arrow ty with
          | None => Some {| reference_names := names; opens_scope := true;
                            domain_names := []; body_names := [] |}
          | Some (domain, body) =>
              match visit_types fuel observe [domain] [],
                    visit_types fuel observe [body] [] with
              | Some domains, Some bodies =>
                  Some {| reference_names := names; opens_scope := true;
                          domain_names := domains; body_names := bodies |}
              | _, _ => None
              end
          end
      end
  end.

Definition source_leaf fuel store :=
  observe_leaf fuel (source_observer store) (fun h => source_arrow (store h)).
Definition owned_leaf fuel store :=
  observe_leaf fuel (owned_observer store) (fun h => owned_arrow (own_type (store h))).

Lemma leaf_observation_exact : forall fuel store leaf,
  owned_leaf fuel store leaf = source_leaf fuel store leaf.
Proof.
  intros fuel store leaf. unfold owned_leaf, source_leaf, observe_leaf.
  destruct leaf; try reflexivity;
    rewrite finite_type_visits_keep_order_and_refusal; try reflexivity.
  destruct (visit_types fuel (source_observer store) [ty] []); try reflexivity.
  rewrite direct_arrow_observation_keeps_both_slots.
  destruct (source_arrow (store ty)) as [[domain body]|]; try reflexivity.
  rewrite !finite_type_visits_keep_order_and_refusal. reflexivity.
Qed.

Fixpoint observe_rule (observe : ParamLeaf -> option RuleScopeObservation) leaves :=
  match leaves with
  | [] => Some empty_rule_scope
  | leaf :: rest =>
      match observe leaf with
      | None => None
      | Some first =>
          match observe_rule observe rest with
          | None => None
          | Some tail => Some (append_scope first tail)
          end
      end
  end.

Theorem full_rule_observation_keeps_edges_marks_and_seeds : forall leaves fuel store,
  observe_rule (owned_leaf fuel store) leaves =
  observe_rule (source_leaf fuel store) leaves.
Proof.
  induction leaves; intros fuel store; cbn; try reflexivity.
  rewrite leaf_observation_exact, IHleaves. reflexivity.
Qed.

Definition apply_scope_worker {Output}
  (original : RuleScopeObservation -> Output) observed :=
  option_map original observed.

Theorem original_scope_worker_receives_the_exact_observation :
  forall Output (original : RuleScopeObservation -> Output) leaves fuel store,
  apply_scope_worker original (observe_rule (owned_leaf fuel store) leaves) =
  apply_scope_worker original (observe_rule (source_leaf fuel store) leaves).
Proof.
  intros. rewrite full_rule_observation_keeps_edges_marks_and_seeds. reflexivity.
Qed.

End OwnedBinderDispatchConnection.
