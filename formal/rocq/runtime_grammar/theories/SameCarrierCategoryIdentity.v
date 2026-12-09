(** * Structural membership and nominal identity of same-carrier categories

    Categories can share one carrier: [Bool] and [Flag] of one owner, one name
    of two owners, or one name of a guest category and a host sort. A literal
    holds bytes and no category; its constructing category travels beside it as
    [CarrierProjection.native_endpoint]. Identity by carrier would let a value
    of one category pass as a value of another, so the public FLT boundary
    (leaf mettail-m1-component-9093-1) decides by the constructing category.
    The nominal test [category_relation] reads no body. The structural test
    [structural_member], a literal of the carrier kind inside the carrier
    domain, reads no category. [decision_table] combines them:
<<
      category_relation                          member          not a member
      SameCategory                               Accept          RefuseCarrier
      SiblingCategory: one owner, two names      RefuseCategory  RefuseCategory
      EqualNameOtherOwner: two owners, one name  RefuseCategory  RefuseCategory
      EqualNameOtherSide: guest and host         RefuseCategory  RefuseCategory
      UnrelatedCategory: every other pair        RefuseCategory  RefuseCategory
>>
    A forged expected category is any category but the constructing one, and it
    is refused even for a member. The theory proves every row and every verdict
    exact and gives counterexamples to identity by carrier. For the input
    category and the carrier of a binding, the decision is the acceptance
    condition of [CarrierProjection.transport], so no value semantics is added.
    It has no hypothesis and no axiom. Leaves 9093-2 and 9093-3 enforce the law
    at service, channel, projection and pattern-hole admission.
*)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From RuntimeGrammar Require Import TypedProjectionRelation HostProfileLifecycle
  CarrierProjection CarrierProjectionBinding.
Import ListNotations.

Module SameCarrierCategoryIdentity.
Module P := TypedProjectionRelation.TypedProjectionRelation.
Module A := TypedProjectionRelation.InstalledProjectionAdapter.
Module H := HostProfileLifecycle.HostProfileLifecycle.
Module C := CarrierProjection.CarrierProjection.
Module B := CarrierProjectionBinding.CarrierProjectionBinding.

(** The side, the owner (the host profile of a host sort) and the name of a category. *)
Definition on_guest_side (category : P.Endpoint) : bool :=
  match category with P.Guest _ _ => true | P.Host _ _ => false end.
Definition category_owner (category : P.Endpoint) : nat :=
  match category with P.Guest owner _ | P.Host owner _ => owner end.
Definition category_name (category : P.Endpoint) : nat :=
  match category with P.Guest _ name | P.Host _ name => name end.

Inductive CategoryRelation := SameCategory | SiblingCategory | EqualNameOtherOwner
  | EqualNameOtherSide | UnrelatedCategory.

(** The nominal test. *)
Definition category_relation (constructed expected : P.Endpoint) : CategoryRelation :=
  match Bool.eqb (on_guest_side constructed) (on_guest_side expected),
        Nat.eqb (category_owner constructed) (category_owner expected),
        Nat.eqb (category_name constructed) (category_name expected) with
  | true, true, true => SameCategory
  | true, true, false => SiblingCategory
  | true, false, true => EqualNameOtherOwner
  | true, false, false => UnrelatedCategory
  | false, _, true => EqualNameOtherSide
  | false, _, false => UnrelatedCategory
  end.

(** The specification of each row: what it states about the two categories. *)
Definition row_holds (row : CategoryRelation) (constructed expected : P.Endpoint) : Prop :=
  let same_side := on_guest_side constructed = on_guest_side expected in
  let same_owner := category_owner constructed = category_owner expected in
  let same_name := category_name constructed = category_name expected in
  match row with
  | SameCategory => constructed = expected
  | SiblingCategory => same_side /\ same_owner /\ ~ same_name
  | EqualNameOtherOwner => same_side /\ ~ same_owner /\ same_name
  | EqualNameOtherSide => ~ same_side /\ same_name
  | UnrelatedCategory => ~ same_name /\ (~ same_side \/ ~ same_owner)
  end.

(** Every row is exact. The proof enumerates the sides of both categories,
    equal and unequal owners, equal and unequal names, and the five rows. *)
Theorem category_relation_exact : forall row constructed expected,
  category_relation constructed expected = row <-> row_holds row constructed expected.
Proof.
  intros row [owner name|owner name] [other_owner other_name|other_owner other_name];
    unfold category_relation, row_holds, on_guest_side, category_owner, category_name,
      Bool.eqb; cbn;
    (destruct (Nat.eqb owner other_owner) eqn:Owner;
       [apply Nat.eqb_eq in Owner|apply Nat.eqb_neq in Owner]);
    (destruct (Nat.eqb name other_name) eqn:Name;
       [apply Nat.eqb_eq in Name|apply Nat.eqb_neq in Name]);
    destruct row; cbn; intuition congruence.
Qed.

Corollary same_category_relation_exact : forall constructed expected,
  category_relation constructed expected = SameCategory <-> constructed = expected.
Proof. intros constructed expected. exact (category_relation_exact SameCategory _ _). Qed.

Inductive Verdict := Accept | RefuseCategory | RefuseCarrier.

(** The decision table. The nominal test is read first. *)
Definition decision_table (relation : CategoryRelation) (member : bool) : Verdict :=
  match relation, member with
  | SameCategory, true => Accept
  | SameCategory, false => RefuseCarrier
  | SiblingCategory, _ | EqualNameOtherOwner, _ | EqualNameOtherSide, _
  | UnrelatedCategory, _ => RefuseCategory
  end.

Section Boundary.
Variable in_domain : C.Descriptor -> list nat -> bool.

(** The structural test. It reads a carrier and a body and no category. *)
Definition structural_member (carrier : C.Descriptor) (body : C.NativeBody) : bool :=
  match body with
  | C.Literal kind bytes => Nat.eqb kind (C.descriptor_kind carrier) && in_domain carrier bytes
  | C.Constructor _ | C.PrivateName _ | C.OpenVariable _ => false
  end.

Definition boundary_decision (expected : P.Endpoint) (carrier : C.Descriptor)
    (value : C.NativeTerm) : Verdict :=
  decision_table (category_relation (C.native_endpoint value) expected)
    (structural_member carrier (C.native_body value)).

(** Every verdict is exact. By the third clause, rows two to five, and so
    every forged expected category, refuse every body, a member included. *)
Theorem boundary_decision_exact : forall expected carrier value,
  (boundary_decision expected carrier value = Accept <->
     C.native_endpoint value = expected /\
     structural_member carrier (C.native_body value) = true) /\
  (boundary_decision expected carrier value = RefuseCarrier <->
     C.native_endpoint value = expected /\
     structural_member carrier (C.native_body value) = false) /\
  (boundary_decision expected carrier value = RefuseCategory <->
     C.native_endpoint value <> expected).
Proof.
  intros expected carrier value. unfold boundary_decision, decision_table.
  destruct (A.endpoint_eq_dec (C.native_endpoint value) expected) as [Identity|Different].
  - rewrite (proj2 (same_category_relation_exact _ _) Identity).
    destruct (structural_member carrier (C.native_body value)); cbn; intuition congruence.
  - destruct (category_relation (C.native_endpoint value) expected) eqn:Row;
      try (apply same_category_relation_exact in Row);
      destruct (structural_member carrier (C.native_body value)); cbn; intuition congruence.
Qed.

(** Counterexample to identity by carrier: a structural member is accepted
    under the category that constructed it and under no other category. *)
Theorem member_is_accepted_only_under_its_own_category :
  forall constructed expected carrier body,
  structural_member carrier body = true ->
  (boundary_decision expected carrier (C.native_term constructed body) = Accept <->
   constructed = expected).
Proof.
  intros constructed expected carrier body Member.
  destruct (boundary_decision_exact expected carrier (C.native_term constructed body))
    as [Acceptance _].
  split.
  - intros Accepted. apply (proj1 Acceptance) in Accepted as [Identity _]. exact Identity.
  - intros Identity. apply (proj2 Acceptance). split; [exact Identity|exact Member].
Qed.

(** Preservation. For the input category and the carrier of a binding, the
    decision is the acceptance condition of the existing transport, and an
    accepted value keeps its body and takes the output category of the binding. *)
Theorem boundary_decision_is_transport_acceptance : forall binding value,
  C.carrier_kinds_match binding = true ->
  (boundary_decision (C.input_endpoint binding) (C.binding_descriptor binding) value = Accept <->
   exists output, C.transport in_domain binding binding value = Some output /\
     C.native_body output = C.native_body value /\
     C.native_endpoint output = C.output_endpoint binding).
Proof.
  intros binding [endpoint body] Kinds.
  destruct (boundary_decision_exact (C.input_endpoint binding)
    (C.binding_descriptor binding) (C.native_term endpoint body)) as [Acceptance _].
  split.
  - intros Accepted. apply (proj1 Acceptance) in Accepted as [Identity Member].
    unfold structural_member in Member. cbn in Identity, Member. subst endpoint.
    destruct body as [kind bytes|tag|identity|index]; cbn in Member;
      try discriminate Member.
    apply andb_true_iff in Member as [Kind Domain]. apply Nat.eqb_eq in Kind. subst kind.
    eexists. split; [exact (C.admitted_literal_transport in_domain binding bytes Kinds Domain)|].
    split; reflexivity.
  - intros [output [Run _]].
    apply C.transport_exact in Run as [_ [_ [bytes [Input [Domain _]]]]].
    injection Input as Endpoint Body. subst endpoint body.
    apply (proj2 Acceptance). split; [reflexivity|].
    unfold structural_member. cbn. rewrite Nat.eqb_refl, Domain. reflexivity.
Qed.
End Boundary.

(** Concrete counterexample. Owner 1 declares [Bool] (category 7) and [Flag]
    (category 8) over host sort 3 of profile 1, whose only scalar entry is a
    Boolean carrier, so both selections return that one entry. The literal for
    true constructed as [Bool] is accepted as [Bool] and refused as [Flag], as
    category 7 of owner 2 and as host sort 7. The carrier refuses byte 2. *)
Definition boolean_codec := H.codec_identity 0 0 0 0.
Definition boolean_carrier := C.descriptor 0 0 0 boolean_codec.
Definition boolean_entry := B.scalar_entry 3 (B.SemanticTransit 0 0 0) None boolean_carrier.
Definition boolean_profile := B.compiled_profile 1 0 0
  (H.provider boolean_codec (H.layout 0 0 0 []) true) [] [] [boolean_entry].
Definition boolean_declaration (id category : nat) :=
  B.declaration id (P.signature 1 category 1 3) [P.GuestToHost] true 0 0 0 0.
Definition bool_and_flag_source :=
  B.source 1 0 0 0 [boolean_declaration 0 7; boolean_declaration 1 8].
Definition boolean_domain (_ : C.Descriptor) (bytes : list nat) : bool :=
  match bytes with [bit] => Nat.leb bit 1 | _ => false end.
Definition decide_bool_literal (expected : P.Endpoint) (bit : nat) : Verdict :=
  boundary_decision boolean_domain expected boolean_carrier
    (C.native_term (P.Guest 1 7) (C.Literal 0 [bit])).

Example bool_and_flag_share_one_carrier_and_stay_distinct :
  B.source_selection bool_and_flag_source boolean_profile 0 P.GuestToHost =
    Some (boolean_declaration 0 7, boolean_entry) /\
  B.source_selection bool_and_flag_source boolean_profile 1 P.GuestToHost =
    Some (boolean_declaration 1 8, boolean_entry) /\
  category_relation (P.Guest 1 7) (P.Guest 1 8) = SiblingCategory /\
  category_relation (P.Guest 1 7) (P.Guest 2 7) = EqualNameOtherOwner /\
  category_relation (P.Guest 1 7) (P.Host 1 7) = EqualNameOtherSide /\
  decide_bool_literal (P.Guest 1 7) 1 = Accept /\
  decide_bool_literal (P.Guest 1 7) 2 = RefuseCarrier /\
  decide_bool_literal (P.Guest 1 8) 1 = RefuseCategory /\
  decide_bool_literal (P.Guest 2 7) 1 = RefuseCategory /\
  decide_bool_literal (P.Host 1 7) 1 = RefuseCategory.
Proof. repeat split; vm_compute; reflexivity. Qed.

Print Assumptions member_is_accepted_only_under_its_own_category.
Print Assumptions boundary_decision_is_transport_acceptance.
Print Assumptions bool_and_flag_share_one_carrier_and_stay_distinct.
End SameCarrierCategoryIdentity.
