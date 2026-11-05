From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteEvidence.
Import ListNotations.

Module E := RewriteEvidence.RewriteEvidence.
Module G := RewriteEvidence.G.
Module S := RewriteEvidence.S.

Module RewriteGraphStorage.

Record GraphRow := graph_row {
  graph_name : nat;
  graph_endpoint : nat;
  graph_members : list nat
}.

Definition headers rows :=
  flat_map (fun row => map (fun source => (source, graph_name row)) (graph_members row)) rows.

Theorem grouped_members_retain_exact_graph_assignments : forall rows source graph,
  In (source, graph) (headers rows) <->
  exists row, In row rows /\ graph_name row = graph /\ In source (graph_members row).
Proof.
  intros rows source graph. unfold headers. rewrite in_flat_map.
  split.
  - intros [row [Hrow Hmember]]. apply in_map_iff in Hmember.
    destruct Hmember as [member [Heq Hmember]]. inversion Heq; subst.
    exists row. auto.
  - intros [row [Hrow [Hname Hmember]]]. exists row. split; auto.
    apply in_map_iff. exists source. split; congruence.
Qed.

Definition declarations rows := map (fun row => G.declaration (graph_name row) (graph_endpoint row)) rows.

Definition source_checks theory rows :=
  NoDup (map fst (headers rows)) /\
  Forall (fun row =>
    G.lookup (graph_name row) (declarations rows) =
      Some (G.declaration (graph_name row) (graph_endpoint row)) /\
    Forall (fun index => exists rule left right,
      nth_error (S.source_rewrites theory) index = Some rule /\
      nth_error (S.terms (S.rule_arena rule)) (S.rule_left rule) = Some left /\
      nth_error (S.terms (S.rule_arena rule)) (S.rule_right rule) = Some right /\
      S.node_sort left = graph_endpoint row /\ S.node_sort right = graph_endpoint row)
      (graph_members row)) rows.

Theorem checked_storage_supplies_existing_source_assignments : forall theory rows,
  source_checks theory rows ->
  E.HeaderAssignmentsMatchSource theory (declarations rows)
    (E.header_assignments (S.source_owner theory) (headers rows)).
Proof.
  intros theory rows [Hunique Hrows]. unfold E.HeaderAssignmentsMatchSource. cbn.
  split; [reflexivity|]. split; [exact Hunique|].
  apply Forall_forall. intros [source graph] Hmember.
  apply grouped_members_retain_exact_graph_assignments in Hmember.
  destruct Hmember as [row [Hrow [Hname Hmember]]].
  apply Forall_forall with (x := row) in Hrows; auto.
  destruct Hrows as [Hlookup Hmembers].
  apply Forall_forall with (x := source) in Hmembers; auto.
  destruct Hmembers as [rule [left [right [Hrule [Hleft [Hright [Hls Hrs]]]]]]].
  exists rule, (G.declaration (graph_name row) (graph_endpoint row)), left, right.
  cbn. rewrite <- Hname. repeat split; assumption.
Qed.

Theorem checked_storage_retains_unique_source_assignment : forall theory rows source first second,
  source_checks theory rows ->
  In (source, first) (headers rows) -> In (source, second) (headers rows) -> first = second.
Proof.
  intros theory rows source first second [Hunique _] Hfirst Hsecond.
  eapply E.authored_rule_index_determines_its_assigned_graph; eauto.
Qed.

Theorem checked_storage_members_are_actual_source_indices : forall theory rows source graph,
  source_checks theory rows -> In (source, graph) (headers rows) ->
  source < length (S.source_rewrites theory).
Proof.
  intros theory rows source graph Hchecks Hmember.
  pose proof (checked_storage_supplies_existing_source_assignments theory rows Hchecks) as [_ [_ Hrows]].
  apply Forall_forall with (x := (source, graph)) in Hrows; auto.
  destruct Hrows as [rule [decl [left [right [Hrule _]]]]]. cbn in Hrule.
  apply nth_error_Some. rewrite Hrule. discriminate.
Qed.

Definition named rows source := existsb (fun entry => Nat.eqb source (fst entry)) (headers rows).

Theorem named_membership_observes_source_indices : forall rows source,
  named rows source = true <-> exists graph, In (source, graph) (headers rows).
Proof.
  intros rows source. unfold named. rewrite existsb_exists. split.
  - intros [[index graph] [Hentry Heq]]. cbn in Heq.
    apply Nat.eqb_eq in Heq. subst index. eauto.
  - intros [graph Hentry]. exists (source, graph). split; auto. cbn. apply Nat.eqb_refl.
Qed.

Inductive Origin := Equation | Rewrite (source : nat).
Record Program := program {
  program_id : nat;
  program_origin : Origin;
  program_sort : nat;
  program_executable : bool
}.

Definition unnamed rows program :=
  match program_origin program with
  | Equation => false
  | Rewrite source => negb (named rows source)
  end.

Definition default_selected rows sort upper program :=
  program_executable program &&
  (program_id program <? upper) &&
  Nat.eqb (program_sort program) sort && unnamed rows program.

Theorem named_programs_cannot_enter_default_selection : forall rows graph source p sort upper,
  In (source, graph) (headers rows) -> program_origin p = Rewrite source ->
  default_selected rows sort upper p = false.
Proof.
  intros rows graph source p sort upper Hmember Horigin.
  assert (Hnamed : named rows source = true).
  { apply named_membership_observes_source_indices. eauto. }
  unfold default_selected, unnamed. rewrite Horigin, Hnamed. cbn.
  apply andb_false_r.
Qed.

Theorem unnamed_programs_retain_existing_selection : forall rows source p sort upper,
  named rows source = false -> program_origin p = Rewrite source ->
  default_selected rows sort upper p =
  (program_executable p && (program_id p <? upper) && Nat.eqb (program_sort p) sort).
Proof.
  intros rows source p sort upper Hnamed Horigin.
  unfold default_selected, unnamed. rewrite Horigin, Hnamed. cbn. apply andb_true_r.
Qed.

Theorem equations_do_not_become_default_rewrites : forall rows p sort upper,
  program_origin p = Equation -> default_selected rows sort upper p = false.
Proof.
  intros rows p sort upper Horigin. unfold default_selected, unnamed.
  rewrite Horigin. apply andb_false_r.
Qed.

Theorem projected_program_boundary_remains_effective : forall rows p sort upper,
  upper <= program_id p -> default_selected rows sort upper p = false.
Proof.
  intros rows p sort upper Hbound. unfold default_selected.
  assert (Hfalse : (program_id p <? upper) = false) by (apply Nat.ltb_ge; exact Hbound).
  rewrite Hfalse, andb_false_r. reflexivity.
Qed.

Definition retained_mask rows programs := map (unnamed rows) programs.

Theorem retained_mask_follows_actual_program_positions : forall rows programs index p,
  nth_error programs index = Some p ->
  nth_error (retained_mask rows programs) index = Some (unnamed rows p).
Proof.
  intros rows programs index p Hlookup. unfold retained_mask.
  rewrite nth_error_map, Hlookup. reflexivity.
Qed.

Theorem retained_mask_has_exact_program_length : forall rows programs,
  length (retained_mask rows programs) = length programs.
Proof. intros. unfold retained_mask. apply length_map. Qed.

Theorem dense_program_ids_select_the_same_mask_entry : forall rows programs index p,
  (forall i q, nth_error programs i = Some q -> program_id q = i) ->
  nth_error programs index = Some p ->
  nth_error (retained_mask rows programs) (program_id p) = Some (unnamed rows p).
Proof.
  intros rows programs index p Hdense Hlookup.
  rewrite (Hdense index p Hlookup). now apply retained_mask_follows_actual_program_positions.
Qed.

Example source_index_is_not_the_program_id :
  retained_mask [graph_row 30 10 [7]]
    [program 2 (Rewrite 7) 10 true; program 7 (Rewrite 2) 10 true] = [false; true].
Proof. reflexivity. Qed.

Record GraphWire := graph_wire {
  wire_tag : nat;
  wire_endpoint : nat;
  wire_members : list nat
}.

Definition encode_graph endpoint members := graph_wire 5 endpoint members.
Definition decode_graph expected_count wire :=
  if Nat.eqb (wire_tag wire) 5 && Nat.eqb (length (wire_members wire)) expected_count
  then Some (wire_endpoint wire, wire_members wire) else None.

Definition compile_graph resolve row :=
  option_map (fun endpoint => encode_graph endpoint (graph_members row))
    (resolve (graph_endpoint row)).

Theorem image_transport_resolves_only_the_actual_endpoint : forall resolve row endpoint,
  resolve (graph_endpoint row) = Some endpoint ->
  compile_graph resolve row = Some (encode_graph endpoint (graph_members row)).
Proof. intros resolve row endpoint Hresolve. unfold compile_graph. now rewrite Hresolve. Qed.

Record GraphRead := graph_read {
  read_sort_id : nat;
  read_payload : GraphWire;
  read_count : nat
}.

Definition decode_branch expected_id source observation :=
  match source, observation with
  | Some row, Some read =>
    if Nat.eqb (read_sort_id read) expected_id &&
       Nat.eqb (read_count read) (length (graph_members row))
    then decode_graph (read_count read) (read_payload read)
    else None
  | _, _ => None
  end.

Theorem graph_branch_reads_the_source_kind_id_count_and_payload : forall row endpoint id,
  decode_branch id (Some row)
    (Some (graph_read id (encode_graph endpoint (graph_members row)) (length (graph_members row)))) =
  Some (endpoint, graph_members row).
Proof.
  intros. unfold decode_branch, decode_graph, encode_graph. cbn.
  repeat rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem legacy_source_kind_cannot_select_the_graph_branch : forall id observation,
  decode_branch id None observation = None.
Proof. reflexivity. Qed.

Theorem failed_primitive_reads_publish_no_graph : forall id source,
  decode_branch id source None = None.
Proof. intros id [row|]; reflexivity. Qed.

Theorem wrong_dense_id_publishes_no_graph : forall id source read,
  read_sort_id read <> id -> decode_branch id source (Some read) = None.
Proof.
  intros id [row|] read Hwrong; [|reflexivity]. unfold decode_branch.
  apply Nat.eqb_neq in Hwrong. now rewrite Hwrong.
Qed.

Theorem wrong_source_count_publishes_no_graph : forall id row read,
  read_count read <> length (graph_members row) ->
  decode_branch id (Some row) (Some read) = None.
Proof.
  intros id row read Hwrong. unfold decode_branch.
  apply Nat.eqb_neq in Hwrong. rewrite Hwrong, andb_false_r. reflexivity.
Qed.

Definition qualify_host_graph qualify row :=
  match graph_members row with
  | [] => Some (graph_row (qualify (graph_name row)) (qualify (graph_endpoint row)) [])
  | _ => None
  end.

Theorem host_graph_qualification_retains_type_without_program_references : forall qualify row result,
  qualify_host_graph qualify row = Some result ->
  graph_name result = qualify (graph_name row) /\
  graph_endpoint result = qualify (graph_endpoint row) /\
  graph_members row = [] /\ headers [result] = [].
Proof.
  intros qualify [name endpoint members] result Hqualified.
  unfold qualify_host_graph in Hqualified. cbn in Hqualified.
  destruct members; [|discriminate]. inversion Hqualified; subst. repeat split; reflexivity.
Qed.

Theorem host_graph_references_cannot_be_reinterpreted_as_guest_references : forall qualify row,
  graph_members row <> [] -> qualify_host_graph qualify row = None.
Proof.
  intros qualify [name endpoint [|source members]] Hnonempty; [contradiction|reflexivity].
Qed.

Theorem graph_wire_retains_endpoint_and_ordered_source_indices : forall endpoint members,
  decode_graph (length members) (encode_graph endpoint members) = Some (endpoint, members).
Proof. intros. unfold decode_graph, encode_graph. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

Theorem graph_wire_does_not_accept_a_legacy_tag : forall wire count,
  wire_tag wire < 5 -> decode_graph count wire = None.
Proof.
  intros wire count Htag. unfold decode_graph.
  assert (Hfalse : Nat.eqb (wire_tag wire) 5 = false) by (apply Nat.eqb_neq; lia).
  rewrite Hfalse. reflexivity.
Qed.

Theorem graph_wire_checks_the_source_member_count : forall endpoint members count,
  length members <> count -> decode_graph count (encode_graph endpoint members) = None.
Proof.
  intros endpoint members count Hcount. unfold decode_graph, encode_graph. cbn.
  apply Nat.eqb_neq in Hcount. now rewrite Hcount.
Qed.

End RewriteGraphStorage.
