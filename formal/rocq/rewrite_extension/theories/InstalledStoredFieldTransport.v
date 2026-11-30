From Stdlib Require Import List Bool PeanoNat Lia Strings.String Strings.Ascii
  NArith ZArith Numbers.DecimalString.
From RuntimeGrammar Require Import NativeReflectionCodec.
From IntegratedRewrite Require Import RewriteProjectionBytes MonikerLeafOperations
  RewriteExpectedScopeTyping.
Import ListNotations.
Module B := RewriteProjectionBytes.RewriteProjectionBytes.
Module M := KernelOperatorMaterialization.KernelOperatorMaterialization.
Module L := MonikerLeafOperations.KnownRosterLeaves.
Module I := NativeReflectionCodec.NativeReflectionCodec.
Module E := RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.
Module O := RewriteExpectedScopeTyping.O.
Module F := RewriteExpectedScopeTyping.F.
Module C := RewriteExpectedScopeTyping.C.
Module D := RewriteExpectedScopeTyping.D.

Module InstalledStoredFieldTransport.

Definition u32 (value : N) := (value < 4294967296)%N.
Definition u32b (value : N) := (value <? 4294967296)%N.
Definition decimal value := I.encode_integer (Z.of_N value).
Definition read_decimal text :=
  match I.decode_integer text with
  | Some value => if (Z.leb 0 value && Z.ltb value 4294967296)%Z
      then Some (Z.to_N value) else None
  | None => None
  end.

Lemma u32_i128 : forall value, u32 value -> I.in_i128 (Z.of_N value) = true.
Proof.
  intros value H. unfold u32 in H. unfold I.in_i128.
  apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt];
    cbn; lia.
Qed.

Theorem decimal_round_trip : forall value,
  u32 value -> read_decimal (decimal value) = Some value.
Proof.
  intros value H. unfold read_decimal, decimal.
  rewrite I.decode_encoded_integer by now apply u32_i128.
  assert (Hz : (Z.leb 0 (Z.of_N value) && Z.ltb (Z.of_N value) 4294967296)%Z = true).
  { apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; unfold u32 in H; lia. }
  rewrite Hz, N2Z.id. reflexivity.
Qed.

Theorem decimal_success_is_canonical : forall text value,
  read_decimal text = Some value -> decimal value = text /\ u32 value.
Proof.
  intros text value H. unfold read_decimal in H.
  destruct (I.decode_integer text) as [z|] eqn:Hz; try discriminate.
  destruct (Z.leb 0 z && Z.ltb z 4294967296)%Z eqn:Hbound; try discriminate.
  inversion H; subst value. apply andb_true_iff in Hbound.
  destruct Hbound as [Hlo Hhi]. apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi.
  apply I.encode_decoded_integer in Hz. split.
  - unfold decimal. rewrite Z2N.id by exact Hlo. exact (proj1 Hz).
  - unfold u32. lia.
Qed.

Fixpoint no_slash text := match text with
  | EmptyString => True
  | String first rest => first <> "/"%char /\ no_slash rest
  end.

Lemma decimal_has_no_separator : forall value, no_slash (decimal value).
Proof.
  intros value. unfold decimal, I.encode_integer.
  assert (H : forall digits, no_slash (DecimalString.NilEmpty.string_of_uint digits)).
  { intros digits. induction digits; cbn; intuition discriminate. }
  destruct (Z.to_int (Z.of_N value)); cbn; auto. split; [discriminate|auto].
Qed.

Fixpoint strip_prefix prefix text := match prefix, text with
  | EmptyString, _ => Some text
  | String p ps, String c cs => if Ascii.eqb p c then strip_prefix ps cs else None
  | _, _ => None
  end.
Lemma strip_written_prefix : forall prefix tail,
  strip_prefix prefix (String.append prefix tail) = Some tail.
Proof. induction prefix; intros; cbn; [reflexivity|]. now rewrite Ascii.eqb_refl, IHprefix. Qed.

Fixpoint split_first text : string * option string := match text with
  | EmptyString => (EmptyString, None)
  | String first rest => if Ascii.eqb first "/"%char then (EmptyString, Some rest)
      else let '(head, tail) := split_first rest in (String first head, tail)
  end.
Lemma split_written_parts : forall first rest,
  no_slash first -> split_first (String.append first (String "/"%char rest)) = (first, Some rest).
Proof.
  induction first; intros rest H; cbn; [reflexivity|].
  destruct H as [Hfirst Hrest]. apply Ascii.eqb_neq in Hfirst.
  rewrite Hfirst, IHfirst by exact Hrest. reflexivity.
Qed.

Inductive Field := Scope (multiple : bool) (arity : N) (body : nat)
                 | Bound (depth slot : N).
Definition field_fits field := match field with
  | Scope _ arity _ => u32 arity
  | Bound depth slot => u32 depth /\ u32 slot
  end.
Definition field_label field := match field with
  | Scope multiple arity _ => String.append
      (if multiple then "^scope/1/1/"%string else "^scope/1/0/"%string) (decimal arity)
  | Bound depth slot => String.append "^bound/1/"%string
      (String.append (decimal depth) (String "/"%char (decimal slot)))
  end.
Definition field_children field := match field with Scope _ _ body => [body] | Bound _ _ => [] end.
Definition parse_field label children :=
  match strip_prefix "^scope/1/0/" label with
  | Some tail => match read_decimal tail, children with
      | Some arity, [body] => Some (Scope false arity body) | _, _ => None end
  | None => match strip_prefix "^scope/1/1/" label with
    | Some tail => match read_decimal tail, children with
        | Some arity, [body] => Some (Scope true arity body) | _, _ => None end
    | None => match strip_prefix "^bound/1/" label with
      | Some tail => let '(first, rest) := split_first tail in
          match rest, children with
          | Some last, [] => match read_decimal first, read_decimal last with
              | Some depth, Some slot => Some (Bound depth slot) | _, _ => None end
          | _, _ => None end
      | None => None end
    end
  end.
Definition read_field owner actual label children :=
  if Nat.eqb owner actual then
    match parse_field label children with
    | Some field => if String.eqb (field_label field) label then Some field else None
    | None => None
    end
  else None.

Theorem field_round_trip : forall owner field,
  field_fits field ->
  read_field owner owner (field_label field) (field_children field) = Some field.
Proof.
  intros owner [multiple arity body|depth slot] H;
    unfold read_field; rewrite Nat.eqb_refl.
  - destruct multiple; cbn [field_label field_children parse_field strip_prefix String.append Ascii.eqb Bool.eqb];
      rewrite decimal_round_trip by exact H; cbn; rewrite String.eqb_refl; reflexivity.
  - destruct H as [Hd Hs]. cbn [field_label field_children parse_field strip_prefix String.append Ascii.eqb Bool.eqb].
    rewrite split_written_parts by apply decimal_has_no_separator.
    rewrite !decimal_round_trip by assumption. cbn. rewrite String.eqb_refl. reflexivity.
Qed.

Theorem field_success_retains_exact_label : forall owner actual label children field,
  read_field owner actual label children = Some field ->
  owner = actual /\ field_label field = label.
Proof.
  intros owner actual label children field H. unfold read_field in H.
  destruct (Nat.eqb owner actual) eqn:Ho; try discriminate.
  destruct (parse_field label children) as [parsed|]; try discriminate.
  destruct (String.eqb (field_label parsed) label) eqn:Hl; try discriminate.
  inversion H; subst. apply Nat.eqb_eq in Ho. apply String.eqb_eq in Hl. auto.
Qed.

Theorem field_encoding_is_injective : forall (owner : nat) left right,
  field_fits left -> field_fits right -> field_label left = field_label right ->
  field_children left = field_children right -> left = right.
Proof.
  intros owner left right Hl Hr Hlabel Hchildren.
  pose proof (field_round_trip owner left Hl) as H.
  rewrite Hlabel, Hchildren, field_round_trip in H by exact Hr. congruence.
Qed.

Theorem wrong_owner_refuses : forall owner actual label children,
  owner <> actual -> read_field owner actual label children = None.
Proof. intros. unfold read_field. apply Nat.eqb_neq in H. now rewrite H. Qed.

Theorem legacy_labels_remain_distinct : forall owner children,
  read_field owner owner "^lambda" children = None /\
  read_field owner owner "^multilambda" children = None /\
  read_field owner owner "^bound" children = None.
Proof. intros. unfold read_field. rewrite Nat.eqb_refl. repeat split; reflexivity. Qed.

Definition field_marker field body_marker := match field with
  | Scope _ _ _ => body_marker | Bound _ _ => false end.
Definition read_marked_field owner actual label children marker body_marker :=
  match read_field owner actual label children with
  | Some field => if Bool.eqb marker (field_marker field body_marker) then Some field else None
  | None => None end.

Theorem field_marker_round_trip : forall owner field body_marker,
  field_fits field -> read_marked_field owner owner (field_label field) (field_children field)
    (field_marker field body_marker) body_marker = Some field.
Proof.
  intros. unfold read_marked_field. rewrite field_round_trip by assumption.
  now rewrite Bool.eqb_reflx.
Qed.

Theorem field_marker_must_match_children : forall owner actual label children marker body_marker field,
  read_marked_field owner actual label children marker body_marker = Some field ->
  marker = field_marker field body_marker.
Proof.
  intros owner actual label children marker body_marker field H. unfold read_marked_field in H.
  destruct (read_field owner actual label children) as [decoded|]; try discriminate.
  destruct (Bool.eqb marker (field_marker decoded body_marker)) eqn:Hmarker; try discriminate.
  inversion H; subst. now apply Bool.eqb_prop.
Qed.

Inductive Head := ScopeHead (sort : N) (multiple : bool) (arity : N) (body : nat)
                | BoundHead (sort depth slot : N).
Definition head_fits head := match head with
  | ScopeHead sort _ arity _ => u32 sort /\ u32 arity
  | BoundHead sort depth slot => u32 sort /\ u32 depth /\ u32 slot end.
Definition bytes_eq_dec := list_eq_dec ascii_dec.
Definition word value := M.little_bytes 4 value.
Definition word_value bytes := B.little_value bytes.
Definition head_payload head := match head with
  | ScopeHead sort multiple arity _ => ascii_of_nat 0 ::
      word sort ++ [ascii_of_nat (if multiple then 1 else 0)] ++ word arity
  | BoundHead sort depth slot => ascii_of_nat 1 :: word sort ++ word depth ++ word slot
  end.
Definition head_children head := match head with ScopeHead _ _ _ body => [body] | _ => [] end.
Definition domain := list_ascii_of_string "mettail-theory-stored-field/1".
Definition head_observation head : B.OperatorObservation :=
  (4294967295%N, [domain; head_payload head]).
Definition read_word bytes := word_value (firstn 4 bytes).
Definition parse_payload payload children := match payload with
  | tag :: rest => if Ascii.eqb tag (ascii_of_nat 0) then
      match nth_error rest 4, children with
      | Some mode, [body] =>
          if Ascii.eqb mode (ascii_of_nat 0) then
            Some (ScopeHead (read_word rest) false (read_word (skipn 5 rest)) body)
          else if Ascii.eqb mode (ascii_of_nat 1) then
            Some (ScopeHead (read_word rest) true (read_word (skipn 5 rest)) body)
          else None
      | _, _ => None end
    else if Ascii.eqb tag (ascii_of_nat 1) then
      match children with [] => Some (BoundHead (read_word rest)
        (read_word (skipn 4 rest)) (read_word (skipn 8 rest))) | _ => None end
    else None
  | [] => None end.
Definition read_head (observation : B.OperatorObservation) children :=
  let '(discriminant, segments) := observation in
  if N.eqb discriminant 4294967295 then
    match segments with
    | [tag; payload] => if bytes_eq_dec tag domain then
        match parse_payload payload children with
        | Some head => if bytes_eq_dec (head_payload head) payload then Some head else None
        | None => None end
      else None
    | _ => None end
  else None.

Lemma word_recovers : forall value, u32 value -> word_value (word value) = value.
Proof.
  intros value H. apply B.bounded_little_endian_encoding_recovers_its_value.
  exact H.
Qed.
Lemma word_width : forall value, List.length (word value) = 4.
Proof. intros. apply M.little_bytes_length. Qed.
Lemma first_word : forall value rest, firstn 4 (word value ++ rest) = word value.
Proof. intros. rewrite <- (word_width value) at 1. apply B.a_known_prefix_is_recovered_by_its_length. Qed.
Lemma skip_word : forall value rest, skipn 4 (word value ++ rest) = rest.
Proof.
  intros. rewrite <- (word_width value) at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
Lemma after_word : forall value rest, nth_error (word value ++ rest) 4 = nth_error rest 0.
Proof. intros. rewrite nth_error_app2 by (rewrite word_width; lia). now rewrite word_width. Qed.
Lemma skip_word_extra : forall value rest n,
  skipn (4 + n) (word value ++ rest) = skipn n rest.
Proof.
  intros. rewrite skipn_app, skipn_all2 by (rewrite word_width; lia).
  rewrite word_width. replace (4 + n - 4) with n by lia. reflexivity.
Qed.

Theorem head_round_trip : forall head,
  head_fits head -> read_head (head_observation head) (head_children head) = Some head.
Proof.
  intros head H. unfold read_head, head_observation. cbn [fst snd]. rewrite N.eqb_refl.
  destruct (bytes_eq_dec domain domain); [|contradiction].
  destruct head as [sort multiple arity body|sort depth slot].
  - destruct H as [Hs Ha]. destruct multiple;
      cbn [head_payload head_children parse_payload]; rewrite after_word;
      cbn [nth_error Ascii.eqb]; unfold read_word;
      rewrite first_word, word_recovers by exact Hs;
      replace 5 with (4 + 1) by reflexivity;
      rewrite skip_word_extra; cbn [skipn app];
      rewrite firstn_all2 by (rewrite word_width; lia);
      rewrite word_recovers by exact Ha;
      match goal with |- _ = Some ?value =>
        change ((if bytes_eq_dec (head_payload value) (head_payload value)
          then Some value else None) = Some value) end;
      match goal with |- context[bytes_eq_dec ?a ?b] =>
        destruct (bytes_eq_dec a b); [reflexivity|contradiction] end.
  - destruct H as [Hs [Hd Hi]]. cbn [head_payload head_children parse_payload].
    unfold read_word. repeat rewrite first_word.
    rewrite word_recovers by exact Hs. rewrite skip_word, first_word, word_recovers by exact Hd.
    replace 8 with (4 + 4) by reflexivity. rewrite skip_word_extra, skip_word.
    rewrite firstn_all2 by (rewrite word_width; lia).
    rewrite word_recovers by exact Hi.
    change ((if bytes_eq_dec (head_payload (BoundHead sort depth slot))
      (head_payload (BoundHead sort depth slot)) then Some (BoundHead sort depth slot)
      else None) = Some (BoundHead sort depth slot)).
    match goal with |- context[bytes_eq_dec ?a ?b] =>
      destruct (bytes_eq_dec a b); [reflexivity|contradiction] end.
Qed.

Theorem head_success_has_exact_domain_payload : forall observation children head,
  read_head observation children = Some head -> observation = head_observation head.
Proof.
  intros [discriminant segments] children head H. unfold read_head in H.
  destruct (N.eqb discriminant 4294967295) eqn:Hd; try discriminate.
  apply N.eqb_eq in Hd. subst discriminant.
  destruct segments as [|tag [|payload [|extra rest]]]; try discriminate.
  destruct (bytes_eq_dec tag domain) as [Ht|]; try discriminate. subst tag.
  destruct (parse_payload payload children) as [parsed|]; try discriminate.
  destruct (bytes_eq_dec (head_payload parsed) payload) as [Hp|]; try discriminate.
  inversion H; subst parsed. unfold head_observation. now rewrite Hp.
Qed.

Theorem old_operator_domain_refuses : forall discriminant old payload children,
  old <> domain -> read_head (discriminant, [old; payload]) children = None.
Proof.
  intros. unfold read_head. destruct (N.eqb discriminant 4294967295); [|reflexivity].
  destruct (bytes_eq_dec old domain); [contradiction|reflexivity].
Qed.

Theorem head_encoding_is_injective : forall left right,
  head_fits left -> head_fits right -> head_observation left = head_observation right ->
  head_children left = head_children right -> left = right.
Proof.
  intros left right Hl Hr Ho Hc. pose proof (head_round_trip left Hl) as H.
  rewrite Ho, Hc, head_round_trip in H by exact Hr. congruence.
Qed.

Theorem head_payload_widths : forall sort multiple arity body depth slot,
  List.length (head_payload (ScopeHead sort multiple arity body)) = 10 /\
  List.length (head_payload (BoundHead sort depth slot)) = 13.
Proof. intros. cbn [head_payload List.length]. rewrite !length_app, !word_width. cbn. auto. Qed.

Lemma parsed_head_keeps_children : forall payload children head,
  parse_payload payload children = Some head -> head_children head = children.
Proof.
  intros [|tag rest] children head H; [discriminate|]. cbn [parse_payload] in H.
  destruct (Ascii.eqb tag (ascii_of_nat 0)).
  - destruct (nth_error rest 4) as [mode|]; try discriminate.
    destruct children as [|body [|extra tail]]; try discriminate.
    destruct (Ascii.eqb mode (ascii_of_nat 0)).
    + inversion H. reflexivity.
    + destruct (Ascii.eqb mode (ascii_of_nat 1)); inversion H. reflexivity.
  - destruct (Ascii.eqb tag (ascii_of_nat 1)); try discriminate.
    destruct children; inversion H. reflexivity.
Qed.

Theorem head_success_retains_exact_child_width : forall observation children head,
  read_head observation children = Some head -> head_children head = children.
Proof.
  intros [discriminant segments] children head H. unfold read_head in H.
  destruct (N.eqb discriminant 4294967295); try discriminate.
  destruct segments as [|tag [|payload [|extra rest]]]; try discriminate.
  destruct (bytes_eq_dec tag domain); try discriminate.
  destruct (parse_payload payload children) as [decoded|] eqn:Hp; try discriminate.
  destruct (bytes_eq_dec (head_payload decoded) payload); try discriminate.
  inversion H; subst. now apply parsed_head_keeps_children in Hp.
Qed.

Definition field_head expected field := match field with
  | Scope multiple width body => ScopeHead expected multiple width body
  | Bound depth slot => BoundHead expected depth slot end.

Theorem field_to_head_preserves_nominal_sort_and_payload : forall expected field,
  u32 expected -> field_fits field ->
  read_head (head_observation (field_head expected field)) (field_children field) =
    Some (field_head expected field).
Proof.
  intros expected [multiple width body|depth slot] He Hfield;
    apply head_round_trip; cbn [head_fits field_head field_fits] in *; tauto.
Qed.

Theorem copied_field_adopts_the_same_exact_head : forall owner expected field decoded,
  u32 expected -> field_fits field ->
  read_field owner owner (field_label field) (field_children field) = Some decoded ->
  field_head expected decoded = field_head expected field.
Proof.
  intros owner expected field decoded He Hfield Hdecode.
  rewrite field_round_trip in Hdecode by exact Hfield. now inversion Hdecode.
Qed.

Record RuntimeFrame := runtime_frame { parent : option nat; domain_sort : nat; arity : nat }.
Definition check_scope sorts function_sort multiple width current :=
  match D.lookup function_sort sorts with
  | Some (D.Function domain codomain declared_multiple) =>
      if Bool.eqb multiple declared_multiple && (multiple || Nat.eqb width 1)
      then Some (runtime_frame current domain width, codomain) else None
  | _ => None end.
Definition check_scope_head sorts expected encoded multiple width current :=
  if Nat.eqb expected encoded then check_scope sorts expected multiple width current else None.

Theorem scope_head_cannot_replace_expected_nominal_sort : forall sorts expected encoded multiple width current result,
  check_scope_head sorts expected encoded multiple width current = Some result ->
  encoded = expected /\ check_scope sorts expected multiple width current = Some result.
Proof.
  intros sorts expected encoded multiple width current result H. unfold check_scope_head in H.
  destruct (Nat.eqb expected encoded) eqn:He; try discriminate.
  apply Nat.eqb_eq in He. auto.
Qed.

Theorem checked_scope_uses_exact_function_descriptor : forall sorts function_sort multiple width current frame codomain,
  check_scope sorts function_sort multiple width current = Some (frame, codomain) ->
  D.lookup function_sort sorts = Some (D.Function (domain_sort frame) codomain multiple) /\
  parent frame = current /\ arity frame = width /\ (multiple = true \/ width = 1).
Proof.
  intros sorts function_sort multiple width current frame codomain H.
  unfold check_scope in H. destruct (D.lookup function_sort sorts) as [descriptor|] eqn:Hd; try discriminate.
  destruct descriptor; try discriminate.
  destruct (Bool.eqb multiple multiple0 && (multiple || Nat.eqb width 1)) eqn:Hkind; try discriminate.
  apply andb_true_iff in Hkind. destruct Hkind as [Hmultiple Hwidth].
  apply Bool.eqb_prop in Hmultiple. subst multiple0.
  inversion H; subst frame codomain. cbn. repeat split; try assumption; try reflexivity.
  apply orb_true_iff in Hwidth. destruct Hwidth; [auto|right; now apply Nat.eqb_eq].
Qed.
Fixpoint lookup_frame (frames : list RuntimeFrame) current depth :=
  match current with
  | None => None
  | Some index => match nth_error frames index with
    | None => None
    | Some selected => match depth with
      | 0 => Some selected
      | S rest => lookup_frame frames (parent selected) rest
      end
    end
  end.
Inductive FramePath (frames : list RuntimeFrame) : option nat -> list O.Frame -> Prop :=
| path_empty : FramePath frames None []
| path_link : forall index actual logical tail,
    nth_error frames index = Some actual ->
    arity actual = List.length (O.frame_roster logical) ->
    Forall (fun binding => F.binder_category binding = domain_sort actual) (O.frame_roster logical) ->
    FramePath frames (parent actual) tail ->
    FramePath frames (Some index) (logical :: tail).

Theorem indexed_lookup_refines_nearest_frame : forall frames current logical depth actual,
  FramePath frames current logical -> lookup_frame frames current depth = Some actual ->
  exists selected, nth_error logical depth = Some selected /\
    arity actual = List.length (O.frame_roster selected) /\
    Forall (fun binding => F.binder_category binding = domain_sort actual) (O.frame_roster selected).
Proof.
  intros frames current logical depth actual Hpath. revert depth actual.
  induction Hpath; intros depth found Hlookup; [destruct depth; discriminate|].
  destruct depth; cbn [lookup_frame] in Hlookup; rewrite H in Hlookup.
  - inversion Hlookup; subst. exists logical. auto.
  - destruct (IHHpath _ _ Hlookup) as [selected [Hnth [Ha Hsort]]].
    exists selected. auto.
Qed.

Definition check_bound frames current expected encoded depth slot :=
  if Nat.eqb expected encoded then match lookup_frame frames current depth with
    | Some selected => Nat.eqb expected (domain_sort selected) && Nat.ltb slot (arity selected)
    | None => false end
  else false.

Theorem checked_bound_has_exact_nominal_binding : forall frames current logical
    expected encoded depth slot maximum ambient lookup,
  FramePath frames current logical -> check_bound frames current expected encoded depth slot = true ->
  depth <= maximum -> exists selected binding,
    nth_error logical depth = Some selected /\
    E.ReferenceCarrier maximum logical ambient lookup (O.frame_domain selected)
      (C.BoundVariable depth slot) binding /\
    F.binder_category binding = expected /\ encoded = expected.
Proof.
  intros frames current logical expected encoded depth slot maximum ambient lookup Hp Hc Hdepth.
  unfold check_bound in Hc. destruct (Nat.eqb expected encoded) eqn:He; try discriminate.
  apply Nat.eqb_eq in He.
  destruct (lookup_frame frames current depth) as [actual|] eqn:Hl; try discriminate.
  apply andb_true_iff in Hc. destruct Hc as [Hd Hslot].
  apply Nat.eqb_eq in Hd. apply Nat.ltb_lt in Hslot.
  destruct (indexed_lookup_refines_nearest_frame _ _ _ _ _ Hp Hl) as [selected [Hs [Ha Hsort]]].
  destruct (nth_error (O.frame_roster selected) slot) as [binding|] eqn:Hbinding.
  - exists selected, binding. split; [exact Hs|]. split.
    + eapply E.carrier_bound; eauto.
    + split; [|congruence]. apply Forall_forall with (x := binding) in Hsort.
      * congruence.
      * apply nth_error_In with (n := slot). exact Hbinding.
  - apply nth_error_None in Hbinding. lia.
Qed.

Theorem frame_paths_survive_append : forall frames current logical extra,
  FramePath frames current logical -> FramePath (frames ++ extra) current logical.
Proof.
  intros frames current logical extra H. induction H.
  - constructor.
  - econstructor; eauto. rewrite nth_error_app1; [exact H|].
    apply nth_error_Some. rewrite H. discriminate.
Qed.

Theorem pushing_frame_preserves_nominal_roster : forall frames current logical category domain roster,
  FramePath frames current logical ->
  Forall (fun binding => F.binder_category binding = domain) roster ->
  FramePath (frames ++ [runtime_frame current domain (List.length roster)])
    (Some (List.length frames)) (O.frame category roster :: logical).
Proof.
  intros. econstructor; cbn.
  - rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - reflexivity.
  - exact H0.
  - now apply frame_paths_survive_append.
Qed.

Theorem naked_bound_refuses : forall frames expected encoded depth slot,
  check_bound frames None expected encoded depth slot = false.
Proof. intros. unfold check_bound. destruct (Nat.eqb expected encoded), depth; reflexivity. Qed.

Theorem closed_scope_accepts_its_first_reference : forall sort,
  check_bound [runtime_frame None sort 1] (Some 0) sort sort 0 0 = true /\
  field_marker (Scope false 1 0) (field_marker (Bound 0 0) true) = false.
Proof. intros. unfold check_bound. cbn [lookup_frame nth_error domain_sort arity field_marker]. now rewrite Nat.eqb_refl. Qed.

Theorem empty_scope_still_adds_one_depth : forall frames current domain depth,
  lookup_frame (frames ++ [runtime_frame current domain 0]) (Some (List.length frames)) (S depth) =
  lookup_frame (frames ++ [runtime_frame current domain 0]) current depth.
Proof.
  intros. cbn [lookup_frame]. rewrite nth_error_app2 by lia.
  now rewrite Nat.sub_diag.
Qed.

Definition visited_key (class expected : nat) (current : option nat) := (class, expected, current).
Theorem visits_keep_nominal_sort_and_frame : forall (class left_sort right_sort : nat)
    (left_frame right_frame : option nat),
  visited_key class left_sort left_frame = visited_key class right_sort right_frame ->
  left_sort = right_sort /\ left_frame = right_frame.
Proof. intros. unfold visited_key in H. inversion H. auto. Qed.

Definition Path := list nat.
Definition path_eq_dec := list_eq_dec Nat.eq_dec.
Definition path_prefix (prefix path : Path) := firstn (List.length prefix) path = prefix.
Inductive RawArgument := RawBinder (names : list (@L.FreeName string)) (depth : nat)
  | RawBody (handle : nat) | RawOptional (present : bool).
Fixpoint argument (path : Path) (arguments : list (Path * RawArgument)) : option (option RawArgument) :=
  match arguments with
  | [] => None
  | (location, payload) :: rest => if path_eq_dec location path then Some (Some payload)
      else match payload with
      | RawOptional false => if path_eq_dec (firstn (List.length location) path) location
          then Some None else argument path rest
      | _ => argument path rest end
  end.
Record SourceScope := source_scope {
  source_owner : nat; binder_path : Path; body_path : Path;
  source_multiple : bool; source_optional : bool
}.
Record SelectedScope := selected_scope {
  selected_source : SourceScope; selected_roster : list (@L.FreeName string);
  selected_depth : nat; selected_body : nat
}.
Definition select_scope owner source arguments :=
  if Nat.eqb owner (source_owner source) then
    match argument (binder_path source) arguments, argument (body_path source) arguments with
    | Some None, Some None => if source_optional source then Some None else None
    | Some (Some (RawBinder roster depth)), Some (Some (RawBody body)) =>
        if source_multiple source || Nat.eqb (List.length roster) 1
        then Some (Some (selected_scope source roster depth body)) else None
    | _, _ => None end
  else None.

Theorem selected_scope_keeps_actual_paths_and_payload : forall owner source arguments selected,
  select_scope owner source arguments = Some (Some selected) ->
  selected_source selected = source /\ owner = source_owner source /\
  argument (binder_path source) arguments =
    Some (Some (RawBinder (selected_roster selected) (selected_depth selected))) /\
  argument (body_path source) arguments = Some (Some (RawBody (selected_body selected))) /\
  (source_multiple source = true \/ List.length (selected_roster selected) = 1).
Proof.
  intros owner source arguments selected H. unfold select_scope in H.
  destruct (Nat.eqb owner (source_owner source)) eqn:Ho; try discriminate.
  apply Nat.eqb_eq in Ho.
  destruct (argument (binder_path source) arguments) as [[payload|]|] eqn:Hbinder; try discriminate.
  - destruct payload; try discriminate.
    destruct (argument (body_path source) arguments) as [[payload|]|] eqn:Hbody; try discriminate.
    destruct payload; try discriminate.
    destruct (source_multiple source || Nat.eqb (List.length names) 1) eqn:Hkind; try discriminate.
    inversion H; subst selected. cbn. repeat split; try assumption; try reflexivity.
    apply orb_true_iff in Hkind. destruct Hkind; auto. right. now apply Nat.eqb_eq.
  - destruct (argument (body_path source) arguments) as [[payload|]|]; try discriminate.
    destruct (source_optional source); discriminate.
Qed.

Theorem absent_scope_requires_both_original_components : forall owner source arguments,
  select_scope owner source arguments = Some None ->
  source_optional source = true /\ argument (binder_path source) arguments = Some None /\
  argument (body_path source) arguments = Some None.
Proof.
  intros owner source arguments H. unfold select_scope in H.
  destruct (Nat.eqb owner (source_owner source)); try discriminate.
  destruct (argument (binder_path source) arguments) as [[payload|]|] eqn:Hbinder; try discriminate.
  - destruct payload; try discriminate.
    destruct (argument (body_path source) arguments) as [[payload|]|]; try discriminate.
    destruct payload; try discriminate.
    destruct (source_multiple source || Nat.eqb (List.length names) 1); discriminate.
  - destruct (argument (body_path source) arguments) as [[payload|]|] eqn:Hbody; try discriminate.
    destruct (source_optional source) eqn:Hoptional; try discriminate. auto.
Qed.

Definition ScheduledLeaf := (nat * @L.LeafVariable string)%type.
Fixpoint close_leaves maximum roster (leaves : list ScheduledLeaf) :=
  match leaves with
  | [] => Some []
  | (depth, variable) :: rest =>
      match L.checked_close maximum depth roster variable, close_leaves maximum roster rest with
      | Some closed, Some tail => Some ((depth, closed) :: tail)
      | _, _ => None end
  end.
Definition reference_leaves (roster : list (@L.FreeName string)) (leaves : list ScheduledLeaf) :=
  map (fun '(depth, variable) => (depth, L.reference_close depth roster variable)) leaves.

Theorem selected_close_matches_original_ordered_worker : forall maximum selected leaves closed,
  close_leaves maximum (selected_roster selected) leaves = Some closed ->
  closed = reference_leaves (selected_roster selected) leaves.
Proof.
  intros maximum selected leaves. induction leaves as [|[depth variable] rest IH]; intros closed H.
  - inversion H. reflexivity.
  - cbn [close_leaves] in H.
    destruct (L.checked_close maximum depth (selected_roster selected) variable) as [value|] eqn:Hv; try discriminate.
    destruct (close_leaves maximum (selected_roster selected) rest) as [tail|] eqn:Ht; try discriminate.
    inversion H; subst closed. apply L.checked_close_success_matches_reference in Hv.
    specialize (IH tail eq_refl). cbn [reference_leaves map]. now rewrite Hv, IH.
Qed.

Definition selected_field selected := Scope (source_multiple (selected_source selected))
  (N.of_nat (List.length (selected_roster selected))) (selected_body selected).
Theorem selected_field_preserves_kind_arity_and_body : forall selected,
  selected_field selected = Scope (source_multiple (selected_source selected))
    (N.of_nat (List.length (selected_roster selected))) (selected_body selected).
Proof. reflexivity. Qed.

Definition close_selected_scope maximum selected bodies :=
  match nth_error bodies (selected_body selected) with
  | None => None
  | Some leaves => option_map (fun closed => (selected, closed))
      (close_leaves maximum (selected_roster selected) leaves)
  end.

Theorem source_body_and_original_close_remain_linked : forall maximum selected bodies output closed,
  close_selected_scope maximum selected bodies = Some (output, closed) ->
  output = selected /\ exists leaves,
    nth_error bodies (selected_body selected) = Some leaves /\
    closed = reference_leaves (selected_roster selected) leaves.
Proof.
  intros maximum selected bodies output closed H. unfold close_selected_scope in H.
  destruct (nth_error bodies (selected_body selected)) as [leaves|] eqn:Hl; try discriminate.
  destruct (close_leaves maximum (selected_roster selected) leaves) as [values|] eqn:Hc; try discriminate.
  inversion H; subst output closed. split; [reflexivity|]. exists leaves. split; [reflexivity|].
  now apply selected_close_matches_original_ordered_worker in Hc.
Qed.

Definition closed_reference_field (variable : @L.LeafVariable string) := match variable with
  | L.Bound depth slot _ => Some (Bound (N.of_nat depth) (N.of_nat slot))
  | L.Free _ => None end.

Theorem closed_reference_keeps_both_coordinates : forall depth slot pretty,
  closed_reference_field (L.Bound depth slot pretty) = Some (Bound (N.of_nat depth) (N.of_nat slot)).
Proof. reflexivity. Qed.

End InstalledStoredFieldTransport.
