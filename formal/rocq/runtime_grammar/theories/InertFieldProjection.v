(** * Withheld fields in the arena-level field projection

    Design 24, the complete Rholang host profile
    (docs/work-logs/f1r3lang-m1-takeover-20261209-24-complete-host-profile-design.md
    in the node checkout), asks in section 2.5 for three things beside
    [StructuralProjectionImage]:
    - [ProjectWithheld] in the arena-level field projection
      ([FieldProjection], [StructuralProjectionImage.v] lines 70-94);
    - losslessness in the style of [field_projection_is_lossless]
      (line 867);
    - [withheld_projection_has_no_child_edge].

    Section 3.2 of design 24 gives the shapes and the leaf payload:
    - The schema [SemanticFieldSchemaV1::Withheld { category, shape }] has
      the shapes Single, Optional, Sequence and OptionalSequence. It accepts
      the V1 field value that its shape names. It refuses another value
      ([WithheldShapeMismatch]) and a reference to a node of another
      category ([WithheldCategoryMismatch]).
    - The machine projection [Withheld { leaf, none }] has a [none]
      template exactly for the optional shapes.
    - The projection emits one leaf. Its payload is a count and one framed
      canonical sub-image ([subterm_canonical_bytes]) per referenced root,
      in field order.

    A withheld field references its roots in the term image, as a child
    field does. The projection does not emit those references as child
    edges. It emits one leaf that carries the canonical bytes of each
    referenced sub-image. The arena index of a root is therefore not
    recoverable from the machine image, and it must not be: theorem W1 of
    design 24 section 2.2 requires that the position holds no child e-class
    id. Losslessness thus holds up to the sub-image. The decoder recovers
    the category, the shape, the presence of an optional value, and the
    canonical bytes of each referenced sub-image in field order.
    [HostProfileInertLeaf.inert_payload_injective] then recovers each
    subterm from its bytes ([withheld_leaf_recovers_the_subterms]).

    Levels. [HostProfileInertLeaf] works on ground terms, where a withheld
    position holds one term and a sequence is a spine of operators. This
    file works on the post-order arena of [CanonicalSemanticTermImage],
    where a field value can reference several roots ([SequenceRefs]) or
    none ([OptionalRef None]). The shapes exist only at this level.

    Not claimed: that the Rust projection computes these functions, the u32
    and framing widths of the Rust payload, and the metering of
    [subterm_canonical_bytes]. Golden tests of batch B0 check those. *)

From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
From RuntimeGrammar Require Import
  CanonicalSemanticTermImage StructuralProjectionImage HostProfileInertLeaf.
Import ListNotations.

Module InertFieldProjection.
  Import CanonicalSemanticTermImage StructuralProjectionImage.
  Module Inert := HostProfileInertLeaf.HostProfileInertLeaf.

  (** ** Shapes and projections *)

  Inductive WithheldShape : Type :=
  | WithheldSingle
  | WithheldOptional
  | WithheldSequence
  | WithheldOptionalSequence.

  Definition shape_is_optional (shape : WithheldShape) : bool :=
    match shape with
    | WithheldOptional | WithheldOptionalSequence => true
    | WithheldSingle | WithheldSequence => false
    end.

  (** The number of roots that a present value of the shape references:
      exactly one for Single and Optional, any number for the sequences. *)
  Definition shape_accepts (shape : WithheldShape) (count : nat) : bool :=
    match shape with
    | WithheldSingle | WithheldOptional => Nat.eqb count 1
    | WithheldSequence | WithheldOptionalSequence => true
    end.

  (** [ExistingProjection] keeps every projection of
      [StructuralProjectionImage] unchanged. [ProjectWithheld category shape
      leaf none] is the new projection. *)
  Inductive InertProjection : Type :=
  | ExistingProjection (projection : FieldProjection)
  | ProjectWithheld (category : nat) (shape : WithheldShape)
      (leaf_template : MachineOp) (none_template : option MachineOp).

  (** The [none] template is present exactly for the optional shapes. Its
      discriminant differs from the leaf template, as
      [projection_valid] requires for [ProjectOptionalSequence]
      ([StructuralProjectionImage.v] lines 111-120), so the decoder can
      tell an absent value from a present one. *)
  Definition inert_projection_valid (projection : InertProjection) : Prop :=
    match projection with
    | ExistingProjection existing => projection_valid existing
    | ProjectWithheld _ shape leaf_template none_template =>
        match shape_is_optional shape, none_template with
        | true, Some none => templates_disjoint none leaf_template
        | false, None => True
        | _, _ => False
        end
    end.

  (** ** Referenced roots and sub-images *)

  (** The roots that a field value references, by shape. [Some None] is the
      absent value of an optional shape. [None] is a shape mismatch. *)
  Definition withheld_roots (shape : WithheldShape) (field : Field)
      : option (option (list nat)) :=
    match shape, field with
    | WithheldSingle, ChildRef root => Some (Some [root])
    | WithheldOptional, OptionalRef (Some root) => Some (Some [root])
    | WithheldOptional, OptionalRef None => Some None
    | WithheldSequence, SequenceRefs roots => Some (Some roots)
    | WithheldOptionalSequence, OptionalSequenceRefs (Some roots) =>
        Some (Some roots)
    | WithheldOptionalSequence, OptionalSequenceRefs None => Some None
    | _, _ => None
    end.

  (** [subimage root] is the category of the term-image node [root] and the
      canonical bytes of the subterm rooted at it. *)
  Definition SubImage : Type := nat -> option (nat * list nat).

  Definition withheld_bytes (subimage : SubImage) (category root : nat)
      : option (list nat) :=
    match subimage root with
    | Some (actual, bytes) =>
        if Nat.eqb category actual then Some bytes else None
    | None => None
    end.

  Definition resolve_roots (subimage : SubImage) (category : nat)
      (roots : list nat) : option (list (list nat)) :=
    Inert.traverse_option (withheld_bytes subimage category) roots.

  (** ** Leaf payload *)

  (** A count, then each sub-image as its length followed by its bytes. *)
  Fixpoint encode_frame_list (parts : list (list nat)) : list nat :=
    match parts with
    | [] => []
    | bytes :: more => length bytes :: bytes ++ encode_frame_list more
    end.

  Definition encode_frames (parts : list (list nat)) : list nat :=
    length parts :: encode_frame_list parts.

  (** The decoder refuses a missing byte and a trailing byte. *)
  Fixpoint decode_frame_list (count : nat) (input : list nat)
      : option (list (list nat)) :=
    match count with
    | 0 =>
        match input with
        | [] => Some []
        | _ :: _ => None
        end
    | S count' =>
        match input with
        | [] => None
        | size :: rest =>
            match Inert.take_payload size rest with
            | Some (bytes, after) =>
                match decode_frame_list count' after with
                | Some more => Some (bytes :: more)
                | None => None
                end
            | None => None
            end
        end
    end.

  Definition decode_frames (payload : list nat) : option (list (list nat)) :=
    match payload with
    | [] => None
    | count :: rest => decode_frame_list count rest
    end.

  Lemma decode_frames_encode : forall parts,
    decode_frames (encode_frames parts) = Some parts.
  Proof.
    intros parts. unfold decode_frames, encode_frames.
    induction parts as [|bytes more IH]; simpl.
    - reflexivity.
    - rewrite Inert.take_payload_app. cbv beta iota. rewrite IH. reflexivity.
  Qed.

  Lemma decode_frame_list_sound : forall count input parts,
    decode_frame_list count input = Some parts ->
    input = encode_frame_list parts /\ length parts = count.
  Proof.
    intros count. induction count as [|count IH]; intros input parts Decoded;
      simpl in Decoded.
    - destruct input as [|value rest]; [|discriminate].
      inversion Decoded; subst parts. split; reflexivity.
    - destruct input as [|size rest]; [discriminate|].
      destruct (Inert.take_payload size rest) as [[bytes after]|] eqn:Taken;
        [|discriminate].
      destruct (decode_frame_list count after) as [more|] eqn:More;
        [|discriminate].
      inversion Decoded; subst parts.
      apply Inert.take_payload_sound in Taken as [Rest Size].
      apply IH in More as [After Length].
      subst rest after size. simpl. split; [reflexivity|now rewrite Length].
  Qed.

  (** Only canonical payloads decode. *)
  Theorem decode_frames_is_canonical : forall payload parts,
    decode_frames payload = Some parts -> payload = encode_frames parts.
  Proof.
    intros payload parts Decoded.
    destruct payload as [|count rest]; [discriminate|].
    simpl in Decoded. apply decode_frame_list_sound in Decoded as [Rest Count].
    subst rest count. reflexivity.
  Qed.

  (** ** Compilation and decoding *)

  Definition compile_withheld (subimage : SubImage) (base category : nat)
      (leaf_template : MachineOp) (none_template : option MachineOp)
      (roots : option (list nat)) : option CompiledField :=
    match roots with
    | Some present =>
        match resolve_roots subimage category present with
        | Some parts =>
            Some (compiled_field
              [leaf (instantiate leaf_template (encode_frames parts))] [base])
        | None => None
        end
    | None =>
        match none_template with
        | Some none => Some (compiled_field [leaf none] [base])
        | None => None
        end
    end.

  Definition compile_inert_field (subimage : SubImage) (base : nat)
      (projection : InertProjection) (field : Field) : option CompiledField :=
    match projection with
    | ExistingProjection existing => compile_field base existing field
    | ProjectWithheld category shape leaf_template none_template =>
        match withheld_roots shape field with
        | Some roots =>
            compile_withheld subimage base category leaf_template
              none_template roots
        | None => None
        end
    end.

  (** What the decoder recovers. [WithheldContent category shape None] is an
      absent optional value. [WithheldContent category shape (Some parts)]
      lists the canonical bytes of each referenced sub-image, in field
      order. *)
  Inductive InertField : Type :=
  | ExistingField (field : Field)
  | WithheldContent (category : nat) (shape : WithheldShape)
      (parts : option (list (list nat))).

  Definition decode_present (category : nat) (shape : WithheldShape)
      (leaf_template actual : MachineOp) : option InertField :=
    match decode_dynamic leaf_template actual with
    | Some payload =>
        match decode_frames payload with
        | Some parts =>
            if shape_accepts shape (length parts)
            then Some (WithheldContent category shape (Some parts))
            else None
        | None => None
        end
    | None => None
    end.

  Definition decode_withheld (base category : nat) (shape : WithheldShape)
      (leaf_template : MachineOp) (none_template : option MachineOp)
      (compiled : CompiledField) : option InertField :=
    match compiled_field_nodes compiled, compiled_parent_children compiled with
    | [machine_node actual [] false], [root] =>
        if Nat.eqb base root then
          match none_template with
          | Some none =>
              if machine_op_eqb none actual
              then Some (WithheldContent category shape None)
              else decode_present category shape leaf_template actual
          | None => decode_present category shape leaf_template actual
          end
        else None
    | _, _ => None
    end.

  Definition decode_inert_field (base : nat) (projection : InertProjection)
      (compiled : CompiledField) : option InertField :=
    match projection with
    | ExistingProjection existing =>
        option_map ExistingField (decode_field base existing compiled)
    | ProjectWithheld category shape leaf_template none_template =>
        decode_withheld base category shape leaf_template none_template
          compiled
    end.

  (** The content of a field under a projection: the field itself under an
      existing projection, and the referenced sub-images under a withheld
      projection. *)
  Definition inert_view (subimage : SubImage) (projection : InertProjection)
      (field : Field) : option InertField :=
    match projection with
    | ExistingProjection _ => Some (ExistingField field)
    | ProjectWithheld category shape _ _ =>
        match withheld_roots shape field with
        | Some (Some roots) =>
            option_map
              (fun parts => WithheldContent category shape (Some parts))
              (resolve_roots subimage category roots)
        | Some None => Some (WithheldContent category shape None)
        | None => None
        end
    end.

  (** ** Losslessness *)

  Lemma withheld_roots_count : forall shape field roots,
    withheld_roots shape field = Some (Some roots) ->
    shape_accepts shape (length roots) = true.
  Proof.
    intros shape field roots Roots.
    destruct shape; destruct field; simpl in Roots; try discriminate.
    all: repeat match goal with
           | maybe : option _ |- _ => destruct maybe
           end.
    all: simpl in Roots; try discriminate; inversion Roots; subst; reflexivity.
  Qed.

  Lemma decode_withheld_leaf :
    forall base category shape leaf_template none_template op,
      decode_withheld base category shape leaf_template none_template
        (compiled_field [leaf op] [base]) =
      match none_template with
      | Some none =>
          if machine_op_eqb none op
          then Some (WithheldContent category shape None)
          else decode_present category shape leaf_template op
      | None => decode_present category shape leaf_template op
      end.
  Proof.
    intros base category shape leaf_template none_template op.
    unfold decode_withheld, leaf. cbn [compiled_field_nodes compiled_parent_children].
    rewrite Nat.eqb_refl. reflexivity.
  Qed.

  Lemma decode_present_instantiate :
    forall category shape leaf_template parts,
      shape_accepts shape (length parts) = true ->
      decode_present category shape leaf_template
        (instantiate leaf_template (encode_frames parts)) =
      Some (WithheldContent category shape (Some parts)).
  Proof.
    intros category shape leaf_template parts Accepted.
    unfold decode_present. rewrite decode_dynamic_instantiate. cbv beta iota.
    rewrite decode_frames_encode. cbv beta iota.
    rewrite Accepted. reflexivity.
  Qed.

  Theorem withheld_projection_is_lossless :
    forall subimage base category shape leaf_template none_template field
           compiled,
      inert_projection_valid
        (ProjectWithheld category shape leaf_template none_template) ->
      compile_inert_field subimage base
        (ProjectWithheld category shape leaf_template none_template) field =
        Some compiled ->
      exists content,
        inert_view subimage
          (ProjectWithheld category shape leaf_template none_template) field =
          Some content /\
        decode_inert_field base
          (ProjectWithheld category shape leaf_template none_template)
          compiled = Some content.
  Proof.
    intros subimage base category shape leaf_template none_template field
      compiled Valid Compiled.
    unfold compile_inert_field in Compiled. unfold inert_view, decode_inert_field.
    destruct (withheld_roots shape field) as [roots|] eqn:Roots;
      [|discriminate].
    unfold compile_withheld in Compiled.
    destruct roots as [present|].
    - destruct (resolve_roots subimage category present) as [parts|]
        eqn:Resolved; [|discriminate].
      inversion Compiled; subst compiled. clear Compiled.
      exists (WithheldContent category shape (Some parts)).
      split; [reflexivity|].
      assert (Count : length parts = length present).
      { unfold resolve_roots in Resolved.
        exact (proj1 (Inert.traverse_option_some _ _ _ _ _ Resolved)). }
      assert (Present : decode_present category shape leaf_template
                          (instantiate leaf_template (encode_frames parts)) =
                        Some (WithheldContent category shape (Some parts))).
      { apply decode_present_instantiate. rewrite Count.
        exact (withheld_roots_count shape field present Roots). }
      rewrite decode_withheld_leaf.
      destruct none_template as [none|]; [|exact Present].
      unfold inert_projection_valid in Valid.
      destruct (shape_is_optional shape); [|contradiction].
      rewrite (@disjoint_instantiate_eqb none leaf_template
        (encode_frames parts) Valid).
      exact Present.
    - destruct none_template as [none|]; [|discriminate].
      inversion Compiled; subst compiled. clear Compiled.
      exists (WithheldContent category shape None). split; [reflexivity|].
      rewrite decode_withheld_leaf, machine_op_eqb_refl. reflexivity.
  Qed.

  (** Losslessness for every admitted projection, in the style of
      [field_projection_is_lossless]. An existing projection decodes to the
      field itself. A withheld projection decodes to its content. *)
  Theorem inert_field_projection_is_lossless :
    forall subimage base projection field compiled,
      inert_projection_valid projection ->
      compile_inert_field subimage base projection field = Some compiled ->
      exists content,
        inert_view subimage projection field = Some content /\
        decode_inert_field base projection compiled = Some content.
  Proof.
    intros subimage base projection field compiled Valid Compiled.
    destruct projection as [existing|category shape leaf_template none_template].
    - exists (ExistingField field). split; [reflexivity|].
      unfold decode_inert_field.
      unfold compile_inert_field in Compiled.
      unfold inert_projection_valid in Valid.
      rewrite (@field_projection_is_lossless base existing field compiled
        Valid Compiled).
      reflexivity.
    - exact (withheld_projection_is_lossless subimage base category shape
        leaf_template none_template field compiled Valid Compiled).
  Qed.

  (** ** No child edge *)

  (** The compiled withheld field is one leaf at the fresh index [base], and
      the parent lists only that leaf. A leaf has no children. *)
  Theorem withheld_projection_has_no_child_edge :
    forall subimage base category shape leaf_template none_template field
           compiled,
      compile_inert_field subimage base
        (ProjectWithheld category shape leaf_template none_template) field =
        Some compiled ->
      compiled_parent_children compiled = [base] /\
      exists op, compiled_field_nodes compiled = [leaf op].
  Proof.
    intros subimage base category shape leaf_template none_template field
      compiled Compiled.
    unfold compile_inert_field in Compiled.
    destruct (withheld_roots shape field) as [roots|]; [|discriminate].
    unfold compile_withheld in Compiled.
    destruct roots as [present|].
    - destruct (resolve_roots subimage category present) as [parts|];
        [|discriminate].
      inversion Compiled; subst compiled.
      split; [reflexivity|]. eexists. reflexivity.
    - destruct none_template as [none|]; [|discriminate].
      inversion Compiled; subst compiled.
      split; [reflexivity|]. eexists. reflexivity.
  Qed.

  (** No index other than the fresh leaf, and so no referenced root, is a
      child of the parent or of a compiled node. The referenced roots precede
      [base] in the post-order arena. *)
  Corollary withheld_roots_are_not_child_edges :
    forall subimage base category shape leaf_template none_template field
           compiled root,
      compile_inert_field subimage base
        (ProjectWithheld category shape leaf_template none_template) field =
        Some compiled ->
      root <> base ->
      ~ In root (compiled_parent_children compiled) /\
      (forall node, In node (compiled_field_nodes compiled) ->
                    ~ In root (machine_node_children node)).
  Proof.
    intros subimage base category shape leaf_template none_template field
      compiled root Compiled Different.
    destruct (withheld_projection_has_no_child_edge subimage base category shape
      leaf_template none_template field compiled Compiled)
      as [Children [op Nodes]].
    rewrite Children, Nodes. split.
    - intros [Same|[]]. apply Different. symmetry. exact Same.
    - intros node [Same|[]]. subst node. simpl. intros [].
  Qed.

  (** Contrast: a child projection lists the referenced root itself. *)
  Theorem child_projection_lists_the_child_edge : forall base reference,
    compile_field base ProjectChild (ChildRef reference) =
      Some (compiled_field [] [reference]).
  Proof. reflexivity. Qed.

  (** ** Refusals *)

  Lemma traverse_option_refuses : forall (A B : Type)
      (transform : A -> option B) items item,
    In item items -> transform item = None ->
    Inert.traverse_option transform items = None.
  Proof.
    intros A B transform items item Member Refused.
    induction items as [|head rest IH]; [contradiction|]. simpl.
    destruct Member as [Head|Tail].
    - subst head. now rewrite Refused.
    - destruct (transform head); [|reflexivity].
      now rewrite (IH Tail).
  Qed.

  Theorem a_reference_of_another_category_is_refused :
    forall subimage base category shape leaf_template none_template field
           roots root actual bytes,
      withheld_roots shape field = Some (Some roots) ->
      In root roots ->
      subimage root = Some (actual, bytes) ->
      actual <> category ->
      compile_inert_field subimage base
        (ProjectWithheld category shape leaf_template none_template) field =
        None.
  Proof.
    intros subimage base category shape leaf_template none_template field
      roots root actual bytes Roots Member Image Different.
    assert (Refused : resolve_roots subimage category roots = None).
    { unfold resolve_roots.
      apply (traverse_option_refuses _ _ _ roots root Member).
      unfold withheld_bytes. rewrite Image. cbv beta iota.
      destruct (Nat.eqb category actual) eqn:Same; [|reflexivity].
      apply Nat.eqb_eq in Same. subst actual. contradiction. }
    unfold compile_inert_field. rewrite Roots. cbv beta iota.
    unfold compile_withheld. rewrite Refused. reflexivity.
  Qed.

  Theorem a_value_of_another_shape_is_refused :
    forall subimage base category shape leaf_template none_template field,
      withheld_roots shape field = None ->
      compile_inert_field subimage base
        (ProjectWithheld category shape leaf_template none_template) field =
        None.
  Proof.
    intros subimage base category shape leaf_template none_template field
      Mismatch.
    unfold compile_inert_field. rewrite Mismatch. reflexivity.
  Qed.

  (** ** Recovery of the withheld subterms *)

  Lemma traverse_option_cons : forall (A B : Type)
      (transform : A -> option B) item rest,
    Inert.traverse_option transform (item :: rest) =
    match transform item, Inert.traverse_option transform rest with
    | Some value, Some values => Some (value :: values)
    | _, _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma resolve_inert_payloads : forall subimage category roots terms,
    Forall2
      (fun root term => subimage root = Some (category, Inert.inert_payload term))
      roots terms ->
    resolve_roots subimage category roots =
      Some (map Inert.inert_payload terms).
  Proof.
    intros subimage category roots terms Images. unfold resolve_roots.
    induction Images as [|root term rest more Head Tail IH]; [reflexivity|].
    assert (Bytes : withheld_bytes subimage category root =
                    Some (Inert.inert_payload term)).
    { unfold withheld_bytes. rewrite Head. cbv beta iota.
      rewrite Nat.eqb_refl. reflexivity. }
    change (map Inert.inert_payload (term :: more)) with
      (Inert.inert_payload term :: map Inert.inert_payload more).
    rewrite traverse_option_cons, Bytes, IH. reflexivity.
  Qed.

  Lemma decode_inert_payloads : forall terms,
    Inert.traverse_option Inert.decode_payload (map Inert.inert_payload terms) =
      Some terms.
  Proof.
    intros terms. induction terms as [|term more IH]; [reflexivity|].
    change (map Inert.inert_payload (term :: more)) with
      (Inert.inert_payload term :: map Inert.inert_payload more).
    rewrite traverse_option_cons, Inert.inert_payload_injective, IH.
    reflexivity.
  Qed.

  (** When each referenced sub-image is the inert payload of a ground term,
      decoding the compiled leaf and then each payload gives back the
      terms, in field order. *)
  Theorem withheld_leaf_recovers_the_subterms :
    forall subimage base category shape leaf_template none_template field
           compiled roots terms,
      inert_projection_valid
        (ProjectWithheld category shape leaf_template none_template) ->
      compile_inert_field subimage base
        (ProjectWithheld category shape leaf_template none_template) field =
        Some compiled ->
      withheld_roots shape field = Some (Some roots) ->
      Forall2
        (fun root term =>
           subimage root = Some (category, Inert.inert_payload term))
        roots terms ->
      exists parts,
        decode_inert_field base
          (ProjectWithheld category shape leaf_template none_template)
          compiled = Some (WithheldContent category shape (Some parts)) /\
        Inert.traverse_option Inert.decode_payload parts = Some terms.
  Proof.
    intros subimage base category shape leaf_template none_template field
      compiled roots terms Valid Compiled Roots Images.
    destruct (withheld_projection_is_lossless subimage base category shape
      leaf_template none_template field compiled Valid Compiled)
      as [content [View Decoded]].
    unfold inert_view in View. rewrite Roots in View. cbv beta iota in View.
    rewrite (resolve_inert_payloads subimage category roots terms Images)
      in View.
    simpl in View. inversion View; subst content.
    exists (map Inert.inert_payload terms). split.
    - exact Decoded.
    - exact (decode_inert_payloads terms).
  Qed.

  (** ** Examples *)

  Module Examples.
    Definition leaf_template : MachineOp := machine_op 40 [7].
    Definition none_template : MachineOp := machine_op 41 [].

    (** Roots 3 and 4 are nodes of category 5. Root 6 is a node of
        category 8. *)
    Definition subimage (root : nat) : option (nat * list nat) :=
      match root with
      | 3 => Some (5, [1; 2; 3])
      | 4 => Some (5, [9])
      | 6 => Some (8, [4])
      | _ => None
      end.

    Definition single : InertProjection :=
      ProjectWithheld 5 WithheldSingle leaf_template None.
    Definition sequence : InertProjection :=
      ProjectWithheld 5 WithheldSequence leaf_template None.
    Definition optional : InertProjection :=
      ProjectWithheld 5 WithheldOptional leaf_template (Some none_template).

    Example the_example_projections_are_valid :
      inert_projection_valid single /\ inert_projection_valid sequence /\
      inert_projection_valid optional.
    Proof. split; [exact I|split; [exact I|reflexivity]]. Qed.

    Example a_withheld_child_becomes_one_leaf :
      compile_inert_field subimage 10 single (ChildRef 3) =
        Some (compiled_field [leaf (machine_op 40 [7; 1; 3; 1; 2; 3])] [10]).
    Proof. reflexivity. Qed.

    Example the_leaf_decodes_to_the_sub_image :
      decode_inert_field 10 single
        (compiled_field [leaf (machine_op 40 [7; 1; 3; 1; 2; 3])] [10]) =
        Some (WithheldContent 5 WithheldSingle (Some [[1; 2; 3]])).
    Proof. reflexivity. Qed.

    Example a_sequence_keeps_the_field_order :
      compile_inert_field subimage 10 sequence (SequenceRefs [4; 3]) <>
      compile_inert_field subimage 10 sequence (SequenceRefs [3; 4]).
    Proof. intros Equal. vm_compute in Equal. discriminate Equal. Qed.

    Example a_reference_of_category_8_is_refused :
      compile_inert_field subimage 10 single (ChildRef 6) = None.
    Proof. reflexivity. Qed.

    Example a_sequence_value_is_refused_for_a_single_shape :
      compile_inert_field subimage 10 single (SequenceRefs [3]) = None.
    Proof. reflexivity. Qed.

    Example an_absent_optional_value_becomes_the_none_leaf :
      compile_inert_field subimage 10 optional (OptionalRef None) =
        Some (compiled_field [leaf none_template] [10]) /\
      decode_inert_field 10 optional (compiled_field [leaf none_template] [10]) =
        Some (WithheldContent 5 WithheldOptional None).
    Proof. split; reflexivity. Qed.

    Example a_truncated_frame_is_refused :
      decode_inert_field 10 single
        (compiled_field [leaf (machine_op 40 [7; 1; 3; 1; 2])] [10]) = None.
    Proof. reflexivity. Qed.

    Example a_trailing_byte_is_refused :
      decode_inert_field 10 single
        (compiled_field [leaf (machine_op 40 [7; 1; 3; 1; 2; 3; 0])] [10]) =
        None.
    Proof. reflexivity. Qed.

    Example two_parts_are_refused_for_a_single_shape :
      decode_inert_field 10 single
        (compiled_field [leaf (machine_op 40 [7; 2; 1; 9; 1; 9])] [10]) = None.
    Proof. reflexivity. Qed.

    Example a_leaf_with_a_child_edge_is_refused :
      decode_inert_field 10 single
        (compiled_field
          [machine_node (machine_op 40 [7; 1; 3; 1; 2; 3]) [3] false] [10]) =
        None.
    Proof. reflexivity. Qed.

    (** The sub-image of root 3 is the inert payload of a ground term. *)
    Definition withheld_term : Inert.Term :=
      Inert.Node 10 [Inert.Native 4 [5]].

    Definition term_subimage (root : nat) : option (nat * list nat) :=
      match root with
      | 3 => Some (5, Inert.inert_payload withheld_term)
      | _ => None
      end.

    Example the_leaf_recovers_the_withheld_term :
      match compile_inert_field term_subimage 10 single (ChildRef 3) with
      | Some compiled =>
          match decode_inert_field 10 single compiled with
          | Some (WithheldContent _ _ (Some [bytes])) =>
              Inert.decode_payload bytes = Some withheld_term
          | _ => False
          end
      | None => False
      end.
    Proof. vm_compute. reflexivity. Qed.
  End Examples.

End InertFieldProjection.

Print Assumptions InertFieldProjection.decode_frames_encode.
Print Assumptions InertFieldProjection.decode_frames_is_canonical.
Print Assumptions InertFieldProjection.withheld_projection_is_lossless.
Print Assumptions InertFieldProjection.inert_field_projection_is_lossless.
Print Assumptions InertFieldProjection.withheld_projection_has_no_child_edge.
Print Assumptions InertFieldProjection.withheld_roots_are_not_child_edges.
Print Assumptions InertFieldProjection.child_projection_lists_the_child_edge.
Print Assumptions InertFieldProjection.a_reference_of_another_category_is_refused.
Print Assumptions InertFieldProjection.a_value_of_another_shape_is_refused.
Print Assumptions InertFieldProjection.withheld_leaf_recovers_the_subterms.
Print Assumptions InertFieldProjection.Examples.the_leaf_recovers_the_withheld_term.
