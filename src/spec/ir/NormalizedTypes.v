(** * Selected normalized MLIR types
    Parsing and normalization must preserve these explicit type data. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StaticTypes.
From Kcert.Spec.machine Require Import ByteEncoding Memref RankedLayout TypedStorage.
Import ListNotations.
Inductive normalized_signedness := Signless | Signed | Unsigned.
Inductive normalized_memref_layout :=
  | NormalizedIdentity
  | NormalizedStrided (offset:option Z) (strides:list (option Z))
  | UnsupportedLayout (name:string).
Inductive normalized_type :=
  | NormalizedInteger (width:nat) (signedness:normalized_signedness)
  | NormalizedIndex
  | NormalizedMemref (element_width:nat) (space:address_space) (extents:list (option Z)) (layout:normalized_memref_layout)
  | NormalizedFloating (format:floating_format)
  | NormalizedFloatingMemref (format:floating_format) (space:address_space) (extents:list (option Z)) (layout:normalized_memref_layout)
  | UnsupportedType (name:string).
Fixpoint lookup_width {A} (width:nat) (table:list (nat*A)) : option A :=
  match table with []=>None | (key,value)::rest=>if Nat.eqb width key then Some value else lookup_width width rest end.
Lemma lookup_width_sound : forall A width table (value:A),
  lookup_width width table=Some value -> In (width,value) table.
Proof.
  intros A width table;induction table as [|[key head] rest IH];intros value H;cbn in H;[discriminate|].
  destruct (Nat.eqb width key) eqn:E;[apply Nat.eqb_eq in E;inversion H;subst;left;reflexivity|right;apply IH;exact H].
Qed.
Definition integer_width_table := [(1%nat,W1);(8%nat,W8);(16%nat,W16);(32%nat,W32);(64%nat,W64)].
Definition storage_width_table := [(8%nat,Store8);(16%nat,Store16);(32%nat,Store32);(64%nat,Store64)].
Lemma decoded_integer_width : forall width decoded,
  lookup_width width integer_width_table=Some decoded -> integer_bits decoded=width.
Proof.
  intros width decoded H;apply lookup_width_sound in H.
  cbn in H;destruct H as [H|[H|[H|[H|[H|H]]]]];try contradiction;inversion H;reflexivity.
Qed.
Lemma decoded_storage_width : forall width decoded,
  lookup_width width storage_width_table=Some decoded -> integer_bits (storage_integer decoded)=width.
Proof.
  intros width decoded H;apply lookup_width_sound in H.
  cbn in H;destruct H as [H|[H|[H|[H|H]]]];try contradiction;inversion H;reflexivity.
Qed.
Definition layout_constraints element space extents layout : option memref_constraints :=
  match layout with
  | NormalizedIdentity=>Some {|constraint_element:=element;constraint_space:=space;constraint_extents:=extents;
      constraint_offset:=Some 0%Z;constraint_strides:=partial_row_major_strides extents;constraint_identity:=true|}
  | NormalizedStrided offset strides=>Some {|constraint_element:=element;constraint_space:=space;constraint_extents:=extents;
      constraint_offset:=offset;constraint_strides:=strides;constraint_identity:=false|}
  | UnsupportedLayout _=>None end.
Definition decode_normalized_type iw ty : option runtime_type :=
  match ty with
  | NormalizedInteger width Signless=>match lookup_width width integer_width_table with Some w=>Some (ScalarType (Integer w)) | None=>None end
  | NormalizedIndex=>Some (ScalarType Index)
  | NormalizedMemref width space extents layout=>match lookup_width width storage_width_table with
    | Some element=>match layout_constraints element space extents layout with
      | Some constraints=>if memref_type_validb iw constraints then Some (MemrefType constraints) else None
      | None=>None end | None=>None end
  | NormalizedFloating format=>Some (FloatingType format)
  | NormalizedFloatingMemref format space extents layout=>
      match layout_constraints (storage_representation (FloatingStorage format)) space extents layout with
      | Some constraints=>if memref_type_validb iw constraints then Some (FloatingMemrefType format constraints) else None
      | None=>None end
  | _=>None end.
Inductive normalized_type_corresponds (iw:index_width) : normalized_type -> runtime_type -> Prop :=
| CorrespondsInteger : forall width decoded,integer_bits decoded=width ->
    normalized_type_corresponds iw (NormalizedInteger width Signless) (ScalarType (Integer decoded))
| CorrespondsIndex : normalized_type_corresponds iw NormalizedIndex (ScalarType Index)
| CorrespondsIdentity : forall width element space extents constraints,
    integer_bits (storage_integer element)=width ->
    constraints={|constraint_element:=element;constraint_space:=space;constraint_extents:=extents;
      constraint_offset:=Some 0%Z;constraint_strides:=partial_row_major_strides extents;constraint_identity:=true|} ->
    memref_type_valid iw constraints ->
    normalized_type_corresponds iw (NormalizedMemref width space extents NormalizedIdentity) (MemrefType constraints)
| CorrespondsStrided : forall width element space extents offset strides constraints,
    integer_bits (storage_integer element)=width ->
    constraints={|constraint_element:=element;constraint_space:=space;constraint_extents:=extents;
      constraint_offset:=offset;constraint_strides:=strides;constraint_identity:=false|} ->
    memref_type_valid iw constraints ->
    normalized_type_corresponds iw (NormalizedMemref width space extents (NormalizedStrided offset strides)) (MemrefType constraints)
| CorrespondsFloating : forall format,normalized_type_corresponds iw (NormalizedFloating format) (FloatingType format)
| CorrespondsFloatingView : forall format space extents layout constraints,
    layout_constraints (storage_representation (FloatingStorage format)) space extents layout=Some constraints ->
    memref_type_valid iw constraints ->
    normalized_type_corresponds iw (NormalizedFloatingMemref format space extents layout) (FloatingMemrefType format constraints).
Theorem decode_normalized_type_sound : forall iw ty decoded,
  decode_normalized_type iw ty=Some decoded -> normalized_type_corresponds iw ty decoded.
Proof.
  intros iw ty decoded H;destruct ty;cbn -[lookup_width memref_type_validb layout_constraints] in H;try discriminate.
  - destruct signedness;try discriminate. destruct (lookup_width width integer_width_table) as [w|] eqn:E;[|discriminate].
    inversion H;subst;constructor;eapply decoded_integer_width;exact E.
  - inversion H;constructor.
  - destruct (lookup_width element_width storage_width_table) as [element|] eqn:E;[|discriminate].
    destruct layout;cbn [layout_constraints] in H;try discriminate.
    + destruct (memref_type_validb iw _) eqn:Et;[|discriminate]. inversion H;subst.
      eapply CorrespondsIdentity;[eapply decoded_storage_width;exact E|reflexivity|apply memref_type_validb_spec;exact Et].
    + destruct (memref_type_validb iw _) eqn:Et;[|discriminate]. inversion H;subst.
      eapply CorrespondsStrided;[eapply decoded_storage_width;exact E|reflexivity|apply memref_type_validb_spec;exact Et].
  - inversion H;constructor.
  - destruct (layout_constraints _ _ _ _) as [constraints|] eqn:E;[|discriminate].
    destruct (memref_type_validb iw constraints) eqn:Ev;[|discriminate].
    inversion H;subst;econstructor;[exact E|apply memref_type_validb_spec;exact Ev].
Qed.
Theorem normalized_type_correspondence_valid : forall iw ty decoded,
  normalized_type_corresponds iw ty decoded -> runtime_type_valid iw decoded.
Proof.
  intros iw ty decoded H;destruct H;cbn [runtime_type_valid];auto.
  split;[assumption|]. destruct layout;cbn [layout_constraints] in H;try discriminate;inversion H;reflexivity.
Qed.
Theorem decode_normalized_type_valid : forall iw ty decoded,
  decode_normalized_type iw ty=Some decoded -> runtime_type_valid iw decoded.
Proof. intros;eapply normalized_type_correspondence_valid;apply decode_normalized_type_sound;exact H. Qed.
Theorem normalized_identity_retains_layout : forall iw width space extents constraints,
  normalized_type_corresponds iw (NormalizedMemref width space extents NormalizedIdentity) (MemrefType constraints) ->
  constraint_identity constraints=true /\ constraint_offset constraints=Some 0%Z /\
  constraint_strides constraints=partial_row_major_strides extents.
Proof. intros Hiw width space extents constraints H;inversion H;subst;repeat split;reflexivity. Qed.

Theorem normalized_floating_format_retained : forall iw format decoded,
  decode_normalized_type iw (NormalizedFloating format)=Some decoded -> decoded=FloatingType format.
Proof. intros;inversion H;reflexivity. Qed.
Theorem normalized_floating_view_storage_retained : forall iw format space extents layout constraints,
  decode_normalized_type iw (NormalizedFloatingMemref format space extents layout)=Some (FloatingMemrefType format constraints) ->
  constraint_element constraints=storage_representation (FloatingStorage format).
Proof.
  intros iw format space extents layout constraints H.
  apply decode_normalized_type_valid in H;exact (proj2 H).
Qed.
