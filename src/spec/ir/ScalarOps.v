(** * Checked scalar operation schemas
    Each declaration has one scalar result and no regions.
    A future AST decoder must establish correspondence with these declarations. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar.
Import ListNotations.

Inductive binary_opcode :=
  | Add | Sub | Mul | DivS | DivU | RemS | RemU
  | And | Or | Xor | ShiftLeft | ShiftRightS | ShiftRightU.

Inductive integer_predicate :=
  | Eq | Ne | SLt | SLe | SGt | SGe | ULt | ULe | UGt | UGe.

Inductive cast_opcode := ExtendS | ExtendU | Truncate | IndexCastS | IndexCastU.

Inductive scalar_opcode :=
  | Constant (bits : Z)
  | Binary (opcode : binary_opcode)
  | Compare (predicate : integer_predicate)
  | Cast (opcode : cast_opcode)
  | Select
  | UnknownScalar (name : string).

Inductive scalar_property :=
  | OverflowFlags (nsw nuw : bool)
  | ExactFlag
  | UnknownProperty (name : string).

Record scalar_operation := {
  scalar_instruction : scalar_opcode;
  scalar_operands : list scalar_type;
  scalar_result : scalar_type;
  scalar_properties : list scalar_property;
}.

Definition supports_overflow_flags (i : scalar_opcode) : bool :=
  match i with
  | Binary Add | Binary Sub | Binary Mul | Binary ShiftLeft | Cast Truncate => true
  | _ => false
  end.

Inductive properties_allowed (i : scalar_opcode) : list scalar_property -> Prop :=
  | PropertiesAbsent : properties_allowed i []
  | OverflowNone : supports_overflow_flags i = true ->
      properties_allowed i [OverflowFlags false false].

Definition properties_check (i : scalar_opcode) (ps : list scalar_property) : bool :=
  match ps with
  | [] => true
  | [OverflowFlags false false] => supports_overflow_flags i
  | _ => false
  end.

Theorem properties_check_sound : forall i ps,
  properties_check i ps = true -> properties_allowed i ps.
Proof.
  intros i [|p rest] H.
  - constructor.
  - destruct p as [a b| |name]; cbn in H; try discriminate.
    destruct a, b; cbn in H; try discriminate.
    destruct rest; cbn in H; try discriminate. constructor. exact H.
Qed.

Definition cast_allowed (c : cast_opcode) (src dst : scalar_type) : Prop :=
  match c, src, dst with
  | ExtendS, Integer a, Integer b | ExtendU, Integer a, Integer b =>
      (integer_bits a < integer_bits b)%nat
  | Truncate, Integer a, Integer b => (integer_bits b < integer_bits a)%nat
  | IndexCastS, Integer _, Index | IndexCastU, Integer _, Index
  | IndexCastS, Index, Integer _ | IndexCastU, Index, Integer _ => True
  | _, _, _ => False
  end.

Definition cast_check (c : cast_opcode) (src dst : scalar_type) : bool :=
  match c, src, dst with
  | ExtendS, Integer a, Integer b | ExtendU, Integer a, Integer b =>
      Nat.ltb (integer_bits a) (integer_bits b)
  | Truncate, Integer a, Integer b => Nat.ltb (integer_bits b) (integer_bits a)
  | IndexCastS, Integer _, Index | IndexCastU, Integer _, Index
  | IndexCastS, Index, Integer _ | IndexCastU, Index, Integer _ => true
  | _, _, _ => false
  end.

Lemma cast_check_spec : forall c src dst,
  cast_check c src dst = true <-> cast_allowed c src dst.
Proof.
  intros c [a|] [b|]; destruct c; cbn;
    try apply Nat.ltb_lt; try tauto; try (split; [discriminate|contradiction]).
Qed.

Definition scalar_shape (i : scalar_opcode) (inputs : list scalar_type)
    (result : scalar_type) : Prop :=
  match i with
  | Constant _ => inputs = []
  | Binary _ => exists t, inputs = [t; t] /\ result = t
  | Compare _ => exists t, inputs = [t; t] /\ result = Integer W1
  | Cast c => exists src, inputs = [src] /\ cast_allowed c src result
  | Select => inputs = [Integer W1; result; result]
  | UnknownScalar _ => False
  end.

Definition scalar_shape_check (i : scalar_opcode) (inputs : list scalar_type)
    (result : scalar_type) : bool :=
  match i, inputs with
  | Constant _, [] => true
  | Binary _, [a; b] => scalar_type_eqb a b && scalar_type_eqb result a
  | Compare _, [a; b] => scalar_type_eqb a b && scalar_type_eqb result (Integer W1)
  | Cast c, [src] => cast_check c src result
  | Select, [p; a; b] =>
      scalar_type_eqb p (Integer W1) && scalar_type_eqb a result && scalar_type_eqb b result
  | _, _ => false
  end.

Theorem scalar_shape_check_sound : forall i inputs result,
  scalar_shape_check i inputs result = true -> scalar_shape i inputs result.
Proof.
  intros i inputs result H. destruct i; cbn in *.
  - destruct inputs; [reflexivity|discriminate].
  - destruct inputs as [|a [|b [|c rest]]]; try discriminate.
    apply Bool.andb_true_iff in H as [Hab Hr].
    apply scalar_type_eqb_spec in Hab. apply scalar_type_eqb_spec in Hr.
    subst. exists b. auto.
  - destruct inputs as [|a [|b [|c rest]]]; try discriminate.
    apply Bool.andb_true_iff in H as [Hab Hr].
    apply scalar_type_eqb_spec in Hab. apply scalar_type_eqb_spec in Hr.
    subst. exists b. auto.
  - destruct inputs as [|src [|b rest]]; try discriminate.
    exists src. split; [reflexivity|]. apply cast_check_spec. exact H.
  - destruct inputs as [|p [|a [|b [|c rest]]]]; try discriminate.
    repeat rewrite Bool.andb_true_iff in H.
    destruct H as [[Hp Ha] Hb].
    apply scalar_type_eqb_spec in Hp. apply scalar_type_eqb_spec in Ha.
    apply scalar_type_eqb_spec in Hb. subst. reflexivity.
  - discriminate.
Qed.

Definition literal_allowed (iw : index_width) (i : scalar_opcode) (t : scalar_type) : Prop :=
  match i with
  | Constant z => value_well_formed iw (Bits t z)
  | _ => True
  end.

Definition literal_check (iw : index_width) (i : scalar_opcode) (t : scalar_type) : bool :=
  match i with
  | Constant z => value_wfb iw (Bits t z)
  | _ => true
  end.

Definition scalar_operation_well_formed (iw : index_width) (o : scalar_operation) : Prop :=
  scalar_shape (scalar_instruction o) (scalar_operands o) (scalar_result o) /\
  properties_allowed (scalar_instruction o) (scalar_properties o) /\
  literal_allowed iw (scalar_instruction o) (scalar_result o).

Definition validate_scalar_operation (iw : index_width) (o : scalar_operation) : bool :=
  scalar_shape_check (scalar_instruction o) (scalar_operands o) (scalar_result o) &&
  properties_check (scalar_instruction o) (scalar_properties o) &&
  literal_check iw (scalar_instruction o) (scalar_result o).

Theorem validate_scalar_operation_sound : forall iw o,
  validate_scalar_operation iw o = true -> scalar_operation_well_formed iw o.
Proof.
  intros iw o H. unfold validate_scalar_operation in H.
  repeat rewrite Bool.andb_true_iff in H. destruct H as [[Hs Hp] Hl].
  split; [apply scalar_shape_check_sound; exact Hs|].
  split; [apply properties_check_sound; exact Hp|].
  unfold literal_check, literal_allowed in *.
  destruct (scalar_instruction o); try exact I.
  apply value_wfb_spec. exact Hl.
Qed.
