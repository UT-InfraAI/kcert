(** * Exact interpreter correspondence for nonwrapping index arithmetic.
    The same mathematical result is represented at each checked width. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
From Kcert.Analyses Require Import admission.IntegerRangeAdmission affine.UnsignedIntegerRanges.
Import ListNotations.
Open Scope Z_scope.

Definition unsigned_index_binary_operation code : scalar_operation :=
  {|scalar_instruction:=Binary code;scalar_operands:=[Index;Index];
    scalar_result:=Index;scalar_properties:=[]|}.
Lemma unsigned_index_binary_eval : forall iw code first second,
  (code=Add \/ code=Mul \/ code=DivU \/ code=RemU) ->
  ((code=DivU \/ code=RemU) -> 0<second) ->
  value_well_formed iw (Bits Index first) ->
  value_well_formed iw (Bits Index second) ->
  eval_scalar iw (unsigned_index_binary_operation code) [Bits Index first;Bits Index second]=
    Returned (make_bits iw Index (unsigned_integer_binary_value code first second)).
Proof.
  intros iw code first second Supported Positive First Second.
  assert (Schema:forall operation,validate_scalar_operation iw (unsigned_index_binary_operation operation)=true)
    by (intros operation;destruct operation;reflexivity).
  destruct Supported as [Case|[Case|[Case|Case]]];subst code;
    unfold eval_scalar;rewrite Schema;
    cbn [unsigned_index_binary_operation scalar_operands scalar_arguments_check value_type scalar_type_eqb];
    rewrite (proj2 (value_wfb_spec _ _) First),(proj2 (value_wfb_spec _ _) Second);
    cbn [andb eval_scalar_payload unsigned_index_binary_operation scalar_instruction scalar_result
      eval_binary_payload payload_of bind_execution pack_scalar unsigned_integer_binary_value];try reflexivity.
  all:rewrite (proj2 (Z.eqb_neq second 0) ltac:(assert (0<second) by (apply Positive;auto);lia));reflexivity.
Qed.

Theorem nonwrapping_unsigned_index_integer_correspondence : forall iw width code first second,
  (code=Add \/ code=Mul \/ code=DivU \/ code=RemU) ->
  ((code=DivU \/ code=RemU) -> 0<second) ->
  value_well_formed iw (Bits Index first) -> value_well_formed iw (Bits Index second) ->
  value_well_formed iw (Bits (Integer width) first) -> value_well_formed iw (Bits (Integer width) second) ->
  value_well_formed iw (Bits Index (unsigned_integer_binary_value code first second)) ->
  value_well_formed iw (Bits (Integer width) (unsigned_integer_binary_value code first second)) ->
  eval_scalar iw (unsigned_index_binary_operation code) [Bits Index first;Bits Index second]=
    Returned (Bits Index (unsigned_integer_binary_value code first second)) /\
  eval_scalar iw (unsigned_integer_binary_operation width code)
    [Bits (Integer width) first;Bits (Integer width) second]=
    Returned (Bits (Integer width) (unsigned_integer_binary_value code first second)).
Proof.
  intros iw width code first second Supported Positive First Second NarrowFirst NarrowSecond Result NarrowResult.
  rewrite (unsigned_index_binary_eval _ _ _ _ Supported Positive First Second),
    (unsigned_integer_binary_eval _ _ _ _ _ Supported Positive NarrowFirst NarrowSecond).
  unfold make_bits;rewrite (normalize_bits_small _ _ _ Result),(normalize_bits_small _ _ _ NarrowResult);auto.
Qed.

Lemma bounded_index_narrow_value : forall iw width bits,
  value_well_formed iw (Bits Index bits) -> value_well_formed iw (Bits (Integer width) bits) ->
  eval_scalar iw (bounded_index_cast_operation width) [Bits Index bits]=Returned (Bits (Integer width) bits).
Proof.
  intros iw width bits Valid NarrowValid.
  assert (Value:eval_scalar iw (bounded_index_cast_operation width) [Bits Index bits]=
    Returned (make_bits iw (Integer width) bits)).
  { assert (Schema:validate_scalar_operation iw (bounded_index_cast_operation width)=true) by (destruct width;reflexivity).
    unfold eval_scalar;rewrite Schema;
      cbn [bounded_index_cast_operation scalar_operands scalar_arguments_check value_type scalar_type_eqb].
    rewrite (proj2 (value_wfb_spec _ _) Valid);reflexivity. }
  rewrite Value;unfold make_bits.
  rewrite (normalize_bits_small _ _ _ NarrowValid);reflexivity.
Qed.
Lemma bounded_index_widen_value : forall iw width bits,
  value_well_formed iw (Bits Index bits) -> value_well_formed iw (Bits (Integer width) bits) ->
  eval_scalar iw (unsigned_index_widen_operation width) [Bits (Integer width) bits]=Returned (Bits Index bits).
Proof.
  intros iw width bits Valid NarrowValid.
  rewrite (unsigned_index_widen_eval _ _ _ NarrowValid);unfold make_bits.
  rewrite (normalize_bits_small _ _ _ Valid);reflexivity.
Qed.
