(** * The capture prefix of a lane computes its block and activity flag.
    With width [32*lanes], lane offset [32*lane] and divisor 32, tile [t] of
    lane [lane] reads block [(t*lanes+lane) mod blocks] and is active exactly
    when [t*lanes+lane < blocks]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition index_binaryb (code:binary_opcode) (operation:scalar_operation) :=
  match scalar_instruction operation with Binary actual=>
    match actual,code with Mul,Mul | Add,Add | DivU,DivU | RemU,RemU=>true | _,_=>false end | _=>false end.
Definition index_lessb (operation:scalar_operation) :=
  match scalar_instruction operation with Compare ULt=>true | _=>false end.
Lemma eval_index_binary : forall iw code operation x y value,
  index_binaryb code operation=true -> (code=DivU \/ code=RemU -> y<>0) ->
  eval_scalar iw operation [Bits Index x;Bits Index y]=Returned value ->
  value=make_bits iw (scalar_result operation)
    (match code with Mul=>x*y | Add=>x+y | DivU=>x/y | RemU=>x mod y | _=>0 end).
Proof.
  intros iw code operation x y value Code NonZero Run;unfold eval_scalar in Run.
  destruct (validate_scalar_operation iw operation);[|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands operation) [Bits Index x;Bits Index y]);[|discriminate].
  unfold index_binaryb in Code;unfold eval_scalar_payload in Run.
  destruct (scalar_instruction operation) as [|actual| | | |];try discriminate.
  destruct actual,code;try discriminate;cbn [payload_of eval_binary_payload] in Run;
    try (destruct (y=?0) eqn:Zero;[apply Z.eqb_eq in Zero;exfalso;apply NonZero;solve [left;reflexivity|right;reflexivity|exact Zero]|]);
    cbn [bind_execution] in Run;inversion Run;reflexivity.
Qed.
Lemma eval_index_less : forall iw operation x y value,
  index_lessb operation=true ->
  eval_scalar iw operation [Bits Index x;Bits Index y]=Returned value ->
  value=make_bits iw (scalar_result operation) (if x<?y then 1 else 0).
Proof.
  intros iw operation x y value Code Run;unfold eval_scalar in Run.
  destruct (validate_scalar_operation iw operation);[|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands operation) [Bits Index x;Bits Index y]);[|discriminate].
  unfold index_lessb in Code;unfold eval_scalar_payload in Run.
  destruct (scalar_instruction operation) as [| |predicate| | |];try discriminate.
  destruct predicate;try discriminate;cbn in Run;inversion Run;reflexivity.
Qed.
