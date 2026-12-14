(** Values of successful scalar and floating instructions of the TF32 source
    template. Each lemma inverts one successful evaluation; scalar properties
    only affect schema validation, so the value depends on the opcode alone. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding FloatingBits FloatingCompute
 FloatingValue FloatingOps FloatingBitcast.
Import ListNotations.
Open Scope Z_scope.

Lemma tc_eval_scalar_payload : forall iw op args value,
  eval_scalar iw op args=Returned value ->
  exists payload,eval_scalar_payload iw op args=Returned payload /\ value=pack_scalar iw (scalar_result op) payload.
Proof.
  intros iw op args value H;unfold eval_scalar in H.
  destruct (validate_scalar_operation iw op);[|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands op) args);[|discriminate].
  destruct (eval_scalar_payload iw op args) as [payload|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  injection H as <-;exists payload;split;reflexivity.
Qed.
Definition tc_binary_value opcode x y := match opcode with
  | Add=>x+y | Mul=>x*y | DivU=>x/y | RemU=>x mod y | And=>Z.land x y | _=>0 end.
Theorem tc_eval_binary : forall iw op opcode t a b value,
  scalar_instruction op=Binary opcode -> In opcode [Add;Mul;DivU;RemU;And] ->
  eval_scalar iw op [Bits t a;Bits t b]=Returned value ->
  value=make_bits iw (scalar_result op) (tc_binary_value opcode a b).
Proof.
  intros iw op opcode t a b value Opcode Allowed H.
  destruct (tc_eval_scalar_payload _ _ _ _ H) as [payload [Payload Value]].
  unfold eval_scalar_payload in Payload;rewrite Opcode in Payload;cbn [payload_of] in Payload.
  unfold eval_binary_payload in Payload.
  destruct Allowed as [<-|[<-|[<-|[<-|[<-|[]]]]]];cbn in Payload;
    try (destruct (b=?0);[discriminate|]);injection Payload as <-;subst value;reflexivity.
Qed.
Theorem tc_eval_compare : forall iw op predicate t a b value,
  scalar_instruction op=Compare predicate ->
  eval_scalar iw op [Bits t a;Bits t b]=Returned value ->
  value=make_bits iw (scalar_result op) (if compare_bits iw t predicate a b then 1 else 0).
Proof.
  intros iw op predicate t a b value Opcode H.
  destruct (tc_eval_scalar_payload _ _ _ _ H) as [payload [Payload Value]].
  unfold eval_scalar_payload in Payload;rewrite Opcode in Payload;cbn [payload_of value_type eval_compare_payload] in Payload.
  injection Payload as <-;exact Value.
Qed.
Theorem tc_eval_select : forall iw op tp tv p a b value,
  scalar_instruction op=Select ->
  eval_scalar iw op [Bits tp p;Bits tv a;Bits tv b]=Returned value ->
  value=make_bits iw (scalar_result op) (if p=?0 then b else a).
Proof.
  intros iw op tp tv p a b value Opcode H.
  destruct (tc_eval_scalar_payload _ _ _ _ H) as [payload [Payload Value]].
  unfold eval_scalar_payload in Payload;rewrite Opcode in Payload;cbn [payload_of eval_select_payload] in Payload.
  injection Payload as <-;subst value;destruct (p=?0);reflexivity.
Qed.
(** Index arithmetic below the signed half range does not wrap. *)
Lemma tc_make_index_small : forall z,0<=z<scalar_half Index64 Index -> make_bits Index64 Index z=Bits Index z.
Proof.
  intros z Range;unfold make_bits;f_equal;apply normalize_bits_small.
  change (scalar_modulus Index64 Index) with 18446744073709551616;change (scalar_half Index64 Index) with 9223372036854775808 in Range;lia.
Qed.
Lemma tc_make_word_small : forall iw z,0<=z<4294967296 -> make_bits iw (Integer W32) z=Bits (Integer W32) z.
Proof.
  intros iw z Range;unfold make_bits;f_equal;apply normalize_bits_small.
  destruct iw;change (scalar_modulus _ (Integer W32)) with 4294967296;lia.
Qed.
