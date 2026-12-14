(** * One FP32 FMA or addition instruction on raw words, and poison absorption.
    A completed FMA instruction on three FP32 word bindings binds
    [fp32_fma_word]; an addition binds [fp32_add_word]. A poison operand gives a
    poison result, so a word result has word operands. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingMode FloatingCompute FloatingValue FloatingOps RuntimeBinding RuntimeTypes ExecutionOutcome.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
Import ListNotations.

Definition fp32_binding (word:Z) := FloatingBinding (FloatBits Binary32 word).
(** A binding of an FP32 instruction operand: a word or poison. *)
Definition fp32_word_of (binding:runtime_binding) : option Z :=
  match binding with FloatingBinding (FloatBits Binary32 word)=>Some word | _=>None end.

Lemma floating_raw_outcome_returned : forall format outcome value,
  floating_raw_outcome format outcome=Returned value -> exists raw,outcome=Some raw /\ value=FloatingBinding (FloatBits format raw).
Proof. intros format [raw|] value H;cbn in H;[inversion H;eauto|discriminate]. Qed.
Theorem fma_instruction_words : forall hw iw x y z value,
  eval_floating_in hw iw (FloatFMA Binary32 NearestEven) [fp32_binding x;fp32_binding y;fp32_binding z]=Returned value ->
  value=fp32_binding (fp32_fma_word x y z).
Proof.
  intros hw iw x y z value H;unfold fp32_binding in H;cbn [eval_floating_in] in H;unfold eval_floating in H.
  destruct (floating_operation_check _ && runtime_arguments_check _ _ _);[|discriminate].
  cbn [eval_floating_payload bind_execution] in H.
  destruct (floating_compute_fma Binary32 NearestEven x y z) as [raw|] eqn:E;cbn in H;[|discriminate].
  destruct (floating_raw_validb Binary32 raw);[|discriminate].
  inversion H;subst;unfold fp32_binding,fp32_fma_word;rewrite E;reflexivity.
Qed.
Theorem add_instruction_words : forall hw iw x y value,
  eval_floating_in hw iw (FloatBinary Binary32 NearestEven ComputeAdd) [fp32_binding x;fp32_binding y]=Returned value ->
  value=fp32_binding (fp32_add_word x y).
Proof.
  intros hw iw x y value H;unfold fp32_binding in H;cbn [eval_floating_in] in H;unfold eval_floating in H.
  destruct (floating_operation_check _ && runtime_arguments_check _ _ _);[|discriminate].
  cbn [eval_floating_payload bind_execution] in H.
  destruct (floating_compute_binary Binary32 NearestEven ComputeAdd x y) as [raw|] eqn:E;cbn in H;[|discriminate].
  destruct (floating_raw_validb Binary32 raw);[|discriminate].
  inversion H;subst;unfold fp32_binding,fp32_add_word;rewrite E;reflexivity.
Qed.
(** Typed operands of a completed FP32 instruction are FP32 values. *)
Lemma checked_fp32_binding : forall iw binding,
  runtime_binding_check iw (FloatingType Binary32) binding=true ->
  (exists word,binding=fp32_binding word) \/ binding=FloatingBinding (FloatPoison Binary32).
Proof.
  intros iw [value|view|[format raw|format]|format view] H;cbn in H;try discriminate;
    destruct format;cbn in H;try discriminate;[left;exists raw;reflexivity|right;reflexivity].
Qed.
Theorem fma_instruction_cases : forall hw iw a b c value,
  eval_floating_in hw iw (FloatFMA Binary32 NearestEven) [a;b;c]=Returned value ->
  (exists x y z,a=fp32_binding x /\ b=fp32_binding y /\ c=fp32_binding z /\ value=fp32_binding (fp32_fma_word x y z)) \/
  value=FloatingBinding (FloatPoison Binary32).
Proof.
  intros hw iw a b c value H.
  pose proof H as Copy;cbn [eval_floating_in] in Copy;unfold eval_floating in Copy.
  destruct (floating_operation_check (FloatFMA Binary32 NearestEven)) eqn:Op;cbn [andb] in Copy;[|discriminate].
  destruct (runtime_arguments_check iw (floating_operation_operands (FloatFMA Binary32 NearestEven)) [a;b;c]) eqn:Args;[|discriminate].
  cbn [floating_operation_operands repeat runtime_arguments_check] in Args.
  repeat rewrite Bool.andb_true_iff in Args.
  destruct Args as [Ha [Hb [Hc _]]].
  destruct (checked_fp32_binding _ _ Ha) as [[x ->]| ->];
  destruct (checked_fp32_binding _ _ Hb) as [[y ->]| ->];
  destruct (checked_fp32_binding _ _ Hc) as [[z ->]| ->];
  try (left;exists x,y,z;repeat split;apply fma_instruction_words in H;exact H);
  right;cbn [eval_floating_payload bind_execution] in Copy;
  destruct (runtime_binding_check _ _ _);inversion Copy;reflexivity.
Qed.
Theorem add_instruction_cases : forall hw iw a b value,
  eval_floating_in hw iw (FloatBinary Binary32 NearestEven ComputeAdd) [a;b]=Returned value ->
  (exists x y,a=fp32_binding x /\ b=fp32_binding y /\ value=fp32_binding (fp32_add_word x y)) \/
  value=FloatingBinding (FloatPoison Binary32).
Proof.
  intros hw iw a b value H.
  pose proof H as Copy;cbn [eval_floating_in] in Copy;unfold eval_floating in Copy.
  destruct (floating_operation_check (FloatBinary Binary32 NearestEven ComputeAdd)) eqn:Op;cbn [andb] in Copy;[|discriminate].
  destruct (runtime_arguments_check iw (floating_operation_operands (FloatBinary Binary32 NearestEven ComputeAdd)) [a;b]) eqn:Args;[|discriminate].
  cbn [floating_operation_operands repeat runtime_arguments_check] in Args.
  repeat rewrite Bool.andb_true_iff in Args.
  destruct Args as [Ha [Hb _]].
  destruct (checked_fp32_binding _ _ Ha) as [[x ->]| ->];
  destruct (checked_fp32_binding _ _ Hb) as [[y ->]| ->];
  try (left;exists x,y;repeat split;apply add_instruction_words in H;exact H);
  right;cbn [eval_floating_payload bind_execution] in Copy;
  destruct (runtime_binding_check _ _ _);inversion Copy;reflexivity.
Qed.
