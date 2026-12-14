(** * Proposed A100 FP16 MMA envelope.
    This module defines a conditional numerical premise for one instruction.
    No global axiom or executable target capability is introduced. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lia.
From Kcert.Spec.target Require Import MmaNumerics.
Open Scope Z_scope.

Definition a100_mma_half_envelope_parameters : mma_half_parameters.
Proof.
  refine {|mma_half_inner_dimension:=16;
    mma_half_denominator:=1024;
    mma_half_flush_noise:=17179869184;
    mma_half_rounding_allowances:=18|};lia.
Defined.
Definition a100_mma_half_envelope_name : string :=
  "a100-mma-f16-m16n8k16-envelope/v1"%string.
Definition a100_mma_half_instruction : string :=
  "mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16"%string.
Definition a100_mma_half_numerical_conformance :=
  mma_half_numerical_conformance a100_mma_half_envelope_parameters.

Theorem a100_mma_half_guard_supported : forall input,
  mma_half_guardb a100_mma_half_envelope_parameters input=true ->
  List.length (mma_half_left input)=16%nat /\ List.length (mma_half_right input)=16%nat /\
  mma_half_operand (mma_half_accumulator input) /\
  List.Forall mma_half_operand (mma_half_left input) /\
  List.Forall mma_half_operand (mma_half_right input).
Proof.
  intros input H;destruct (mma_half_guard_has_headroom _ _ H) as [decoded [Ed _]].
  exact (decoded_mma_half_inputs_supported _ _ _ Ed).
Qed.
Theorem a100_mma_half_native_checked : forall native input actual,
  a100_mma_half_numerical_conformance native ->
  mma_half_guardb a100_mma_half_envelope_parameters input=true ->
  native input actual ->
  mma_half_output_check a100_mma_half_envelope_parameters input actual=true.
Proof. intros;eapply conforming_mma_half_result_checked;eassumption. Qed.
