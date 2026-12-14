(** Conditional numerical premise for mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.target Require Import MmaEnvelope MmaBFloatNumerics.

Definition a100_mma_bf16_envelope_name : string :=
  "a100-mma-f32-bf16-m16n8k16-envelope/v1"%string.
Definition a100_mma_bf16_instruction : string :=
  "mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32"%string.
(** Subnormal operands are outside the premise (#1648). *)
Definition a100_mma_bf16_numerical_conformance :=
  mma_numerical_conformance bf16_mma_normal_spec bf16_mma_k16_parameters.

Theorem a100_mma_bf16_native_checked : forall native input actual,
  a100_mma_bf16_numerical_conformance native ->
  mma_guardb bf16_mma_normal_spec bf16_mma_k16_parameters input=true ->
  native input actual ->
  mma_output_check bf16_mma_normal_spec bf16_mma_k16_parameters input actual=true.
Proof. intros; eapply conforming_mma_result_checked; eassumption. Qed.

