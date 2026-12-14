(** Conditional numerical premise for wgmma.mma_async.sync.aligned.m64n8k16.f32.bf16.bf16. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.target Require Import MmaEnvelope MmaBFloatNumerics.

Definition h100_wgmma_bf16_envelope_name : string :=
  "h100-wgmma-f32-bf16-m64n8k16-envelope/v1"%string.
Definition h100_wgmma_bf16_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64n8k16.f32.bf16.bf16"%string.
(** Subnormal operands are outside the premise: a GH200 exceeds the envelope
    on them by up to 28 times (#1648). *)
Definition h100_wgmma_bf16_numerical_conformance :=
  mma_numerical_conformance bf16_mma_normal_spec bf16_mma_k16_parameters.

Theorem h100_wgmma_bf16_native_checked : forall native input actual,
  h100_wgmma_bf16_numerical_conformance native ->
  mma_guardb bf16_mma_normal_spec bf16_mma_k16_parameters input=true ->
  native input actual ->
  mma_output_check bf16_mma_normal_spec bf16_mma_k16_parameters input actual=true.
Proof. intros; eapply conforming_mma_result_checked; eassumption. Qed.

