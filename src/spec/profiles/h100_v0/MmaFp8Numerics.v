(** Conditional numerical premises for wgmma.mma_async.sync.aligned.m64n8k32.f32 with FP8 operands (#1549). *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.target Require Import MmaEnvelope MmaFp8Numerics.

Definition h100_wgmma_e4m3_envelope_name : string :=
  "h100-wgmma-f32-e4m3-m64n8k32-envelope/v1"%string.
Definition h100_wgmma_e4m3_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64n8k32.f32.e4m3.e4m3"%string.
(** An error bound, not a model of the device: see [fp8_mma_error] (#1648). *)
Definition h100_wgmma_e4m3_numerical_conformance :=
  fp8_mma_numerical_conformance e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters.

Definition h100_wgmma_e5m2_envelope_name : string :=
  "h100-wgmma-f32-e5m2-m64n8k32-envelope/v1"%string.
Definition h100_wgmma_e5m2_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64n8k32.f32.e5m2.e5m2"%string.
(** An error bound, not a model of the device: see [fp8_mma_error] (#1648). *)
Definition h100_wgmma_e5m2_numerical_conformance :=
  fp8_mma_numerical_conformance e5m2_mma_spec fp8_mma_k32_parameters e5m2_mma_cap_parameters.

Theorem h100_wgmma_e4m3_native_checked : forall native input actual,
  h100_wgmma_e4m3_numerical_conformance native ->
  mma_guardb e4m3_mma_spec fp8_mma_k32_parameters input=true ->
  native input actual ->
  fp8_mma_output_check e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters input actual=true.
Proof. intros; eapply conforming_fp8_mma_result_checked; eassumption. Qed.

Theorem h100_wgmma_e5m2_native_checked : forall native input actual,
  h100_wgmma_e5m2_numerical_conformance native ->
  mma_guardb e5m2_mma_spec fp8_mma_k32_parameters input=true ->
  native input actual ->
  fp8_mma_output_check e5m2_mma_spec fp8_mma_k32_parameters e5m2_mma_cap_parameters input actual=true.
Proof. intros; eapply conforming_fp8_mma_result_checked; eassumption. Qed.

Definition h100_wgmma_e4m3_e5m2_envelope_name : string :=
  "h100-wgmma-f32-e4m3-e5m2-m64n8k32-envelope/v1"%string.
Definition h100_wgmma_e4m3_e5m2_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64n8k32.f32.e4m3.e5m2"%string.
Definition h100_wgmma_e4m3_e5m2_numerical_conformance :=
  fp8_mma_numerical_conformance e4m3_e5m2_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters.

Definition h100_wgmma_e5m2_e4m3_envelope_name : string :=
  "h100-wgmma-f32-e5m2-e4m3-m64n8k32-envelope/v1"%string.
Definition h100_wgmma_e5m2_e4m3_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64n8k32.f32.e5m2.e4m3"%string.
Definition h100_wgmma_e5m2_e4m3_numerical_conformance :=
  fp8_mma_numerical_conformance e5m2_e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters.

Theorem h100_wgmma_e4m3_e5m2_native_checked : forall native input actual,
  h100_wgmma_e4m3_e5m2_numerical_conformance native ->
  mma_guardb e4m3_e5m2_mma_spec fp8_mma_k32_parameters input=true ->
  native input actual ->
  fp8_mma_output_check e4m3_e5m2_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters input actual=true.
Proof. intros; eapply conforming_fp8_mma_result_checked; eassumption. Qed.

Theorem h100_wgmma_e5m2_e4m3_native_checked : forall native input actual,
  h100_wgmma_e5m2_e4m3_numerical_conformance native ->
  mma_guardb e5m2_e4m3_mma_spec fp8_mma_k32_parameters input=true ->
  native input actual ->
  fp8_mma_output_check e5m2_e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters input actual=true.
Proof. intros; eapply conforming_fp8_mma_result_checked; eassumption. Qed.
