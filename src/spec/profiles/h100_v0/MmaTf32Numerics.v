(** * H100 TF32-input FP32-accumulator MMA device premise (#577).
    [h100_mma_tf32_numerical_conformance] names the premise for
    [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32] on sm_90a. It is a
    definition: theorems that depend on it take it as a hypothesis, and no
    axiom is introduced.

    Validated on H100 for zero-or-normal operands (#588, with
    subnormal operands excluded since #1026; docs/TRUST_BOUNDARY.md,
    docs/validation/h100_device_premises/README.md): 0 violations in
    2,371,328 zero-or-normal outputs (worst 17.4% of budget, at most 2 of 11
    allowances). NVIDIA documents the instruction's operand types and
    fragment layout (PTX ISA 8.0, section 9.7.13), not an accuracy bound, so
    the envelope reuses the reviewed A100 parameters
    (docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md) with one extra rounding
    allowance per instruction as the margin: eleven allowances of one FP32
    unit (relative [2^-23]) of the running norm plus [2^-126] (units of
    [2^-298]), against ten on A100. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lists.List Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
Open Scope Z_scope.

Definition h100_mma_tf32_envelope_parameters : mma_tf32_parameters.
Proof.
  refine {|mma_tf32_inner_dimension:=8;mma_tf32_denominator:=8388608;
    mma_tf32_flush_noise:=2^172;mma_tf32_rounding_allowances:=11|};lia.
Defined.
Definition h100_mma_tf32_envelope_name : string :=
  "h100-mma-f32-tf32-m16n8k8-envelope/v1"%string.
Definition h100_mma_tf32_instruction : string :=
  "mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32"%string.
Definition h100_tf32_rounding_name : string := "tf32-rna/v1"%string.
Definition h100_mma_tf32_numerical_conformance :=
  mma_tf32_numerical_conformance h100_mma_tf32_envelope_parameters.

Theorem h100_mma_tf32_guard_supported : forall input,
  mma_tf32_guardb h100_mma_tf32_envelope_parameters input=true ->
  List.length (mma_tf32_left input)=8%nat /\ List.length (mma_tf32_right input)=8%nat /\
  floating_finiteb (mma_tf32_accumulator input)=true /\
  List.Forall (fun raw=>mma_tf32_operandb raw=true) (mma_tf32_left input) /\
  List.Forall (fun raw=>mma_tf32_operandb raw=true) (mma_tf32_right input).
Proof.
  intros input Guard;destruct (mma_tf32_guard_has_headroom _ _ Guard) as [decoded [Decode _]].
  exact (decoded_mma_tf32_inputs_supported _ _ _ Decode).
Qed.
Theorem h100_mma_tf32_native_checked : forall native input actual,
  h100_mma_tf32_numerical_conformance native ->
  mma_tf32_guardb h100_mma_tf32_envelope_parameters input=true -> native input actual ->
  mma_tf32_output_check h100_mma_tf32_envelope_parameters input actual=true.
Proof. intros;eapply conforming_mma_tf32_result_checked;eassumption. Qed.
(** A chain of [steps] conforming instructions stays within [11*steps]
    allowances of the exact ideal over the complete norm. *)
Theorem h100_mma_tf32_chain_error : forall seed steps final products seed_units,
  mma_tf32_chain h100_mma_tf32_envelope_parameters seed steps final ->
  mma_tf32_chain_products steps=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum products))<=
    accumulation_error_budget (List.length steps*11) 8388608 (2^172)
      (Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum products).
Proof. intros;exact (mma_tf32_chain_error _ _ _ _ _ _ H H0 H1). Qed.
