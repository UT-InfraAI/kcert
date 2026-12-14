(** Proposed H100 FP16-input FP32-accumulator numerical premise (#577).
    Documented, not yet validated on a device. It reuses the
    approved A100 parameters (PR #143) with one extra rounding allowance as
    the margin. No policy binds it. Native conformance stays conditional. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lia.
From Kcert.Spec.target Require Import MmaSingleNumerics.
Open Scope Z_scope.
Definition h100_mma_single_envelope_parameters : mma_single_parameters.
Proof.
 refine {|mma_single_inner_dimension:=16;mma_single_denominator:=8388608;
  mma_single_flush_noise:=8388608;mma_single_rounding_allowances:=19|};lia.
Defined.
Definition h100_mma_single_envelope_name : string :=
 "h100-mma-f32-f16-m16n8k16-envelope/v1"%string.
Definition h100_mma_single_instruction : string :=
 "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"%string.
Definition h100_mma_single_numerical_conformance :=
 mma_single_numerical_conformance h100_mma_single_envelope_parameters.
Theorem h100_mma_single_guard_supported : forall input,
 mma_single_guardb h100_mma_single_envelope_parameters input=true ->
 List.length(mma_single_left input)=16%nat /\ List.length(mma_single_right input)=16%nat /\
 mma_single_operand(mma_single_accumulator input) /\
 List.Forall MmaNumerics.mma_half_operand(mma_single_left input) /\
 List.Forall MmaNumerics.mma_half_operand(mma_single_right input).
Proof.
 intros input Guard;destruct(mma_single_guard_has_headroom _ _ Guard)as[decoded[Decode _]].
 exact(decoded_mma_single_inputs_supported _ _ _ Decode).
Qed.
Theorem h100_mma_single_native_checked : forall native input actual,
 h100_mma_single_numerical_conformance native ->
 mma_single_guardb h100_mma_single_envelope_parameters input=true ->native input actual ->
 mma_single_output_check h100_mma_single_envelope_parameters input actual=true.
Proof. intros;eapply conforming_mma_single_result_checked;eassumption. Qed.
