(** Approved A100 FP16-input FP32-accumulator numerical premise.
    Approval is recorded in PR #143. Native conformance stays conditional. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lia.
From Kcert.Spec.target Require Import MmaSingleNumerics.
Open Scope Z_scope.
Definition a100_mma_single_envelope_parameters : mma_single_parameters.
Proof.
 refine {|mma_single_inner_dimension:=16;mma_single_denominator:=8388608;
  mma_single_flush_noise:=8388608;mma_single_rounding_allowances:=18|};lia.
Defined.
Definition a100_mma_single_envelope_name : string :=
 "a100-mma-f32-f16-m16n8k16-envelope/v1"%string.
Definition a100_mma_single_instruction : string :=
 "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"%string.
Definition a100_mma_single_numerical_conformance :=
 mma_single_numerical_conformance a100_mma_single_envelope_parameters.
Theorem a100_mma_single_guard_supported : forall input,
 mma_single_guardb a100_mma_single_envelope_parameters input=true ->
 List.length(mma_single_left input)=16%nat /\ List.length(mma_single_right input)=16%nat /\
 mma_single_operand(mma_single_accumulator input) /\
 List.Forall MmaNumerics.mma_half_operand(mma_single_left input) /\
 List.Forall MmaNumerics.mma_half_operand(mma_single_right input).
Proof.
 intros input Guard;destruct(mma_single_guard_has_headroom _ _ Guard)as[decoded[Decode _]].
 exact(decoded_mma_single_inputs_supported _ _ _ Decode).
Qed.
Theorem a100_mma_single_native_checked : forall native input actual,
 a100_mma_single_numerical_conformance native ->
 mma_single_guardb a100_mma_single_envelope_parameters input=true ->native input actual ->
 mma_single_output_check a100_mma_single_envelope_parameters input actual=true.
Proof. intros;eapply conforming_mma_single_result_checked;eassumption. Qed.
