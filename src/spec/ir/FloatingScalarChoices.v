(** * Per-site FP32 nearest-even instruction outcomes.
    These are the existing exact non-NaN/arithmetic-NaN alternatives. They
    provide no approximate-exp or program-level tolerance premise. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult.
Record fp32_arithmetic_choices := {
 fp32_choice_binary:nat->floating_compute_binary_operation->Z->Z->Z;
 fp32_choice_fma:nat->Z->Z->Z->Z;
 fp32_choice_binary_coupled:forall site operation first second reference,
   floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
   floating_compute_binary Binary32 NearestEven operation first second=Some reference ->
   floating_result_equiv Binary32 reference (fp32_choice_binary site operation first second);
 fp32_choice_fma_coupled:forall site argument previous coefficient reference,
   floating_raw_valid Binary32 argument -> floating_raw_valid Binary32 previous ->
   floating_raw_valid Binary32 coefficient ->
   floating_compute_fma Binary32 NearestEven argument previous coefficient=Some reference ->
   floating_result_equiv Binary32 reference (fp32_choice_fma site argument previous coefficient)
}.
Theorem fp32_choice_binary_valid : forall choices site operation first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 floating_raw_valid Binary32 (fp32_choice_binary choices site operation first second).
Proof.
 intros choices site operation first second First Second.
 destruct (floating_compute_binary_total Binary32 NearestEven operation first second First Second)
  as [reference Computed].
 exact (proj2 (floating_result_equiv_valid _ _ _
  (fp32_choice_binary_coupled choices site operation first second reference First Second Computed))).
Qed.
Theorem fp32_choice_fma_valid : forall choices site argument previous coefficient,
 floating_raw_valid Binary32 argument -> floating_raw_valid Binary32 previous -> floating_raw_valid Binary32 coefficient ->
 floating_raw_valid Binary32 (fp32_choice_fma choices site argument previous coefficient).
Proof.
 intros choices site argument previous coefficient Argument Previous Coefficient.
 destruct (floating_compute_fma_total Binary32 NearestEven argument previous coefficient Argument Previous Coefficient)
  as [reference Computed].
 exact (proj2 (floating_result_equiv_valid _ _ _
  (fp32_choice_fma_coupled choices site argument previous coefficient reference Argument Previous Coefficient Computed))).
Qed.
Theorem fp32_choice_binary_non_nan_exact : forall choices site operation first second reference,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 floating_compute_binary Binary32 NearestEven operation first second=Some reference ->
 ~floating_is_nan Binary32 reference -> fp32_choice_binary choices site operation first second=reference.
Proof.
 intros;symmetry;eapply floating_result_equiv_non_nan_exact;
  [eapply fp32_choice_binary_coupled;eassumption|assumption].
Qed.
Theorem fp32_choice_fma_non_nan_exact : forall choices site argument previous coefficient reference,
 floating_raw_valid Binary32 argument -> floating_raw_valid Binary32 previous -> floating_raw_valid Binary32 coefficient ->
 floating_compute_fma Binary32 NearestEven argument previous coefficient=Some reference ->
 ~floating_is_nan Binary32 reference -> fp32_choice_fma choices site argument previous coefficient=reference.
Proof.
 intros;symmetry;eapply floating_result_equiv_non_nan_exact;
  [eapply fp32_choice_fma_coupled;eassumption|assumption].
Qed.
