(** * Explicit software arithmetic algorithms, separate from IEEE unary ops.
    The scalar mathematical coupling lives in the numerical audit. *)
From Stdlib Require Import ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingExpGuarded FloatingApproxSoftware
 FloatingLogSoftware FloatingErfSoftware.
Open Scope string_scope.
Inductive floating_software_algorithm :=
 SoftwareFP32ExpV2 | SoftwareFP32ExpApproxV1 | SoftwareFP32LogApproxV1 | SoftwareFP32Log1pApproxV1
 | SoftwareFP32ErfApproxV1.
Definition floating_software_profile algorithm := match algorithm with
 | SoftwareFP32ExpV2=>"fp32-exp-software/v2" | SoftwareFP32ExpApproxV1=>"fp32-exp-approx/v1"
 | SoftwareFP32LogApproxV1=>"fp32-log-approx/v1" | SoftwareFP32Log1pApproxV1=>"fp32-log1p-approx/v1"
 | SoftwareFP32ErfApproxV1=>"fp32-erf-approx/v1" end.
Definition floating_software_compute algorithm := match algorithm with
 | SoftwareFP32ExpV2=>fp32_exp_guarded | SoftwareFP32ExpApproxV1=>fp32_exp_approx
 | SoftwareFP32LogApproxV1=>fp32_log_approx | SoftwareFP32Log1pApproxV1=>fp32_log1p_approx
 | SoftwareFP32ErfApproxV1=>fp32_erf_approx end.
Theorem floating_software_defined : forall algorithm raw,
 floating_raw_valid Binary32 raw -> exists result,
 floating_software_compute algorithm raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros [] raw Valid;[apply fp32_exp_guarded_defined|apply fp32_exp_approx_defined|
  apply fp32_log_approx_defined|apply fp32_log1p_approx_defined|apply fp32_erf_approx_defined];assumption.
Qed.
Theorem floating_software_valid : forall algorithm raw result,
 floating_software_compute algorithm raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros [] raw result Computed;[eapply fp32_exp_guarded_valid|eapply fp32_exp_approx_valid|
  eapply fp32_log_approx_valid|eapply fp32_log1p_approx_valid|eapply fp32_erf_approx_valid];eassumption.
Qed.
Theorem floating_software_congruent : forall algorithm first second,
 floating_result_equiv Binary32 first second ->
 floating_software_compute algorithm first=floating_software_compute algorithm second.
Proof.
 intros [] first second Related;[apply fp32_exp_guarded_congruent|apply fp32_exp_approx_congruent|
  apply fp32_log_approx_congruent|apply fp32_log1p_approx_congruent|apply fp32_erf_approx_congruent];assumption.
Qed.

(** Declared binary software arithmetic: two FP32 operands, one FP32 result. *)
Inductive floating_software_binary_algorithm := SoftwareFP32DivApproxV1.
Definition floating_software_binary_profile (_:floating_software_binary_algorithm) := "fp32-div-approx/v1".
Definition floating_software_binary_compute (_:floating_software_binary_algorithm) := fp32_div_approx.
Theorem floating_software_binary_defined : forall algorithm first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second -> exists result,
 floating_software_binary_compute algorithm first second=Some result /\ floating_raw_valid Binary32 result.
Proof. intros [] first second First Second;apply fp32_div_approx_defined;assumption. Qed.
Theorem floating_software_binary_valid : forall algorithm first second result,
 floating_software_binary_compute algorithm first second=Some result -> floating_raw_valid Binary32 result.
Proof. intros [] first second result Computed;eapply fp32_div_approx_valid;eassumption. Qed.
Theorem floating_software_binary_congruent : forall algorithm first first' second second',
 floating_result_equiv Binary32 first first' -> floating_result_equiv Binary32 second second' ->
 floating_software_binary_compute algorithm first second=floating_software_binary_compute algorithm first' second'.
Proof. intros [] first first' second second' First Second;apply fp32_div_approx_congruent;assumption. Qed.
