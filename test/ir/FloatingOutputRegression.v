(** Output conversion boundaries and consumers of the proved rounding law. *)
From Stdlib Require Import ZArith.ZArith Lia Reals.Reals.
From Kcert.Spec.ir Require Import FloatingCompute FloatingConversions FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits FloatingOutput.
Open Scope Z_scope.

Example half_output_underflow_tie :
  floating_compute_format Binary32 Binary16 NearestEven 855638016=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example half_output_underflow_odd :
  floating_compute_format Binary32 Binary16 NearestEven 868220928=Some 2.
Proof. vm_compute; reflexivity. Qed.
Example half_output_negative_underflow :
  floating_compute_format Binary32 Binary16 NearestEven 3003121664=Some 32768.
Proof. vm_compute; reflexivity. Qed.
Example half_output_minimum_subnormal :
  floating_compute_format Binary32 Binary16 NearestEven 864026624=Some 1.
Proof. vm_compute; reflexivity. Qed.
Example half_output_maximum_finite :
  floating_compute_format Binary32 Binary16 NearestEven 1199562752=Some 31743.
Proof. vm_compute; reflexivity. Qed.
Example half_output_overflow_tie :
  floating_compute_format Binary32 Binary16 NearestEven 1199566848=Some 31744.
Proof. vm_compute; reflexivity. Qed.
Example half_output_normal_tie :
  floating_compute_format Binary32 Binary16 NearestEven 1065357312=Some 15360.
Proof. vm_compute; reflexivity. Qed.
Example half_output_negative_zero :
  floating_compute_format Binary32 Binary16 NearestEven 2147483648=Some 32768.
Proof. vm_compute; reflexivity. Qed.
Example half_output_nan :
  floating_compute_format Binary32 Binary16 NearestEven 2143289344=Some 32256.
Proof. vm_compute; reflexivity. Qed.
Example half_output_infinity :
  floating_compute_format Binary32 Binary16 NearestEven 2139095040=Some 31744.
Proof. vm_compute; reflexivity. Qed.
Example half_output_invalid_raw :
  floating_compute_format Binary32 Binary16 NearestEven 4294967296=None.
Proof. vm_compute; reflexivity. Qed.

(** Headroom is a visible premise; finite arithmetic does not cover infinity. *)
Example half_output_tie_uses_error_law :
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 855638016))=true ->
  exists units, floating_finite_units Binary16 0=Some units /\
    2048*Z.abs(16777216*units-8388608)<=Z.abs 8388608+2048*8388608.
Proof.
  intro Head; apply (compute_half_output_product_error Binary32 855638016 0 8388608);
    try exact Head; vm_compute; reflexivity.
Qed.

Example final_output_uses_source_budget : forall raw result input count ideal norm,
  0<=norm -> Z.abs ideal<=norm ->
  rounded_accumulation 16777216 0 norm count ideal input ->
  floating_product_units Binary32 raw=Some input ->
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 raw))=true ->
  floating_compute_format Binary32 Binary16 NearestEven raw=Some result ->
  exists units, floating_finite_units Binary16 result=Some units /\
    Z.abs(16777216*units-ideal)<=dot_stored_budget DotFP32 count norm.
Proof. apply (half_dot_stored_budget DotFP32 Binary32). Qed.

Example finite_comparison_consumes_actual_stores : forall candidate_format source_raw candidate_raw
    reference actual source_units candidate_units count ideal norm,
  (0<count)%nat -> 0<=norm -> Z.abs ideal<=norm ->
  rounded_accumulation 16777216 0 norm count ideal source_units ->
  rounded_accumulation 2048 8388608 norm count ideal candidate_units ->
  floating_product_units Binary32 source_raw=Some source_units ->
  floating_product_units candidate_format candidate_raw=Some candidate_units ->
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 source_raw))=true ->
  reference_below_overflow Binary16 NearestEven
    (reference_real candidate_format (reference_from_bits candidate_format candidate_raw))=true ->
  floating_compute_format Binary32 Binary16 NearestEven source_raw=Some reference ->
  floating_compute_format candidate_format Binary16 NearestEven candidate_raw=Some actual ->
  floating_budget_equiv Binary16 (dot_output_budget DotFP16 count norm) reference actual.
Proof. apply (finite_dot_stored_outputs DotFP16). Qed.

Example half_output_below_overflow_tie :
  floating_compute_format Binary32 Binary16 NearestEven 1199566847=Some 31743.
Proof. vm_compute; reflexivity. Qed.
Example half_output_negative_overflow_tie :
  floating_compute_format Binary32 Binary16 NearestEven 3347050496=Some 64512.
Proof. vm_compute; reflexivity. Qed.
