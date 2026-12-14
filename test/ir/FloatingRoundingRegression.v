(** Scalar numerical laws: boundary encodings, actual computation, and consumers. *)
From Stdlib Require Import ZArith.ZArith Lia Reals.Reals.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits FloatingRounding.
Open Scope Z_scope.

Example half_subnormal_units : floating_finite_units Binary16 1=Some 1.
Proof. vm_compute; reflexivity. Qed.
Example half_negative_subnormal_units : floating_finite_units Binary16 32769=Some (-1).
Proof. vm_compute; reflexivity. Qed.
Example float_subnormal_units : floating_finite_units Binary32 1=Some 1.
Proof. vm_compute; reflexivity. Qed.
Example half_negative_zero_units : floating_finite_units Binary16 32768=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example half_infinity_no_units : floating_finite_units Binary16 31744=None.
Proof. vm_compute; reflexivity. Qed.
Example half_nan_no_units : floating_finite_units Binary16 32256=None.
Proof. vm_compute; reflexivity. Qed.
Example invalid_raw_no_units : floating_finite_units Binary16 65536=None.
Proof. vm_compute; reflexivity. Qed.
Example half_product_grid : floating_product_units Binary16 1=Some 16777216.
Proof. vm_compute; reflexivity. Qed.
Example float_product_grid : floating_product_units Binary32 662700032=Some 1.
Proof. vm_compute; reflexivity. Qed.
Example float_smaller_grid_rejected : floating_product_units Binary32 1=None.
Proof. vm_compute; reflexivity. Qed.
Example float_negative_zero_product_grid : floating_product_units Binary32 2147483648=Some 0.
Proof. vm_compute; reflexivity. Qed.

Example half_subnormal_reference :
  reference_real Binary16 (reference_from_bits Binary16 1)=(IZR 1*bpow radix2 (-24))%R.
Proof. apply (proj2 (finite_units_reference Binary16 1 1 ltac:(vm_compute; reflexivity))). Qed.
Example float_product_reference :
  reference_real Binary32 (reference_from_bits Binary32 662700032)=(IZR 1*bpow radix2 (-48))%R.
Proof. apply (proj2 (proj2 (product_units_reference Binary32 662700032 1 ltac:(vm_compute; reflexivity)))). Qed.
Example half_nearest_underflow_bound : forall value,
  (Rabs(reference_round Binary16 NearestEven value-value)<=
    bpow radix2 (-11)*Rabs value+bpow radix2 (-25))%R.
Proof. apply reference_nearest_error. Qed.
Example float_product_lattice_relative : forall value,
  (Rabs(reference_round Binary32 NearestEven (IZR value*bpow radix2 (-48))-
    IZR value*bpow radix2 (-48))<=
    bpow radix2 (-24)*Rabs(IZR value*bpow radix2 (-48)))%R.
Proof. intros; apply reference_nearest_scaled_lattice_error; change (-149<=-48); lia. Qed.

Example half_fma_underflow_tie : floating_compute_fma Binary16 NearestEven 1 14336 0=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example half_fma_underflow_odd : floating_compute_fma Binary16 NearestEven 3 14336 0=Some 2.
Proof. vm_compute; reflexivity. Qed.
Example half_fma_product_underflow : floating_compute_fma Binary16 NearestEven 1 1 0=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example half_fma_normal_tie : floating_compute_fma Binary16 NearestEven 15360 4096 15360=Some 15360.
Proof. vm_compute; reflexivity. Qed.
Example half_fma_overflow : floating_compute_fma Binary16 NearestEven 31743 16384 0=Some 31744.
Proof. vm_compute; reflexivity. Qed.
Example float_add_cancellation : floating_compute_binary Binary32 NearestEven ComputeAdd 1065353216 3212836864=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example float_add_overflow : floating_compute_binary Binary32 NearestEven ComputeAdd 2139095039 2139095039=Some 2139095040.
Proof. vm_compute; reflexivity. Qed.

(** Each specialization keeps the proved overflow-headroom premise visible. *)
Example half_fma_uses_proved_product_bound :
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary16 (reference_from_bits Binary16 1)*
     reference_real Binary16 (reference_from_bits Binary16 14336)+
     reference_real Binary16 (reference_from_bits Binary16 0))%R=true ->
  exists next, floating_finite_units Binary16 0=Some next /\
    2048*Z.abs(16777216*next-(1*8388608+16777216*0))<=
      Z.abs(1*8388608+16777216*0)+2048*8388608.
Proof.
  intro Head; apply (compute_half_fma_product_error 1 14336 0 0 1 8388608 0);
    try exact Head; vm_compute; reflexivity.
Qed.

Example float_add_uses_proved_grid_bound :
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 662700032)+
     reference_real Binary32 (reference_from_bits Binary32 662700032))%R=true ->
  16777216*Z.abs(2-(1+1))<=Z.abs(1+1).
Proof.
  intro Head; apply (compute_add_product_error 662700032 662700032 671088640 1 1 2);
    try exact Head; vm_compute; reflexivity.
Qed.

Example half_fma_constructs_budget_trace :
  reference_below_overflow Binary16 NearestEven
    (reference_real Binary16 (reference_from_bits Binary16 1)*
     reference_real Binary16 (reference_from_bits Binary16 14336)+
     reference_real Binary16 (reference_from_bits Binary16 0))%R=true ->
  exists next, floating_finite_units Binary16 0=Some next /\
    rounded_accumulation 2048 8388608 8388608 1 8388608 (16777216*next).
Proof.
  intro Head; apply (half_fma_accumulation_step 8388608 0 0 1 14336 0 0 1 8388608 0).
  - apply RoundedAccumulationZero.
  - vm_compute; discriminate.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - exact Head.
  - vm_compute; reflexivity.
Qed.
