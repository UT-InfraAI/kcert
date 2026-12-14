(** Regression examples for the shared FP32 product grid. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits FloatingGrid.
Open Scope Z_scope.

Example product_grid_positive_zero : floating_product_units Binary32 0=Some 0.
Proof. vm_compute; reflexivity. Qed.

Example product_grid_negative_zero : floating_product_units Binary32 2147483648=Some 0.
Proof. vm_compute; reflexivity. Qed.

Example product_grid_smallest_positive : floating_product_units Binary32 662700032=Some 1.
Proof. vm_compute; reflexivity. Qed.

Example product_grid_smallest_negative : floating_product_units Binary32 2810183680=Some (-1).
Proof. vm_compute; reflexivity. Qed.

Example product_grid_outside_positive : floating_product_units Binary32 1=None.
Proof. vm_compute; reflexivity. Qed.

Example product_grid_outside_negative : floating_product_units Binary32 2147483649=None.
Proof. vm_compute; reflexivity. Qed.

Example product_grid_infinity : floating_product_units Binary32 2139095040=None.
Proof. vm_compute; reflexivity. Qed.

Example product_grid_nan : floating_product_units Binary32 2143289344=None.
Proof. vm_compute; reflexivity. Qed.

Example product_grid_add_smallest :
  floating_compute_binary Binary32 NearestEven ComputeAdd 662700032 662700032=Some 671088640 /\
  floating_product_units Binary32 671088640=Some 2.
Proof. vm_compute; split; reflexivity. Qed.

Example product_grid_add_cancellation :
  floating_compute_binary Binary32 NearestEven ComputeAdd 662700032 2810183680=Some 0 /\
  floating_product_units Binary32 0=Some 0.
Proof. vm_compute; split; reflexivity. Qed.

Example product_grid_add_half_ulp :
  floating_compute_binary Binary32 NearestEven ComputeAdd 1065353216 864026624=Some 1065353216 /\
  floating_product_units Binary32 1065353216=Some (2^48) /\
  floating_product_units Binary32 864026624=Some (2^24).
Proof. vm_compute; repeat split; reflexivity. Qed.

Example product_grid_add_negative_half_ulp :
  floating_compute_binary Binary32 NearestEven ComputeAdd 3212836864 3011510272=Some 3212836864 /\
  floating_product_units Binary32 3212836864=Some (-(2^48)).
Proof. vm_compute; split; reflexivity. Qed.

Example product_grid_round_consumer : forall integer,
  exists next, reference_round Binary32 NearestEven
    (IZR integer*bpow radix2 (-48)) =
    (IZR next*bpow radix2 (-48))%R.
Proof. apply reference_nearest_grid. Qed.

Example product_grid_error_consumer : forall x y result carry term,
  floating_product_units Binary32 x=Some carry ->
  floating_product_units Binary32 y=Some term ->
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 x)+
      reference_real Binary32 (reference_from_bits Binary32 y))%R=true ->
  floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some result ->
  exists next, floating_product_units Binary32 result=Some next /\
    16777216*Z.abs(next-(carry+term))<=Z.abs(carry+term).
Proof. apply compute_add_product_grid. Qed.

Example product_grid_accumulation_consumer : forall norm count ideal x y result carry term,
  rounded_accumulation 16777216 0 norm count ideal carry ->
  Z.abs(ideal+term)<=norm ->
  floating_product_units Binary32 x=Some carry ->
  floating_product_units Binary32 y=Some term ->
  reference_below_overflow Binary32 NearestEven
    (reference_real Binary32 (reference_from_bits Binary32 x)+
      reference_real Binary32 (reference_from_bits Binary32 y))%R=true ->
  floating_compute_binary Binary32 NearestEven ComputeAdd x y=Some result ->
  exists next, floating_product_units Binary32 result=Some next /\
    rounded_accumulation 16777216 0 norm (S count) (ideal+term) next.
Proof. apply float_add_accumulation_step. Qed.

(** Finite grid membership alone does not establish overflow headroom. *)
Example product_grid_add_can_overflow :
  floating_product_units Binary32 2139095039=Some ((2^24-1)*2^152) /\
  floating_compute_binary Binary32 NearestEven ComputeAdd 2139095039 2139095039=Some 2139095040 /\
  floating_product_units Binary32 2139095040=None.
Proof. vm_compute; repeat split; reflexivity. Qed.
