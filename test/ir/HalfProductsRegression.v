(** Finite FP16 widening and exact widened products. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingCompute FloatingConversions FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits HalfProducts.
Open Scope Z_scope.

Example widen_positive_zero : floating_compute_format Binary16 Binary32 NearestEven 0=Some 0.
Proof. vm_compute; reflexivity. Qed.
Example widen_negative_zero : floating_compute_format Binary16 Binary32 NearestEven 32768=Some 2147483648.
Proof. vm_compute; reflexivity. Qed.
Example widen_smallest_subnormal : floating_compute_format Binary16 Binary32 NearestEven 1=Some 864026624.
Proof. vm_compute; reflexivity. Qed.
Example widen_negative_subnormal : floating_compute_format Binary16 Binary32 NearestEven 32769=Some 3011510272.
Proof. vm_compute; reflexivity. Qed.
Example widen_largest_subnormal : floating_compute_format Binary16 Binary32 NearestEven 1023=Some 947896320.
Proof. vm_compute; reflexivity. Qed.
Example widen_smallest_normal : floating_compute_format Binary16 Binary32 NearestEven 1024=Some 947912704.
Proof. vm_compute; reflexivity. Qed.
Example widen_largest_finite : floating_compute_format Binary16 Binary32 NearestEven 31743=Some 1199562752.
Proof. vm_compute; reflexivity. Qed.
Example widen_negative_largest : floating_compute_format Binary16 Binary32 NearestEven 64511=Some 3347046400.
Proof. vm_compute; reflexivity. Qed.

Example product_smallest_subnormal :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 864026624 864026624=Some 662700032.
Proof. vm_compute; reflexivity. Qed.
Example product_negative_subnormal :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 3011510272 864026624=Some 2810183680.
Proof. vm_compute; reflexivity. Qed.
Example product_largest_half :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 1199562752 1199562752=Some 1333772292.
Proof. vm_compute; reflexivity. Qed.
Example product_negative_largest_half :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 3347046400 1199562752=Some 3481255940.
Proof. vm_compute; reflexivity. Qed.
Example product_normal_subnormal_boundary :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 947896320 947912704=Some 830455808.
Proof. vm_compute; reflexivity. Qed.
Example product_negative_zero :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 2147483648 1065353216=Some 2147483648.
Proof. vm_compute; reflexivity. Qed.

Example widening_subnormal_uses_units_theorem :
  floating_product_units Binary32 864026624=Some 16777216.
Proof.
  apply (compute_half_widen_units NearestEven 1 864026624 1);
    vm_compute; reflexivity.
Qed.
Example smallest_product_uses_exact_theorem :
  floating_product_units Binary32 662700032=Some 1.
Proof.
  apply (compute_widened_half_product_units NearestEven 1 1 864026624 864026624 662700032 1 1);
    vm_compute; reflexivity.
Qed.
Example negative_product_uses_exact_theorem :
  floating_product_units Binary32 2810183680=Some (-1).
Proof.
  apply (compute_widened_half_product_units NearestEven 32769 1 3011510272 864026624 2810183680 (-1) 1);
    vm_compute; reflexivity.
Qed.
Example finite_widening_has_no_headroom_premise :
  floating_raw_valid Binary32 947912704 /\
  reference_finite Binary32 (reference_from_bits Binary32 947912704)=true /\
  reference_real Binary32 (reference_from_bits Binary32 947912704)=
    reference_real Binary16 (reference_from_bits Binary16 1024).
Proof.
  apply (compute_half_widen_finite NearestEven 1024 947912704).
  - apply (finite_units_valid Binary16 1024 1024); vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.
Example largest_product_has_no_headroom_premise :
  floating_raw_valid Binary32 1333772292 /\
  reference_finite Binary32 (reference_from_bits Binary32 1333772292)=true /\
  reference_real Binary32 (reference_from_bits Binary32 1333772292)=
    (reference_real Binary16 (reference_from_bits Binary16 31743)*
     reference_real Binary16 (reference_from_bits Binary16 31743))%R.
Proof.
  apply (compute_widened_half_product_finite NearestEven 31743 31743 1199562752 1199562752 1333772292).
  all: try (apply (finite_units_valid Binary16 31743 1098974756864); vm_compute; reflexivity).
  all: vm_compute; reflexivity.
Qed.
Example excluded_infinity_units : floating_finite_units Binary16 31744=None.
Proof. vm_compute; reflexivity. Qed.
Example excluded_nan_units : floating_finite_units Binary16 32256=None.
Proof. vm_compute; reflexivity. Qed.
Example excluded_invalid_raw_units : floating_finite_units Binary16 65536=None.
Proof. vm_compute; reflexivity. Qed.
