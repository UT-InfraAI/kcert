(** Capacity selection is checked independently of kernel names and data. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingOps FloatingConversions.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards HalfDotGuards.
From Kcert.Analyses Require Import halfdot.CapacityDotHeadroom.
Import ListNotations.
Open Scope Z_scope.
Example empty_capacity_retains_original_cap:select_capacity_product_cap 0=Some ProductCap128.
Proof. vm_compute;reflexivity. Qed.
Example short_capacity_retains_original_cap:select_capacity_product_cap 256=Some ProductCap128.
Proof. vm_compute;reflexivity. Qed.
Example capacity_512_selects_64:select_capacity_product_cap 512=Some ProductCap64.
Proof. vm_compute;reflexivity. Qed.
Example capacity_4096_selects_8:select_capacity_product_cap 4096=Some ProductCap8.
Proof. vm_compute;reflexivity. Qed.
Example capacity_8192_selects_4:select_capacity_product_cap 8192=Some ProductCap4.
Proof. vm_compute;reflexivity. Qed.
Example capacity_32768_selects_1:select_capacity_product_cap 32768=Some ProductCap1.
Proof. vm_compute;reflexivity. Qed.
Example unsafe_fixed_cap_at_4096_is_refused:capacity_product_guardb ProductCap128 4096=false.
Proof. vm_compute;reflexivity. Qed.
Example unsafe_capacity_is_refused:select_capacity_product_cap 65536=None.
Proof. vm_compute;reflexivity. Qed.
Example narrowed_guard_accepts_boundary:
 floating_compute_compare Binary32 FloatOrderedLessEqual
 (bounded_product_positive_bits ProductCap8)(bounded_product_positive_bits ProductCap8)=Some true.
Proof. vm_compute;reflexivity. Qed.
Example narrowed_guard_rejects_old_boundary:
 floating_compute_compare Binary32 FloatOrderedLessEqual
 (bounded_product_positive_bits ProductCap128)(bounded_product_positive_bits ProductCap8)=Some false.
Proof. vm_compute;reflexivity. Qed.
Example narrowed_guard_rejects_positive_infinity:
 floating_compute_compare Binary32 FloatOrderedLessEqual 2139095040(bounded_product_positive_bits ProductCap8)=Some false.
Proof. vm_compute;reflexivity. Qed.
Example narrowed_guard_rejects_nan:
 floating_compute_compare Binary32 FloatOrderedLessEqual 2143289344(bounded_product_positive_bits ProductCap8)=Some false.
Proof. vm_compute;reflexivity. Qed.
Example accepted_cap_has_proved_headroom:forall count cap,
 select_capacity_product_cap count=Some cap->capacity_product_guardb cap count=true.
Proof. apply selected_capacity_product_cap_checked. Qed.

Example huge_capacity_refuses_before_unary_conversion:
 select_capacity_product_cap_for_count(2^62)=None.
Proof. vm_compute;reflexivity. Qed.
Example negative_capacity_refuses:
 select_capacity_product_cap_for_count(-1)=None.
Proof. vm_compute;reflexivity. Qed.
Example large_capacity_is_a_pass_limit:forall count cap,
 capacity_product_guardb cap count=true->Z.of_nat count<=65504.
Proof. intros count cap Guard;exact(capacity_product_guard_count_ceiling cap count Guard). Qed.
