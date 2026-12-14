(** Reference arithmetic checks; these tests do not certify a GPU instruction. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.numerics Require Import FloatingArithmetic.
Open Scope Z_scope.

Example Binary16_add :
  floating_binary Binary16 NearestEven FloatingAdd 15360 16384 = Some 16896.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_multiply :
  floating_binary Binary16 NearestEven FloatingMultiply 16384 16896 = Some 17920.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_fma :
  floating_fma Binary16 NearestEven 15360 16384 15360 = Some 16896.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_add :
  floating_binary Binary32 NearestEven FloatingAdd 1065353216 1073741824 = Some 1077936128.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_multiply :
  floating_binary Binary32 NearestEven FloatingMultiply 1073741824 1077936128 = Some 1086324736.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_fma :
  floating_fma Binary32 NearestEven 1065353216 1073741824 1065353216 = Some 1077936128.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_NearestEven :
  floating_binary Binary16 NearestEven FloatingAdd 15360 4096 = Some 15360.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_TowardZero :
  floating_binary Binary16 TowardZero FloatingAdd 15360 4096 = Some 15360.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_TowardNegative :
  floating_binary Binary16 TowardNegative FloatingAdd 15360 4096 = Some 15360.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_TowardPositive :
  floating_binary Binary16 TowardPositive FloatingAdd 15360 4096 = Some 15361.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_NearestAway :
  floating_binary Binary16 NearestAway FloatingAdd 15360 4096 = Some 15361.
Proof. vm_compute. reflexivity. Qed.

Example single_tie_NearestEven :
  floating_binary Binary32 NearestEven FloatingAdd 1065353216 864026624 = Some 1065353216.
Proof. vm_compute. reflexivity. Qed.

Example single_tie_TowardPositive :
  floating_binary Binary32 TowardPositive FloatingAdd 1065353216 864026624 = Some 1065353217.
Proof. vm_compute. reflexivity. Qed.

Example single_tie_NearestAway :
  floating_binary Binary32 NearestAway FloatingAdd 1065353216 864026624 = Some 1065353217.
Proof. vm_compute. reflexivity. Qed.

Example negative_half_tie_TowardNegative :
  floating_binary Binary16 TowardNegative FloatingAdd 48128 36864 = Some 48129.
Proof. vm_compute. reflexivity. Qed.

Example negative_half_tie_TowardPositive :
  floating_binary Binary16 TowardPositive FloatingAdd 48128 36864 = Some 48128.
Proof. vm_compute. reflexivity. Qed.

Example half_underflow_NearestEven :
  floating_binary Binary16 NearestEven FloatingMultiply 1 14336 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example half_underflow_TowardPositive :
  floating_binary Binary16 TowardPositive FloatingMultiply 1 14336 = Some 1.
Proof. vm_compute. reflexivity. Qed.

Example half_underflow_NearestAway :
  floating_binary Binary16 NearestAway FloatingMultiply 1 14336 = Some 1.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_underflow :
  floating_binary Binary16 TowardNegative FloatingMultiply 32769 14336 = Some 32769.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_overflow_NearestEven :
  floating_binary Binary16 NearestEven FloatingMultiply 31743 16384 = Some 31744.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_overflow_TowardZero :
  floating_binary Binary16 TowardZero FloatingMultiply 31743 16384 = Some 31743.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_overflow_NearestEven :
  floating_binary Binary32 NearestEven FloatingMultiply 2139095039 1073741824 = Some 2139095040.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_overflow_TowardZero :
  floating_binary Binary32 TowardZero FloatingMultiply 2139095039 1073741824 = Some 2139095039.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_overflow :
  floating_binary Binary16 TowardPositive FloatingMultiply 64511 16384 = Some 64511.
Proof. vm_compute. reflexivity. Qed.

Example half_gradual_underflow :
  floating_binary Binary16 NearestEven FloatingAdd 1023 1 = Some 1024.
Proof. vm_compute. reflexivity. Qed.

Example single_gradual_underflow :
  floating_binary Binary32 NearestEven FloatingAdd 8388607 1 = Some 8388608.
Proof. vm_compute. reflexivity. Qed.

Example half_infinities :
  floating_binary Binary16 NearestEven FloatingAdd 31744 64512 = Some 32256.
Proof. vm_compute. reflexivity. Qed.

Example single_infinity_zero :
  floating_binary Binary32 NearestEven FloatingMultiply 2139095040 0 = Some 2143289344.
Proof. vm_compute. reflexivity. Qed.

Example half_nan_payload :
  floating_binary Binary16 NearestEven FloatingAdd 32257 15360 = Some 32256.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_nan :
  floating_binary Binary16 NearestEven FloatingMultiply 65025 15360 = Some 32256.
Proof. vm_compute. reflexivity. Qed.

Example single_signaling_nan :
  floating_binary Binary32 NearestEven FloatingAdd 2139095041 1065353216 = Some 2143289344.
Proof. vm_compute. reflexivity. Qed.

Example half_zero_cancel :
  floating_binary Binary16 NearestEven FloatingAdd 32768 0 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example half_zero_cancel_down :
  floating_binary Binary16 TowardNegative FloatingAdd 32768 0 = Some 32768.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_zeros :
  floating_binary Binary16 NearestEven FloatingAdd 32768 32768 = Some 32768.
Proof. vm_compute. reflexivity. Qed.

Example single_negative_zero :
  floating_binary Binary32 NearestEven FloatingMultiply 2147483648 1065353216 = Some 2147483648.
Proof. vm_compute. reflexivity. Qed.

Example half_fma_one_rounding :
  floating_fma Binary16 NearestEven 15361 15361 48130 = Some 16.
Proof. vm_compute. reflexivity. Qed.

Example half_separate_product :
  floating_binary Binary16 NearestEven FloatingMultiply 15361 15361 = Some 15362.
Proof. vm_compute. reflexivity. Qed.

Example half_separate_sum :
  floating_binary Binary16 NearestEven FloatingAdd 15362 48130 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example single_fma_one_rounding :
  floating_fma Binary32 NearestEven 1065353217 1065353217 3212836866 = Some 679477248.
Proof. vm_compute. reflexivity. Qed.

Example single_separate_product :
  floating_binary Binary32 NearestEven FloatingMultiply 1065353217 1065353217 = Some 1065353218.
Proof. vm_compute. reflexivity. Qed.

Example single_separate_sum :
  floating_binary Binary32 NearestEven FloatingAdd 1065353218 3212836866 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example single_reassociation_left :
  (match floating_binary Binary32 NearestEven FloatingAdd 1266679808 1065353216 with Some r => floating_binary Binary32 NearestEven FloatingAdd r 3414163456 | None => None end) = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example single_reassociation_right :
  (match floating_binary Binary32 NearestEven FloatingAdd 1065353216 3414163456 with Some r => floating_binary Binary32 NearestEven FloatingAdd 1266679808 r | None => None end) = Some 1065353216.
Proof. vm_compute. reflexivity. Qed.

Example negative_operand :
  floating_binary Binary16 NearestEven FloatingAdd (-1) 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example oversized_operand :
  floating_binary Binary32 NearestEven FloatingMultiply 0 4294967296 = None.
Proof. vm_compute. reflexivity. Qed.

Example fma_first :
  floating_fma Binary16 NearestEven 65536 0 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example fma_second :
  floating_fma Binary16 NearestEven 0 (-1) 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example fma_third :
  floating_fma Binary32 NearestEven 0 0 4294967296 = None.
Proof. vm_compute. reflexivity. Qed.
