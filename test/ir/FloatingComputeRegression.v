(** Pure arithmetic checks; no mathematical foundation or GPU conformance premise. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingCompute FloatingResult.
Open Scope Z_scope.

Example Binary16_add :
  floating_compute_binary Binary16 NearestEven ComputeAdd 15360 16384 = Some 16896.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_multiply :
  floating_compute_binary Binary16 NearestEven ComputeMultiply 16384 16896 = Some 17920.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_fma :
  floating_compute_fma Binary16 NearestEven 15360 16384 15360 = Some 16896.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_add :
  floating_compute_binary Binary32 NearestEven ComputeAdd 1065353216 1073741824 = Some 1077936128.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_multiply :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 1073741824 1077936128 = Some 1086324736.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_fma :
  floating_compute_fma Binary32 NearestEven 1065353216 1073741824 1065353216 = Some 1077936128.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_NearestEven :
  floating_compute_binary Binary16 NearestEven ComputeAdd 15360 4096 = Some 15360.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_TowardZero :
  floating_compute_binary Binary16 TowardZero ComputeAdd 15360 4096 = Some 15360.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_TowardNegative :
  floating_compute_binary Binary16 TowardNegative ComputeAdd 15360 4096 = Some 15360.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_TowardPositive :
  floating_compute_binary Binary16 TowardPositive ComputeAdd 15360 4096 = Some 15361.
Proof. vm_compute. reflexivity. Qed.

Example half_tie_NearestAway :
  floating_compute_binary Binary16 NearestAway ComputeAdd 15360 4096 = Some 15361.
Proof. vm_compute. reflexivity. Qed.

Example single_tie_NearestEven :
  floating_compute_binary Binary32 NearestEven ComputeAdd 1065353216 864026624 = Some 1065353216.
Proof. vm_compute. reflexivity. Qed.

Example single_tie_TowardPositive :
  floating_compute_binary Binary32 TowardPositive ComputeAdd 1065353216 864026624 = Some 1065353217.
Proof. vm_compute. reflexivity. Qed.

Example single_tie_NearestAway :
  floating_compute_binary Binary32 NearestAway ComputeAdd 1065353216 864026624 = Some 1065353217.
Proof. vm_compute. reflexivity. Qed.

Example negative_half_tie_TowardNegative :
  floating_compute_binary Binary16 TowardNegative ComputeAdd 48128 36864 = Some 48129.
Proof. vm_compute. reflexivity. Qed.

Example negative_half_tie_TowardPositive :
  floating_compute_binary Binary16 TowardPositive ComputeAdd 48128 36864 = Some 48128.
Proof. vm_compute. reflexivity. Qed.

Example half_underflow_NearestEven :
  floating_compute_binary Binary16 NearestEven ComputeMultiply 1 14336 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example half_underflow_TowardPositive :
  floating_compute_binary Binary16 TowardPositive ComputeMultiply 1 14336 = Some 1.
Proof. vm_compute. reflexivity. Qed.

Example half_underflow_NearestAway :
  floating_compute_binary Binary16 NearestAway ComputeMultiply 1 14336 = Some 1.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_underflow :
  floating_compute_binary Binary16 TowardNegative ComputeMultiply 32769 14336 = Some 32769.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_overflow_NearestEven :
  floating_compute_binary Binary16 NearestEven ComputeMultiply 31743 16384 = Some 31744.
Proof. vm_compute. reflexivity. Qed.

Example Binary16_overflow_TowardZero :
  floating_compute_binary Binary16 TowardZero ComputeMultiply 31743 16384 = Some 31743.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_overflow_NearestEven :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 2139095039 1073741824 = Some 2139095040.
Proof. vm_compute. reflexivity. Qed.

Example Binary32_overflow_TowardZero :
  floating_compute_binary Binary32 TowardZero ComputeMultiply 2139095039 1073741824 = Some 2139095039.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_overflow :
  floating_compute_binary Binary16 TowardPositive ComputeMultiply 64511 16384 = Some 64511.
Proof. vm_compute. reflexivity. Qed.

Example half_gradual_underflow :
  floating_compute_binary Binary16 NearestEven ComputeAdd 1023 1 = Some 1024.
Proof. vm_compute. reflexivity. Qed.

Example single_gradual_underflow :
  floating_compute_binary Binary32 NearestEven ComputeAdd 8388607 1 = Some 8388608.
Proof. vm_compute. reflexivity. Qed.

Example half_infinities :
  floating_compute_binary Binary16 NearestEven ComputeAdd 31744 64512 = Some 32256.
Proof. vm_compute. reflexivity. Qed.

Example single_infinity_zero :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 2139095040 0 = Some 2143289344.
Proof. vm_compute. reflexivity. Qed.

Example half_nan_payload :
  floating_compute_binary Binary16 NearestEven ComputeAdd 32257 15360 = Some 32256.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_nan :
  floating_compute_binary Binary16 NearestEven ComputeMultiply 65025 15360 = Some 32256.
Proof. vm_compute. reflexivity. Qed.

Example single_signaling_nan :
  floating_compute_binary Binary32 NearestEven ComputeAdd 2139095041 1065353216 = Some 2143289344.
Proof. vm_compute. reflexivity. Qed.

Example half_zero_cancel :
  floating_compute_binary Binary16 NearestEven ComputeAdd 32768 0 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example half_zero_cancel_down :
  floating_compute_binary Binary16 TowardNegative ComputeAdd 32768 0 = Some 32768.
Proof. vm_compute. reflexivity. Qed.

Example half_negative_zeros :
  floating_compute_binary Binary16 NearestEven ComputeAdd 32768 32768 = Some 32768.
Proof. vm_compute. reflexivity. Qed.

Example single_negative_zero :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 2147483648 1065353216 = Some 2147483648.
Proof. vm_compute. reflexivity. Qed.

Example half_fma_one_rounding :
  floating_compute_fma Binary16 NearestEven 15361 15361 48130 = Some 16.
Proof. vm_compute. reflexivity. Qed.

Example half_separate_product :
  floating_compute_binary Binary16 NearestEven ComputeMultiply 15361 15361 = Some 15362.
Proof. vm_compute. reflexivity. Qed.

Example half_separate_sum :
  floating_compute_binary Binary16 NearestEven ComputeAdd 15362 48130 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example single_fma_one_rounding :
  floating_compute_fma Binary32 NearestEven 1065353217 1065353217 3212836866 = Some 679477248.
Proof. vm_compute. reflexivity. Qed.

Example single_separate_product :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 1065353217 1065353217 = Some 1065353218.
Proof. vm_compute. reflexivity. Qed.

Example single_separate_sum :
  floating_compute_binary Binary32 NearestEven ComputeAdd 1065353218 3212836866 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example single_reassociation_left :
  (match floating_compute_binary Binary32 NearestEven ComputeAdd 1266679808 1065353216 with Some r => floating_compute_binary Binary32 NearestEven ComputeAdd r 3414163456 | None => None end) = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example single_reassociation_right :
  (match floating_compute_binary Binary32 NearestEven ComputeAdd 1065353216 3414163456 with Some r => floating_compute_binary Binary32 NearestEven ComputeAdd 1266679808 r | None => None end) = Some 1065353216.
Proof. vm_compute. reflexivity. Qed.

Example negative_operand :
  floating_compute_binary Binary16 NearestEven ComputeAdd (-1) 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example oversized_operand :
  floating_compute_binary Binary32 NearestEven ComputeMultiply 0 4294967296 = None.
Proof. vm_compute. reflexivity. Qed.

Example fma_first :
  floating_compute_fma Binary16 NearestEven 65536 0 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example fma_second :
  floating_compute_fma Binary16 NearestEven 0 (-1) 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example fma_third :
  floating_compute_fma Binary32 NearestEven 0 0 4294967296 = None.
Proof. vm_compute. reflexivity. Qed.

Example half_arithmetic_nan_variation : floating_result_equivb Binary16 32256 65025=true.
Proof. vm_compute. reflexivity. Qed.
Example single_arithmetic_nan_variation : floating_result_equivb Binary32 2143289344 4286578689=true.
Proof. vm_compute. reflexivity. Qed.
Example half_nan_payload_variation : floating_result_equivb Binary16 31745 32767=true.
Proof. vm_compute. reflexivity. Qed.
Example half_zero_sign_rejected : floating_result_equivb Binary16 0 32768=false.
Proof. vm_compute. reflexivity. Qed.
Example single_zero_sign_rejected : floating_result_equivb Binary32 0 2147483648=false.
Proof. vm_compute. reflexivity. Qed.
Example infinity_nan_rejected : floating_result_equivb Binary32 2139095040 2143289344=false.
Proof. vm_compute. reflexivity. Qed.
Example finite_nan_rejected : floating_result_equivb Binary16 15360 32256=false.
Proof. vm_compute. reflexivity. Qed.
Example finite_rounding_change_rejected : floating_result_equivb Binary16 15360 15361=false.
Proof. vm_compute. reflexivity. Qed.
Example nan_invalid_representation_rejected : floating_result_equivb Binary16 32256 65536=false.
Proof. vm_compute. reflexivity. Qed.
Example format_interpretation_rejected : floating_result_equivb Binary16 32256 2143289344=false.
Proof. vm_compute. reflexivity. Qed.
Example finite_exact_admitted : floating_result_equivb Binary32 1065353216 1065353216=true.
Proof. vm_compute. reflexivity. Qed.
Example negative_zero_exact_admitted : floating_result_equivb Binary32 2147483648 2147483648=true.
Proof. vm_compute. reflexivity. Qed.
Example fma_nan_first : floating_compute_fma Binary16 NearestEven 65025 15360 15360=Some 32256.
Proof. vm_compute. reflexivity. Qed.
Example fma_nan_second : floating_compute_fma Binary32 NearestEven 1065353216 2139095041 1065353216=Some 2143289344.
Proof. vm_compute. reflexivity. Qed.
Example fma_nan_third : floating_compute_fma Binary16 NearestEven 15360 15360 32767=Some 32256.
Proof. vm_compute. reflexivity. Qed.
