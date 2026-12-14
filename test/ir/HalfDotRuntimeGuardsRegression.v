(** Executable boundary tests for the shared two-comparison guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingOps FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FloatingUnits HalfDotScalar HalfDotGuards.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
Import ListNotations.
Open Scope Z_scope.

Definition regression_true_flag result := match result with
  | Returned (ScalarBinding (Bits (Integer W1) bits)) => bits =? 1
  | _ => false end.
Definition regression_half_guard (left right : runtime_binding) : bool :=
  match eval_floating Index64 FloatExtend [left],eval_floating Index64 FloatExtend [right] with
  | Returned x,Returned y =>
    match eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeMultiply) [x;y] with
    | Returned product =>
      regression_true_flag (eval_floating Index64 (FloatCompare Binary32 FloatOrderedLessEqual)
        [FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits);product]) &&
      regression_true_flag (eval_floating Index64 (FloatCompare Binary32 FloatOrderedLessEqual)
        [product;FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)])
    | _ => false end
  | _,_ => false end.
Definition regression_half_bits bits := FloatingBinding (FloatBits Binary16 bits).
Definition regression_bits_guard left right := regression_half_guard (regression_half_bits left) (regression_half_bits right).

Example guard_positive_boundary : regression_bits_guard 22528 15360=true.
Proof. vm_compute;reflexivity. Qed.
Example guard_negative_boundary : regression_bits_guard 55296 15360=true.
Proof. vm_compute;reflexivity. Qed.
Example guard_positive_outside : regression_bits_guard 22529 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_negative_outside : regression_bits_guard 55297 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_positive_infinity : regression_bits_guard 31744 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_negative_infinity : regression_bits_guard 64512 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_zero_times_infinity : regression_bits_guard 0 31744=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_nan : regression_bits_guard 32256 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_signaling_nan : regression_bits_guard 31745 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_negative_nan : regression_bits_guard 65024 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_smallest_subnormal_product : regression_bits_guard 1 1=true.
Proof. vm_compute;reflexivity. Qed.
Example guard_signed_zero : regression_bits_guard 32768 15360=true.
Proof. vm_compute;reflexivity. Qed.
Example guard_large_operand_zero_product : regression_bits_guard 31743 0=true.
Proof. vm_compute;reflexivity. Qed.
Example guard_large_finite_product : regression_bits_guard 31743 31743=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_invalid_raw : regression_bits_guard 65536 15360=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_poison_left : regression_half_guard (FloatingBinding (FloatPoison Binary16)) (regression_half_bits 15360)=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_poison_right : regression_half_guard (regression_half_bits 15360) (FloatingBinding (FloatPoison Binary16))=false.
Proof. vm_compute;reflexivity. Qed.
Example guard_wrong_format : regression_half_guard (FloatingBinding (FloatBits Binary32 1065353216)) (regression_half_bits 15360)=false.
Proof. vm_compute;reflexivity. Qed.

Example actual_half_fma_exact : eval_floating Index64 (FloatFMA Binary16 NearestEven)
  [regression_half_bits 15360;regression_half_bits 16384;regression_half_bits 0]=Returned (regression_half_bits 16384).
Proof. vm_compute;reflexivity. Qed.
Example actual_half_fma_subnormal_carry_rounds : eval_floating Index64 (FloatFMA Binary16 NearestEven)
  [regression_half_bits 15360;regression_half_bits 15360;regression_half_bits 1]=Returned (regression_half_bits 15360).
Proof. vm_compute;reflexivity. Qed.
Example actual_half_fma_signed_zero : eval_floating Index64 (FloatFMA Binary16 NearestEven)
  [regression_half_bits 32768;regression_half_bits 15360;regression_half_bits 32768]=Returned (regression_half_bits 32768).
Proof. vm_compute;reflexivity. Qed.
Example actual_half_fma_overflow : eval_floating Index64 (FloatFMA Binary16 NearestEven)
  [regression_half_bits 31743;regression_half_bits 31743;regression_half_bits 0]=Returned (regression_half_bits 31744).
Proof. vm_compute;reflexivity. Qed.
Example half_fma_overflow_headroom_rejected : product_grid_guardb Binary16 ((65504*2^24)*(65504*2^24))=false.
Proof. vm_compute;reflexivity. Qed.

Print Assumptions regression_true_flag.
Print Assumptions regression_half_guard.
Print Assumptions regression_half_bits.
Print Assumptions regression_bits_guard.
Print Assumptions guard_positive_boundary.
Print Assumptions guard_negative_boundary.
Print Assumptions guard_positive_outside.
Print Assumptions guard_negative_outside.
Print Assumptions guard_positive_infinity.
Print Assumptions guard_negative_infinity.
Print Assumptions guard_zero_times_infinity.
Print Assumptions guard_nan.
Print Assumptions guard_signaling_nan.
Print Assumptions guard_negative_nan.
Print Assumptions guard_smallest_subnormal_product.
Print Assumptions guard_signed_zero.
Print Assumptions guard_large_operand_zero_product.
Print Assumptions guard_large_finite_product.
Print Assumptions guard_invalid_raw.
Print Assumptions guard_poison_left.
Print Assumptions guard_poison_right.
Print Assumptions guard_wrong_format.
Print Assumptions actual_half_fma_exact.
Print Assumptions actual_half_fma_subnormal_carry_rounds.
Print Assumptions actual_half_fma_signed_zero.
Print Assumptions actual_half_fma_overflow.
Print Assumptions half_fma_overflow_headroom_rejected.
