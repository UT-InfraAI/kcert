(** * Strict FP32 subtraction: raw boundary results, admission and refusals.
    Expected results come from the independent exact-rational oracle in
    test/compiler/fp32_subtract_fixtures.py, which spells out the IEEE 754
    special cases rather than reusing [x + (-y)]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingValue FloatingCompute FloatingOps
  FloatingArithmeticTotality NormalizedFloating NormalizedTypes NormalizedPrimitive RuntimeTypes SequenceAdmission StructuredIR.
From Kcert.Spec.target Require Import Floating.
From Kcert.Spec.profiles.a100_v0 Require Import Floating.
From Kcert.Spec.numerics Require Import FloatingSubtraction.
Import ListNotations.
Open Scope Z_scope.
(** +0 - +0 = +0 *)
Example subtraction_boundary_0 : floating_compute_binary Binary32 NearestEven ComputeSubtract 0 0=Some 0.
Proof. vm_compute;reflexivity. Qed.
(** -0 - -0 = +0 *)
Example subtraction_boundary_1 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2147483648 2147483648=Some 0.
Proof. vm_compute;reflexivity. Qed.
(** -0 - +0 = -0 *)
Example subtraction_boundary_2 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2147483648 0=Some 2147483648.
Proof. vm_compute;reflexivity. Qed.
(** +0 - -0 = +0 *)
Example subtraction_boundary_3 : floating_compute_binary Binary32 NearestEven ComputeSubtract 0 2147483648=Some 0.
Proof. vm_compute;reflexivity. Qed.
(** x - x = +0 *)
Example subtraction_boundary_4 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 1065353216=Some 0.
Proof. vm_compute;reflexivity. Qed.
(** (-x) - (-x) = +0 *)
Example subtraction_boundary_5 : floating_compute_binary Binary32 NearestEven ComputeSubtract 3212836864 3212836864=Some 0.
Proof. vm_compute;reflexivity. Qed.
(** subnormal x - x = +0 *)
Example subtraction_boundary_6 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1 1=Some 0.
Proof. vm_compute;reflexivity. Qed.
(** 3 - 1 = 2 *)
Example subtraction_boundary_7 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1077936128 1065353216=Some 1073741824.
Proof. vm_compute;reflexivity. Qed.
(** 1 - 3 = -2 *)
Example subtraction_boundary_8 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 1077936128=Some 3221225472.
Proof. vm_compute;reflexivity. Qed.
(** 1 - -1 = 2 *)
Example subtraction_boundary_9 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 3212836864=Some 1073741824.
Proof. vm_compute;reflexivity. Qed.
(** exact one-ulp difference *)
Example subtraction_boundary_10 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353217 1065353216=Some 872415232.
Proof. vm_compute;reflexivity. Qed.
(** normal minus subnormal *)
Example subtraction_boundary_11 : floating_compute_binary Binary32 NearestEven ComputeSubtract 8388608 8388607=Some 1.
Proof. vm_compute;reflexivity. Qed.
(** gradual underflow result *)
Example subtraction_boundary_12 : floating_compute_binary Binary32 NearestEven ComputeSubtract 8388609 8388608=Some 1.
Proof. vm_compute;reflexivity. Qed.
(** subnormal difference *)
Example subtraction_boundary_13 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2 1=Some 1.
Proof. vm_compute;reflexivity. Qed.
(** two smallest subnormals *)
Example subtraction_boundary_14 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1 2147483649=Some 2.
Proof. vm_compute;reflexivity. Qed.
(** tie to even keeps 1 *)
Example subtraction_boundary_15 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 864026624=Some 1065353215.
Proof. vm_compute;reflexivity. Qed.
(** above tie rounds down *)
Example subtraction_boundary_16 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 864026625=Some 1065353215.
Proof. vm_compute;reflexivity. Qed.
(** tie to even rounds *)
Example subtraction_boundary_17 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353217 864026624=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
(** overflow to +inf *)
Example subtraction_boundary_18 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2139095039 4286578687=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
(** overflow to -inf *)
Example subtraction_boundary_19 : floating_compute_binary Binary32 NearestEven ComputeSubtract 4286578687 2139095039=Some 4286578688.
Proof. vm_compute;reflexivity. Qed.
(** large exact *)
Example subtraction_boundary_20 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2139095039 2139095038=Some 1937768448.
Proof. vm_compute;reflexivity. Qed.
(** inf - inf = NaN *)
Example subtraction_boundary_21 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2139095040 2139095040=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
(** inf - -inf = inf *)
Example subtraction_boundary_22 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2139095040 4286578688=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
(** -inf - inf = -inf *)
Example subtraction_boundary_23 : floating_compute_binary Binary32 NearestEven ComputeSubtract 4286578688 2139095040=Some 4286578688.
Proof. vm_compute;reflexivity. Qed.
(** 1 - inf = -inf *)
Example subtraction_boundary_24 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 2139095040=Some 4286578688.
Proof. vm_compute;reflexivity. Qed.
(** 1 - -inf = inf *)
Example subtraction_boundary_25 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 4286578688=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
(** inf - 1 = inf *)
Example subtraction_boundary_26 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2139095040 1065353216=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
(** +0 - 1 = -1 *)
Example subtraction_boundary_27 : floating_compute_binary Binary32 NearestEven ComputeSubtract 0 1065353216=Some 3212836864.
Proof. vm_compute;reflexivity. Qed.
(** -0 - -1 = 1 *)
Example subtraction_boundary_28 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2147483648 3212836864=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
(** 1 - 0 = 1 *)
Example subtraction_boundary_29 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 0=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
(** NaN payload left *)
Example subtraction_boundary_30 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2143289635 1065353216=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
(** NaN payload right *)
Example subtraction_boundary_31 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1065353216 4290774102=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
(** signalling NaN left *)
Example subtraction_boundary_32 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2141192193 2139095040=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
(** signalling NaN right *)
Example subtraction_boundary_33 : floating_compute_binary Binary32 NearestEven ComputeSubtract 2139095040 4288675841=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
(** carry into next binade *)
Example subtraction_boundary_34 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1266679807 3204448256=Some 1266679808.
Proof. vm_compute;reflexivity. Qed.
(** 2^24 - 1 rounds to even *)
Example subtraction_boundary_35 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1266679808 1065353216=Some 1266679807.
Proof. vm_compute;reflexivity. Qed.
(** 2^24+2 - 1 exact tie *)
Example subtraction_boundary_36 : floating_compute_binary Binary32 NearestEven ComputeSubtract 1266679809 1065353216=Some 1266679808.
Proof. vm_compute;reflexivity. Qed.

(** The sign flip is exact on payloads and on both zeros. *)
Example flip_positive_zero : floating_compute_flip_sign Binary32 0=2147483648.
Proof. reflexivity. Qed.
Example flip_negative_nan : floating_compute_flip_sign Binary32 4290774102=2143290454.
Proof. reflexivity. Qed.
Example flip_half : floating_compute_flip_sign Binary16 15360=48128.
Proof. reflexivity. Qed.
Example subtract_flip_add : floating_compute_binary Binary32 NearestEven ComputeSubtract 1077936128 1065353216=
  floating_compute_binary Binary32 NearestEven ComputeAdd 1077936128 (floating_compute_flip_sign Binary32 1065353216).
Proof. vm_compute;reflexivity. Qed.

Example subtract_decoded_name : lookup_named "arith.subf"%string primitive_codes=
  Some (CodeFloating (FloatingBinaryCode ComputeSubtract)).
Proof. reflexivity. Qed.
Example fp32_subtraction_decoded : construct_normalized_floating Index64 (FloatingBinaryCode ComputeSubtract) []
  [FloatingType Binary32;FloatingType Binary32] (FloatingType Binary32)=Some (FloatBinary Binary32 NearestEven ComputeSubtract).
Proof. reflexivity. Qed.
Example fp16_subtraction_decoded : construct_normalized_floating Index64 (FloatingBinaryCode ComputeSubtract) []
  [FloatingType Binary16;FloatingType Binary16] (FloatingType Binary16)=Some (FloatBinary Binary16 NearestEven ComputeSubtract).
Proof. reflexivity. Qed.
Example bf16_subtraction_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeSubtract) []
  [FloatingType BFloat16;FloatingType BFloat16] (FloatingType BFloat16)=None.
Proof. reflexivity. Qed.
Example subtraction_rounding_attribute_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeSubtract)
  [("roundingmode"%string,FloatingRounding TowardZero)]
  [FloatingType Binary32;FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example subtraction_no_signed_zeros_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeSubtract)
  [("fastmath"%string,FloatingFastMath [FastNoSignedZeros])]
  [FloatingType Binary32;FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example subtraction_mixed_format_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeSubtract) []
  [FloatingType Binary16;FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example subtraction_admitted : check_admission_instruction Index64
  [(0%nat,AdmissionFloating Binary32);(1%nat,AdmissionFloating Binary32)]
  (FloatingInstruction 2 (FloatBinary Binary32 NearestEven ComputeSubtract) [0%nat;1%nat])=
  Some [(2%nat,AdmissionFloating Binary32);(0%nat,AdmissionFloating Binary32);(1%nat,AdmissionFloating Binary32)].
Proof. reflexivity. Qed.
Example subtraction_poison : eval_floating Index64 (FloatBinary Binary32 NearestEven ComputeSubtract)
  [FloatingBinding (FloatBits Binary32 1065353216);FloatingBinding (FloatPoison Binary32)]=
  Returned (FloatingBinding (FloatPoison Binary32)).
Proof. vm_compute;reflexivity. Qed.
Example a100_fp16_subtraction_nearest_even :
  floating_operation_supported a100_floating_capabilities (FloatBinary Binary16 NearestEven ComputeSubtract)=true /\
  floating_operation_supported a100_floating_capabilities (FloatBinary Binary16 TowardZero ComputeSubtract)=false.
Proof. split;reflexivity. Qed.

(** Binary16 (FP16) nearest-even subtraction boundary checks. *)
Example fp16_sub_zeros :
  floating_compute_binary Binary16 NearestEven ComputeSubtract 0 0 = Some 0 /\
  floating_compute_binary Binary16 NearestEven ComputeSubtract 32768 32768 = Some 0 /\
  floating_compute_binary Binary16 NearestEven ComputeSubtract 32768 0 = Some 32768.
Proof. vm_compute; repeat split; reflexivity. Qed.
Example fp16_sub_finite :
  floating_compute_binary Binary16 NearestEven ComputeSubtract 16896 15360 = Some 16384 /\
  floating_compute_binary Binary16 NearestEven ComputeSubtract 15360 16896 = Some 49152 /\
  floating_compute_binary Binary16 NearestEven ComputeSubtract 15360 15360 = Some 0.
Proof. vm_compute; repeat split; reflexivity. Qed.
Example fp16_sub_specials :
  floating_compute_binary Binary16 NearestEven ComputeSubtract 31744 31744 = Some 32256 /\
  floating_compute_binary Binary16 NearestEven ComputeSubtract 31743 64511 = Some 31744 /\
  floating_compute_binary Binary16 NearestEven ComputeSubtract 1024 1023 = Some 1.
Proof. vm_compute; repeat split; reflexivity. Qed.
