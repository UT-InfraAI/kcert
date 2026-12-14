(** * Strict FP32 sqrt: raw boundary results, admission and refusals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar FloatingUnary FloatingOps FloatingArithmeticTotality
  NormalizedFloating NormalizedTypes RuntimeTypes SequenceAdmission StructuredIR.
From Kcert.Spec.profiles.a100_v0 Require Import Floating.
Import ListNotations.
Open Scope Z_scope.
Example sqrt_boundary_0 : floating_compute_unary Binary32 NearestEven ComputeSqrt 0=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_1 : floating_compute_unary Binary32 NearestEven ComputeSqrt 2147483648=Some 2147483648.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_2 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1=Some 439682291.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_3 : floating_compute_unary Binary32 NearestEven ComputeSqrt 2=Some 444596224.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_4 : floating_compute_unary Binary32 NearestEven ComputeSqrt 3=Some 446481521.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_5 : floating_compute_unary Binary32 NearestEven ComputeSqrt 8388607=Some 536870911.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_6 : floating_compute_unary Binary32 NearestEven ComputeSqrt 8388608=Some 536870912.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_7 : floating_compute_unary Binary32 NearestEven ComputeSqrt 8388609=Some 536870912.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_8 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1065353215=Some 1065353215.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_9 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1065353216=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_10 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1065353217=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_11 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1073741823=Some 1068827891.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_12 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1073741824=Some 1068827891.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_13 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1073741825=Some 1068827892.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_14 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1082130431=Some 1073741823.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_15 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1082130432=Some 1073741824.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_16 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1082130433=Some 1073741824.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_17 : floating_compute_unary Binary32 NearestEven ComputeSqrt 1091567616=Some 1077936128.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_18 : floating_compute_unary Binary32 NearestEven ComputeSqrt 2139095039=Some 1602224127.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_19 : floating_compute_unary Binary32 NearestEven ComputeSqrt 2139095040=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_20 : floating_compute_unary Binary32 NearestEven ComputeSqrt 4286578688=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_21 : floating_compute_unary Binary32 NearestEven ComputeSqrt 3212836864=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_22 : floating_compute_unary Binary32 NearestEven ComputeSqrt 2147483649=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_23 : floating_compute_unary Binary32 NearestEven ComputeSqrt 2143289635=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_24 : floating_compute_unary Binary32 NearestEven ComputeSqrt 4290774102=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_25 : floating_compute_unary Binary32 NearestEven ComputeSqrt 2141192193=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_boundary_26 : floating_compute_unary Binary32 NearestEven ComputeSqrt 4288675841=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example sqrt_fp32_decoded : construct_normalized_floating Index64 (FloatingUnaryCode ComputeSqrt) []
  [FloatingType Binary32] (FloatingType Binary32)=Some (FloatUnary Binary32 NearestEven ComputeSqrt).
Proof. reflexivity. Qed.
Example sqrt_fp16_refused : construct_normalized_floating Index64 (FloatingUnaryCode ComputeSqrt) []
  [FloatingType Binary16] (FloatingType Binary16)=None.
Proof. reflexivity. Qed.
Example sqrt_mixed_type_refused : construct_normalized_floating Index64 (FloatingUnaryCode ComputeSqrt) []
  [FloatingType Binary16] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example sqrt_extra_operand_refused : construct_normalized_floating Index64 (FloatingUnaryCode ComputeSqrt) []
  [FloatingType Binary32;FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example sqrt_fastmath_refused : construct_normalized_floating Index64 (FloatingUnaryCode ComputeSqrt)
  [("fastmath"%string,FloatingFastMath [FastApproximate])]
  [FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example sqrt_rounding_override_refused : construct_normalized_floating Index64 (FloatingUnaryCode ComputeSqrt)
  [("roundingmode"%string,FloatingRounding TowardZero)]
  [FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example sqrt_common_admission : check_admission_instruction Index64
  [(0%nat,AdmissionFloating Binary32)]
  (FloatingInstruction 1 (FloatUnary Binary32 NearestEven ComputeSqrt) [0%nat])=
  Some [(1%nat,AdmissionFloating Binary32);(0%nat,AdmissionFloating Binary32)].
Proof. reflexivity. Qed.
