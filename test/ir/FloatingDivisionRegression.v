(** * Strict division: representative boundaries and common admission. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar FloatingCompute FloatingOps FloatingArithmeticTotality
  NormalizedFloating NormalizedTypes RuntimeTypes SequenceAdmission StructuredIR.
From Kcert.Spec.profiles.a100_v0 Require Import Floating.
Import ListNotations.
Open Scope Z_scope.
Example division_boundary_0 : floating_compute_binary Binary32 NearestEven ComputeDivide 0 0=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_1 : floating_compute_binary Binary32 NearestEven ComputeDivide 2147483648 0=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_2 : floating_compute_binary Binary32 NearestEven ComputeDivide 0 3212836864=Some 2147483648.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_3 : floating_compute_binary Binary32 NearestEven ComputeDivide 2147483648 3212836864=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_4 : floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 0=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_5 : floating_compute_binary Binary32 NearestEven ComputeDivide 3212836864 0=Some 4286578688.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_6 : floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 2147483648=Some 4286578688.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_7 : floating_compute_binary Binary32 NearestEven ComputeDivide 2139095040 2139095040=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_8 : floating_compute_binary Binary32 NearestEven ComputeDivide 4286578688 3212836864=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_9 : floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 4286578688=Some 2147483648.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_10 : floating_compute_binary Binary32 NearestEven ComputeDivide 3212836864 2139095040=Some 2147483648.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_11 : floating_compute_binary Binary32 NearestEven ComputeDivide 2141192193 1065353216=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_12 : floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 4288675841=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_13 : floating_compute_binary Binary32 NearestEven ComputeDivide 1 1073741824=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_14 : floating_compute_binary Binary32 NearestEven ComputeDivide 3 1073741824=Some 2.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_15 : floating_compute_binary Binary32 NearestEven ComputeDivide 2147483649 1073741824=Some 2147483648.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_16 : floating_compute_binary Binary32 NearestEven ComputeDivide 2147483651 1073741824=Some 2147483650.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_17 : floating_compute_binary Binary32 NearestEven ComputeDivide 8388608 1073741824=Some 4194304.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_18 : floating_compute_binary Binary32 NearestEven ComputeDivide 8388607 1056964608=Some 16777214.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_19 : floating_compute_binary Binary32 NearestEven ComputeDivide 2139095039 1056964608=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_20 : floating_compute_binary Binary32 NearestEven ComputeDivide 4286578687 1056964608=Some 4286578688.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_21 : floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 1077936128=Some 1051372203.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_22 : floating_compute_binary Binary32 NearestEven ComputeDivide 1142027192 1123155968=Some 1083860290.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_23 : floating_compute_binary Binary32 NearestEven ComputeDivide 1065353217 1065353216=Some 1065353217.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_24 : floating_compute_binary Binary32 NearestEven ComputeDivide 1 2139095039=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example division_boundary_25 : floating_compute_binary Binary32 NearestEven ComputeDivide 2139095039 1=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.

Example fp32_division_decoded : construct_normalized_floating Index64 (FloatingBinaryCode ComputeDivide) []
  [FloatingType Binary32;FloatingType Binary32] (FloatingType Binary32)=Some (FloatBinary Binary32 NearestEven ComputeDivide).
Proof. reflexivity. Qed.
Example fp16_division_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeDivide) []
  [FloatingType Binary16;FloatingType Binary16] (FloatingType Binary16)=None.
Proof. reflexivity. Qed.
Example division_rounding_attribute_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeDivide)
  [("roundingmode"%string,FloatingRounding TowardZero)]
  [FloatingType Binary32;FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example division_fast_reciprocal_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeDivide)
  [("fastmath"%string,FloatingFastMath [FastReciprocal])]
  [FloatingType Binary32;FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example division_mixed_format_rejected : construct_normalized_floating Index64 (FloatingBinaryCode ComputeDivide) []
  [FloatingType Binary16;FloatingType Binary32] (FloatingType Binary32)=None.
Proof. reflexivity. Qed.
Example division_admitted : check_admission_instruction Index64
  [(0%nat,AdmissionFloating Binary32);(1%nat,AdmissionFloating Binary32)]
  (FloatingInstruction 2 (FloatBinary Binary32 NearestEven ComputeDivide) [0%nat;1%nat])=
  Some [(2%nat,AdmissionFloating Binary32);(0%nat,AdmissionFloating Binary32);(1%nat,AdmissionFloating Binary32)].
Proof. reflexivity. Qed.
