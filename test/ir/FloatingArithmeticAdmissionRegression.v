(** * Generic binary arithmetic admission and exact representative results. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingCompute FloatingArithmeticTotality
  RuntimeBinding StructuredIR SequenceAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition arithmetic_facts : admission_facts :=
  [(0%nat,AdmissionFloating Binary32);(1%nat,AdmissionFloating Binary32)].
Example arithmetic_add_admitted : check_admission_instruction Index64 arithmetic_facts
  (FloatingInstruction 2 (FloatBinary Binary32 NearestEven ComputeAdd) [0%nat;1%nat])=
  Some ((2%nat,AdmissionFloating Binary32)::arithmetic_facts).
Proof. reflexivity. Qed.
Example arithmetic_multiply_admitted : check_admission_instruction Index64 arithmetic_facts
  (FloatingInstruction 2 (FloatBinary Binary32 NearestEven ComputeMultiply) [0%nat;1%nat])<>None.
Proof. vm_compute;discriminate. Qed.
Example arithmetic_format_mismatch_rejected : check_admission_instruction Index64
  [(0%nat,AdmissionFloating Binary16);(1%nat,AdmissionFloating Binary32)]
  (FloatingInstruction 2 (FloatBinary Binary32 NearestEven ComputeAdd) [0%nat;1%nat])=None.
Proof. reflexivity. Qed.
Example arithmetic_fma_selected : floating_scalar_total_check (FloatFMA Binary32 NearestEven)=true.
Proof. reflexivity. Qed.
Example arithmetic_add_subnormal : floating_compute_binary Binary32 NearestEven ComputeAdd 1 1=Some 2.
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_add_negative_zeros : floating_compute_binary Binary32 NearestEven ComputeAdd 2147483648 2147483648=Some 2147483648.
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_add_opposite_infinities : floating_compute_binary Binary32 NearestEven ComputeAdd 2139095040 4286578688=Some 2143289344.
Proof. vm_compute;reflexivity. Qed.
Example arithmetic_add_tie_even : floating_compute_binary Binary32 NearestEven ComputeAdd 1065353216 864026624=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
