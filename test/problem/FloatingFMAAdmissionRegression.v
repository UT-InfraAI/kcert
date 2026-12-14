(** FMA admission covers defined typed operands. Fusion remains separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome Scalar FloatingMode FloatingValue FloatingCompute RuntimeBinding FloatingOps FloatingArithmeticTotality StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.InstructionAdmissionRules base.ArithmeticObservation ordered.OrderedFoldObservation.
Import ListNotations.
Open Scope Z_scope.
Definition fma_facts := [(0%nat,AdmissionFloating Binary32);(1%nat,AdmissionFloating Binary32);(2%nat,AdmissionFloating Binary32)].
Example fma_defined_operands_admitted : check_instruction_rules common_instruction_rules Index64 fma_facts
  (FloatingInstruction 3 (FloatFMA Binary32 NearestEven) [0%nat;1%nat;2%nat])=
  Some ((3%nat,AdmissionFloating Binary32)::fma_facts).
Proof. vm_compute;reflexivity. Qed.
Example fma_wrong_arity_rejects : check_instruction_rules common_instruction_rules Index64 fma_facts
  (FloatingInstruction 3 (FloatFMA Binary32 NearestEven) [0%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example fma_wrong_format_rejects : check_instruction_rules common_instruction_rules Index64 fma_facts
  (FloatingInstruction 3 (FloatFMA Binary16 NearestEven) [0%nat;1%nat;2%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example fma_existing_result_rejects : check_instruction_rules common_instruction_rules Index64 fma_facts
  (FloatingInstruction 0 (FloatFMA Binary32 NearestEven) [0%nat;1%nat;2%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example fma_missing_operand_rejects : check_instruction_rules common_instruction_rules Index64 fma_facts
  (FloatingInstruction 3 (FloatFMA Binary32 NearestEven) [0%nat;1%nat;4%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example fma_output_is_arithmetic : arithmetic_store_views_format Binary32 9 []
  (RegionDo (FloatingInstruction 3 (FloatFMA Binary32 NearestEven) [0%nat;1%nat;2%nat])
    (RegionDo (StoreInstruction 8 3 [9%nat]) (RegionEnd YieldExit [])))=Some [8%nat].
Proof. vm_compute;reflexivity. Qed.
Example fma_input_transport_has_no_nan_exception : arithmetic_store_views_format Binary32 9 []
  (RegionDo (FloatingInstruction 3 (FloatFMA Binary32 NearestEven) [0%nat;1%nat;2%nat])
    (RegionDo (StoreInstruction 8 0 [9%nat]) (RegionEnd YieldExit [])))=None.
Proof. vm_compute;reflexivity. Qed.
Example fma_fold_yield_is_checked : fold_binary_resultb 3
  [FloatingInstruction 3 (FloatFMA Binary32 NearestEven) [0%nat;1%nat;2%nat]]=true.
Proof. vm_compute;reflexivity. Qed.
Example half_fma_is_not_an_fp32_carry : fold_binary_resultb 3
  [FloatingInstruction 3 (FloatFMA Binary16 NearestEven) [0%nat;1%nat;2%nat]]=false.
Proof. vm_compute;reflexivity. Qed.
Example fma_preserves_negative_zero : eval_floating Index64 (FloatFMA Binary32 NearestEven)
  [FloatingBinding (FloatBits Binary32 2147483648);FloatingBinding (FloatBits Binary32 1065353216);
   FloatingBinding (FloatBits Binary32 2147483648)]=Returned (FloatingBinding (FloatBits Binary32 2147483648)).
Proof. vm_compute;reflexivity. Qed.
Example fma_single_rounding_is_observable : eval_floating Index64 (FloatFMA Binary32 NearestEven)
  [FloatingBinding (FloatBits Binary32 1065353217);FloatingBinding (FloatBits Binary32 1065353217);
   FloatingBinding (FloatBits Binary32 3212836866)]=Returned (FloatingBinding (FloatBits Binary32 679477248)).
Proof. vm_compute;reflexivity. Qed.

(** The native intrinsic retains one FP16 rounding. *)
Example half_fma_public_admission_is_open : floating_scalar_total_check (FloatFMA Binary16 NearestEven)=true.
Proof. reflexivity. Qed.
Example half_fma_double_rounding_reference : eval_floating Index64 (FloatFMA Binary16 NearestEven)
  [FloatingBinding (FloatBits Binary16 15361);FloatingBinding (FloatBits Binary16 15872);
   FloatingBinding (FloatBits Binary16 32769)]=Returned (FloatingBinding (FloatBits Binary16 15873)).
Proof. vm_compute;reflexivity. Qed.
