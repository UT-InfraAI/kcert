(** Arithmetic fold provenance and conservative refusal paths. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute FloatingConversions FloatingHardware StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import ordered.OrderedFoldObservation memory.IndexProvenance mapping.RectangularAccessPlan.
Import ListNotations.
Local Open Scope nat_scope.
Definition index_constant id literal := ScalarInstruction id {|scalar_instruction:=Constant literal;scalar_operands:=[];
  scalar_result:=Index;scalar_properties:=[]|} [].
Definition fold_prefix := [index_constant 0 0;index_constant 1 1;FloatingInstruction 2 (FloatConstant Binary32 0) []].
Definition fold_body := RegionDo (LoadInstruction 6 10 [3])
  (RegionDo (FloatingInstruction 7 (FloatBinary Binary32 NearestEven ComputeAdd) [4;6]) (RegionEnd YieldExit [7])).
Definition fold_instruction body initial := ForInstruction 0 9 1 3 [4] [initial] [5] [FloatingType Binary32] body.
Example ordered_fold_is_checked : ordered_arithmetic_foldb fold_prefix (fold_instruction fold_body 2)=true.
Proof. reflexivity. Qed.
Example unknown_initial_rejected : ordered_arithmetic_foldb fold_prefix (fold_instruction fold_body 8)=false.
Proof. reflexivity. Qed.
Example raw_loaded_nan_yield_rejected : ordered_arithmetic_foldb fold_prefix
  (fold_instruction (RegionDo (LoadInstruction 6 10 [3]) (RegionEnd YieldExit [6])) 2)=false.
Proof. reflexivity. Qed.
Example write_in_fold_rejected : ordered_arithmetic_foldb fold_prefix
  (fold_instruction (RegionDo (StoreInstruction 10 4 [3]) fold_body) 2)=false.
Proof. reflexivity. Qed.
Example duplicate_output_rejected : unique_output_viewsb [10;10]=false.
Proof. reflexivity. Qed.
Example separate_outputs_accepted : unique_output_viewsb [10;11]=true.
Proof. reflexivity. Qed.
Example half_store_requires_half_result : arithmetic_value_formatb Binary16 5 [(5,Binary32)]=false.
Proof. reflexivity. Qed.
Definition half_output := RegionDo (fold_instruction fold_body 2)
  (RegionDo (FloatingInstruction 8 (FloatTruncate NearestEven) [5])
  (RegionDo (StoreInstruction 11 8 [12]) (RegionEnd YieldExit []))).
Example final_truncation_uses_half_output_scope : ordered_fold_store_views Binary16 16
  [(12,row_major_affine 16)] fold_prefix [] half_output=Some [11].
Proof. reflexivity. Qed.
Example wrong_output_address_rejected : ordered_fold_store_views Binary16 16
  [(12,affine_row_index)] fold_prefix [] half_output=None.
Proof. reflexivity. Qed.

Definition masked_fold_body := RegionDo (LoadInstruction 6 10 [3])
  (RegionDo (FloatingInstruction 8 (FloatCompare Binary32 FloatOrderedLessEqual) [2;6])
  (RegionDo (FloatingInstruction 9 (FloatSelect Binary32) [8;6;2])
  (RegionDo (FloatingInstruction 7 (FloatBinary Binary32 NearestEven ComputeAdd) [4;9])
    (RegionEnd YieldExit [7])))).
Example masked_ordered_arithmetic_accepted : ordered_arithmetic_foldb fold_prefix
  (fold_instruction masked_fold_body 2)=true.
Proof. reflexivity. Qed.
Example selected_loaded_nan_yield_rejected : ordered_arithmetic_foldb fold_prefix
  (fold_instruction (RegionDo (LoadInstruction 6 10 [3])
    (RegionDo (FloatingInstruction 9 (FloatSelect Binary32) [8;6;2])
      (RegionEnd YieldExit [9]))) 2)=false.
Proof. reflexivity. Qed.
Example compared_value_is_not_arithmetic_yield : ordered_arithmetic_foldb fold_prefix
  (fold_instruction (RegionDo (FloatingInstruction 8 (FloatCompare Binary32 FloatOrderedLessEqual) [2;6])
    (RegionEnd YieldExit [8])) 2)=false.
Proof. reflexivity. Qed.
Example masked_fold_still_rejects_writes : ordered_arithmetic_foldb fold_prefix
  (fold_instruction (RegionDo (StoreInstruction 10 4 [3]) masked_fold_body) 2)=false.
Proof. reflexivity. Qed.

(** Hardware results inside a fold (#408): [t*log_hw(p)] terms are folded like
    software-profile terms; the descriptor choice is made separately. *)
Definition hardware_log_body := RegionDo (LoadInstruction 6 10 [3])
  (RegionDo (FloatingInstruction 8 (FloatHardwareUnary HardwareFP32LogV1) [6])
  (RegionDo (FloatingInstruction 9 (FloatBinary Binary32 NearestEven ComputeMultiply) [6;8])
  (RegionDo (FloatingInstruction 7 (FloatBinary Binary32 NearestEven ComputeAdd) [4;9])
    (RegionEnd YieldExit [7])))).
Example hardware_log_fold_accepted : ordered_arithmetic_foldb fold_prefix (fold_instruction hardware_log_body 2)=true.
Proof. reflexivity. Qed.
Example hardware_exp_and_div_folds_accepted :
  ordered_arithmetic_foldb fold_prefix (fold_instruction (RegionDo (LoadInstruction 6 10 [3])
    (RegionDo (FloatingInstruction 8 (FloatHardwareUnary HardwareFP32ExpV1) [6])
    (RegionDo (FloatingInstruction 7 (FloatHardwareBinary HardwareFP32DivV1) [4;8])
      (RegionEnd YieldExit [7])))) 2)=true.
Proof. reflexivity. Qed.
Example hardware_fold_unknown_initial_rejected :
  ordered_arithmetic_foldb fold_prefix (fold_instruction hardware_log_body 8)=false.
Proof. reflexivity. Qed.
Example hardware_fold_raw_load_yield_rejected : ordered_arithmetic_foldb fold_prefix
  (fold_instruction (RegionDo (LoadInstruction 6 10 [3])
    (RegionDo (FloatingInstruction 8 (FloatHardwareUnary HardwareFP32LogV1) [6])
      (RegionEnd YieldExit [6]))) 2)=false.
Proof. reflexivity. Qed.
Example hardware_fold_rejects_writes : ordered_arithmetic_foldb fold_prefix
  (fold_instruction (RegionDo (StoreInstruction 10 4 [3]) hardware_log_body) 2)=false.
Proof. reflexivity. Qed.
Example hardware_result_is_single_output : ordered_fold_store_views Binary32 16 [(12,row_major_affine 16)] fold_prefix []
  (RegionDo (fold_instruction hardware_log_body 2) (RegionDo (StoreInstruction 11 5 [12]) (RegionEnd YieldExit [])))=Some [11].
Proof. reflexivity. Qed.
Example hardware_fold_has_no_half_output : ordered_fold_store_views Binary16 16 [(12,row_major_affine 16)] fold_prefix []
  (RegionDo (fold_instruction hardware_log_body 2) (RegionDo (StoreInstruction 11 5 [12]) (RegionEnd YieldExit [])))=None.
Proof. reflexivity. Qed.
