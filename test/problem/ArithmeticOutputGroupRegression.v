(** Shared complete lane coverage and source-result provenance. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingCompute StructuredIR.
From Kcert.Analyses Require Import memory.IndexProvenance base.ArithmeticOutputGroups.
Import ListNotations.
Local Open Scope nat_scope.
Definition group_expression lane := {|affine_row:=2%Z;affine_column:=0%Z;affine_constant:=lane|}.
Definition group_store lane := {|group_store_view:=2;group_store_value:=6;group_store_index:=3;
  group_store_expression:=group_expression lane;group_store_prefix:=[]|}.
Example complete_two_lanes : complete_arithmetic_groupb 2 [group_store 0;group_store 1]=true.
Proof. reflexivity. Qed.
Example missing_lane_refused : complete_arithmetic_groupb 2 [group_store 0]=false.
Proof. reflexivity. Qed.
Example duplicate_lane_refused : complete_arithmetic_groupb 2 [group_store 0;group_store 1;group_store 1]=false.
Proof. reflexivity. Qed.
Example out_of_group_refused : arithmetic_group_positionb (group_expression 2)=false.
Proof. reflexivity. Qed.
Example unknown_result_refused : arithmetic_binary_resultb Binary16 6 []=false.
Proof. reflexivity. Qed.
Example actual_half_result : arithmetic_binary_resultb Binary16 6
  [FloatingInstruction 6 (FloatBinary Binary16 NearestEven ComputeMultiply) [4;5]]=true.
Proof. reflexivity. Qed.
Example format_mismatch_refused : arithmetic_binary_resultb Binary32 6
  [FloatingInstruction 6 (FloatBinary Binary16 NearestEven ComputeMultiply) [4;5]]=false.
Proof. reflexivity. Qed.
