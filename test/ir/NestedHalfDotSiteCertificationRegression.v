From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeTypes SequenceAdmission FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import Memref ByteEncoding.
From Kcert.Analyses Require Import execution.StructuredEquality base.ContractArguments correspondence.OriginalSourceControls.
From Kcert.Domains.halfdot Require Import NestedHalfDotSiteCertification.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
Import ListNotations.
Open Scope Z_scope.
Definition parsing_body:=RegionEnd YieldExit[].
Definition parsing_description:parsed_half_dot_output:=
 {|parsed_dot_prefix:=[];parsed_dot_lower:=0;parsed_dot_upper:=1;parsed_dot_step:=2;parsed_dot_induction:=3;
 parsed_dot_carry:=4;parsed_dot_seed:=5;parsed_dot_result:=6;parsed_dot_body:=parsing_body;
 parsed_dot_truncated:=7;parsed_dot_postfix:=[];parsed_dot_view:=8;parsed_dot_indices:=[9%nat]|}.
Definition parsing_region store_value truncate_operand:=
 RegionDo(ForInstruction 0 1 2 3[4%nat][5%nat][6%nat][FloatingType Binary32]parsing_body)
 (RegionDo(FloatingInstruction 7(FloatTruncate NearestEven)[truncate_operand])
 (RegionDo(StoreInstruction 8 store_value[9%nat])(RegionEnd YieldExit[]))).
Example parser_valid_output_shape:
 parse_half_dot_output(parsing_region 7 6)=Some parsing_description.
Proof. vm_compute;reflexivity. Qed.
Example parsed_valid_output_is_rechecked:
 structured_region_equalb(parsing_region 7 6)(parsed_half_dot_region parsing_description)=true.
Proof. vm_compute;reflexivity. Qed.
Example parser_store_value_requires_shape_recheck:
 parse_half_dot_output(parsing_region 11 6)=Some parsing_description /\
 structured_region_equalb(parsing_region 11 6)(parsed_half_dot_region parsing_description)=false.
Proof. vm_compute;split;reflexivity. Qed.
Example parser_truncation_operand_requires_shape_recheck:
 parse_half_dot_output(parsing_region 7 11)=Some parsing_description /\
 structured_region_equalb(parsing_region 7 11)(parsed_half_dot_region parsing_description)=false.
Proof. vm_compute;split;reflexivity. Qed.
Example parser_half_carry_is_not_source_fp32_carry:
 parse_half_dot_output(RegionDo(ForInstruction 0 1 2 3[4%nat][5%nat][6%nat][FloatingType Binary16]parsing_body)
 (RegionDo(FloatingInstruction 7(FloatTruncate NearestEven)[6%nat])
 (RegionDo(StoreInstruction 8 7[9%nat])(RegionEnd YieldExit[]))))=None.
Proof. vm_compute;reflexivity. Qed.
Example parser_multiple_carries_are_not_current_source_shape:
 parse_half_dot_output(RegionDo(ForInstruction 0 1 2 3[4%nat;14%nat][5%nat;15%nat][6%nat;16%nat]
 [FloatingType Binary32;ScalarType(Integer W1)]parsing_body)
 (RegionDo(FloatingInstruction 7(FloatTruncate NearestEven)[6%nat])
 (RegionDo(StoreInstruction 8 7[9%nat])(RegionEnd YieldExit[]))))=None.
Proof. vm_compute;reflexivity. Qed.
Example parser_trailing_work_is_not_ignored:
 parse_half_dot_store(RegionDo(StoreInstruction 8 7[9%nat])
 (RegionDo(FloatingInstruction 10(FloatConstant Binary16 0)[])(RegionEnd YieldExit[])))=None.
Proof. vm_compute;reflexivity. Qed.
Example parser_return_instead_of_yield_refused:
 parse_half_dot_store(RegionDo(StoreInstruction 8 7[9%nat])(RegionEnd ReturnExit[]))=None.
Proof. vm_compute;reflexivity. Qed.
Example original_positive_zero_accepted:
 root_half_dot_zerob[FloatingInstruction 5(FloatConstant Binary32 0)[]]5=true.
Proof. vm_compute;reflexivity. Qed.
Example original_negative_zero_does_not_replace_positive_zero:
 root_half_dot_zerob[FloatingInstruction 5(FloatConstant Binary32 2147483648)[]]5=false.
Proof. vm_compute;reflexivity. Qed.
Example original_half_zero_does_not_replace_fp32_zero:
 root_half_dot_zerob[FloatingInstruction 5(FloatConstant Binary16 0)[]]5=false.
Proof. vm_compute;reflexivity. Qed.
Example original_zero_wrong_ssa_id_refused:
 root_half_dot_zerob[FloatingInstruction 6(FloatConstant Binary32 0)[]]5=false.
Proof. vm_compute;reflexivity. Qed.
Example original_origin_uses_admission_bounds:
 derive_original_index_origin[(1%nat,AdmissionIndex 0 257)][]1=Some(OriginalAdmittedIndex 0 257).
Proof. vm_compute;reflexivity. Qed.
Example original_origin_unranged_scalar_is_not_a_control_range:
 derive_original_index_origin[(1%nat,AdmissionScalar Index)][]1=None.
Proof. vm_compute;reflexivity. Qed.
Example original_output_position_follows_actual_parameter_identity:
 derive_original_output_parameter 8[(99%nat,ScalarType Index);(8%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 16))]=Some(1%nat,16).
Proof. vm_compute;reflexivity. Qed.
Example original_wrong_output_format_refused:
 derive_original_output_parameter 8[(8%nat,FloatingMemrefType Binary32(rank_one_constraints Store32 16))]=None.
Proof. vm_compute;reflexivity. Qed.
Example original_output_view_missing_refused:
 derive_original_output_parameter 8[(99%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 16))]=None.
Proof. vm_compute;reflexivity. Qed.
