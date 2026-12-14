From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingCompute FloatingOps StructuredIR.
From Kcert.Analyses Require Import admission.LaunchAdmission memory.IndexProvenance staging.DenseDotSourceBody staging.DenseSourceIndices.
Import ListNotations.
Open Scope Z_scope.
Definition dense_fixture_constant id value:=ScalarInstruction id
 {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[].
Definition dense_fixture_root:=[dense_fixture_constant 29 5;dense_fixture_constant 27 3].
Definition dense_fixture_setup:=[ScalarInstruction 24(index_arithmetic_operation IndexProduct)[30;29]%nat;
 ScalarInstruction 31(index_arithmetic_operation IndexProduct)[30;27]%nat].
Definition dense_fixture_prefix:=[ScalarInstruction 21(index_arithmetic_operation IndexSum)[24;25]%nat;
 ScalarInstruction 26(index_arithmetic_operation IndexProduct)[25;27]%nat;
 ScalarInstruction 23(index_arithmetic_operation IndexSum)[26;28]%nat].
Definition dense_fixture_body form:=fold_right RegionDo
 (RegionDo(LoadInstruction 3 20[21]%nat)(RegionDo(LoadInstruction 4 22[23]%nat)(dense_dot_arithmetic_region 7 3 4 form)))dense_fixture_prefix.
Definition dense_fixture_accepted body:=match derive_dense_dot_source_body 7 body with Some _=>true|None=>false end.
Example dense_fma_source_retained:dense_fixture_accepted(dense_fixture_body(DenseDotFMA 9 NearestEven))=true.
Proof. vm_compute;reflexivity. Qed.
Example dense_muladd_source_retained:dense_fixture_accepted(dense_fixture_body(DenseDotMulAdd 9 11 NearestEven NearestEven))=true.
Proof. vm_compute;reflexivity. Qed.
Example dense_wrong_carry_operand_refuses:dense_fixture_accepted
 (RegionDo(LoadInstruction 3 20[21]%nat)(RegionDo(LoadInstruction 4 22[23]%nat)
  (RegionDo(FloatingInstruction 9(FloatFMA Binary32 NearestEven)[7;3;4]%nat)(RegionEnd YieldExit[9]%nat))))=false.
Proof. vm_compute;reflexivity. Qed.
Example dense_unrelated_load_operand_refuses:dense_fixture_accepted
 (RegionDo(LoadInstruction 3 20[21]%nat)(RegionDo(LoadInstruction 4 22[23]%nat)
  (RegionDo(FloatingInstruction 9(FloatFMA Binary32 NearestEven)[3;5;7]%nat)(RegionEnd YieldExit[9]%nat))))=false.
Proof. vm_compute;reflexivity. Qed.
Definition dense_fixture_a_facts:=affine_prefix_facts[(30%nat,affine_row_index);(25%nat,affine_column_index)]
 (dense_fixture_root++dense_fixture_setup++dense_fixture_prefix).
Definition dense_fixture_b_facts:=affine_prefix_facts[(25%nat,affine_row_index);(28%nat,affine_column_index)]
 (dense_fixture_root++dense_fixture_setup++dense_fixture_prefix).
Definition dense_fixture_c_facts:=affine_prefix_facts[(30%nat,affine_row_index);(28%nat,affine_column_index)]
 (dense_fixture_root++dense_fixture_setup++[ScalarInstruction 32(index_arithmetic_operation IndexSum)[31;28]%nat]).
Definition dense_fixture_roles:={|dense_a_index:=21;dense_b_index:=23;dense_c_index:=32;dense_k_pitch:=5;dense_n_pitch:=3|}.
Example all_three_dense_index_roles_derived:
 dense_source_indices_check dense_fixture_a_facts dense_fixture_b_facts dense_fixture_c_facts dense_fixture_roles=true.
Proof. vm_compute;reflexivity. Qed.
Example mismatched_source_pitch_refuses:
 dense_source_indices_check dense_fixture_a_facts dense_fixture_b_facts dense_fixture_c_facts
 {|dense_a_index:=21;dense_b_index:=23;dense_c_index:=32;dense_k_pitch:=5;dense_n_pitch:=4|}=false.
Proof. vm_compute;reflexivity. Qed.
