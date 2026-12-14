From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingOps FloatingCompute RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import admission.LaunchAdmission staging.DenseDotSourceBody staging.DenseSourceIndices
 staging.DenseOutputSource staging.DenseOutputIndices.
From Kcert.Test.ir Require Import DenseDotSourceBodyRegression.
Import ListNotations.
Open Scope Z_scope.
Definition dense_output_fixture form c_pitch:=
 fold_right RegionDo
  (RegionDo(ForInstruction 40 49 41 30[][][][]
   (fold_right RegionDo
    (RegionDo(ForInstruction 40 27 41 28[][][][]
     (RegionDo(ForInstruction 40 48 41 25[7]%nat[8]%nat[10]%nat[FloatingType Binary32](dense_fixture_body form))
      (RegionDo(ScalarInstruction 32(index_arithmetic_operation IndexSum)[31;28]%nat)
       (RegionDo(StoreInstruction 33 10[32]%nat)(RegionEnd YieldExit[])))))
     (RegionEnd YieldExit[]))
    [ScalarInstruction 24(index_arithmetic_operation IndexProduct)[30;29]%nat;
     ScalarInstruction 31(index_arithmetic_operation IndexProduct)[30;c_pitch]%nat]))
   (RegionEnd ReturnExit[]))
  (dense_fixture_root++[dense_fixture_constant 40 0;dense_fixture_constant 41 1]).
Definition recovered_dense_pitches source:=match derive_dense_output_source source with
 |Some description=>match derive_dense_output_indices description with
  |Some indices=>Some(dense_k_pitch indices,dense_n_pitch indices)|None=>None end
 |None=>None end.
Example dense_output_fma_pitches_from_actual_source:
 recovered_dense_pitches(dense_output_fixture(DenseDotFMA 9 NearestEven)27) =Some(5,3).
Proof. vm_compute;reflexivity. Qed.
Example dense_output_separate_mul_add_pitches_from_actual_source:
 recovered_dense_pitches(dense_output_fixture(DenseDotMulAdd 9 11 NearestEven NearestEven)27)=Some(5,3).
Proof. vm_compute;reflexivity. Qed.
Example dense_output_inconsistent_C_pitch_refuses:
 recovered_dense_pitches(dense_output_fixture(DenseDotFMA 9 NearestEven)29)=None.
Proof. vm_compute;reflexivity. Qed.
Example dense_output_wrong_dot_operand_order_refuses:
 derive_dense_dot_source_body 7
  (RegionDo(LoadInstruction 3 20[21]%nat)(RegionDo(LoadInstruction 4 22[23]%nat)
   (RegionDo(FloatingInstruction 9(FloatFMA Binary32 NearestEven)[7;3;4]%nat)(RegionEnd YieldExit[9]%nat))))=None.
Proof. vm_compute;reflexivity. Qed.
