(** Generic admission and mapping grammar for independent output folds. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import Memref LaunchContext.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence mapping.SerialRectangularForm mapping.SerialOutputFoldForm execution.StructuredBodyCorrespondence execution.FoldControlOwnership execution.FoldAccessIndependence execution.StructuredFootprints.
From Kcert.Test.problem Require Import ContextualValueAdmissionRegression StructuredFoldAccessRegression.
Import ListNotations.
Open Scope Z_scope.
Definition output_mapping_serial ty body rows := fold_right RegionDo
  (RegionDo (ForInstruction 3 2 4 12 [] [] [] []
    (RegionDo (fold_test_index 13 Mul [12%nat;7%nat])
      (RegionDo (fold_test_index 14 Mul [12%nat;6%nat])
        (RegionDo (ForInstruction 3 6 4 15 [] [] [] []
          (access_test_output_body ty body)) (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit []))
  [fold_test_constant 3 0;fold_test_constant 4 1;fold_test_constant 5 rows;fold_test_constant 6 4;fold_test_constant 7 (rows*4)].
Definition output_mapping_accepts bound body := match certify_serial_output_fold_form bound body with Some _=>true | None=>false end.
Definition output_mapping_max := access_test_output_body (FloatingType Binary32) (fold_test_body fold_test_max [29%nat]).
Definition output_mapping_sum := access_test_output_body (ScalarType (Integer W32)) (fold_test_body [fold_test_scalar_add] [29%nat]).
Example max_body_is_context_independent_syntax : bounded_structured_regionb 40 output_mapping_max=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_fold_uses_the_same_structured_grammar : bounded_structured_regionb 40 output_mapping_sum=true.
Proof. vm_compute;reflexivity. Qed.
Example typed_fold_has_output_iteration_ownership : output_iteration_regionb output_mapping_max=true.
Proof. vm_compute;reflexivity. Qed.
Example legacy_straight_body_grammar_rejects_fold : bounded_elementwise_regionb 40 output_mapping_max=false.
Proof. vm_compute;reflexivity. Qed.
Example max_source_uses_the_shared_fold_form : output_mapping_accepts 40
  (output_mapping_serial (FloatingType Binary32) (fold_test_body fold_test_max [29%nat]) 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example sum_source_uses_the_shared_fold_form : output_mapping_accepts 40
  (output_mapping_serial (ScalarType (Integer W32)) (fold_test_body [fold_test_scalar_add] [29%nat]) 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example ordered_fp_sum_uses_the_shared_fold_form : output_mapping_accepts 40
  (output_mapping_serial (FloatingType Binary32) (fold_test_body [fold_test_fp_add] [29%nat]) 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example empty_row_fold_uses_the_same_form : output_mapping_accepts 40
  (output_mapping_serial (FloatingType Binary32) (fold_test_body fold_test_max [29%nat]) 1)=true.
Proof. vm_compute;reflexivity. Qed.
Example insufficient_fresh_identity_bound_is_rejected : bounded_structured_regionb 29 output_mapping_max=false.
Proof. vm_compute;reflexivity. Qed.
Example gpu_dependent_fold_body_is_rejected : bounded_structured_regionb 40
  (RegionDo (fold_test_identity 39 GpuThreadId) output_mapping_max)=false.
Proof. vm_compute;reflexivity. Qed.
Example writes_inside_the_retained_fold_are_rejected : output_iteration_regionb
  (access_test_output_body (FloatingType Binary32)
    (RegionDo (StoreInstruction 1 20 [15%nat]) (RegionEnd YieldExit [20%nat])))=false.
Proof. vm_compute;reflexivity. Qed.
Example caller_separation_handles_arbitrary_read_offsets : fold_caller_pairs_check
  (access_test_schema [(0%nat,1%nat)]) [access_test_read;access_test_write]=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_read_write_separation_is_rejected : fold_caller_pairs_check
  (access_test_schema []) [access_test_read;access_test_write]=false.
Proof. vm_compute;reflexivity. Qed.
Example aliased_read_only_inputs_are_accepted : fold_caller_pairs_check
  (access_test_schema []) [access_test_read;access_test_read]=true.
Proof. vm_compute;reflexivity. Qed.
Example write_pairs_are_deferred_to_the_affine_owner_check : fold_caller_pairs_check
  (access_test_schema []) [access_test_write;access_test_write]=true.
Proof. vm_compute;reflexivity. Qed.
