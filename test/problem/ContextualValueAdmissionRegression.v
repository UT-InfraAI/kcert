(** Shared launch admission and residual evidence for typed scalar folds.
    These examples instantiate one checker for max selection and integer or
    FP32 addition. They supply no kernel-specific production theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute FloatingConversions FloatingTransportTotality ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree contextual.ContextualValueControlAdmission contextual.ContextualValueSourceAdmission admission.ValueRegionAdmission admission.AdmissionCertificate readonly.ReadonlyRegion readonly.ReadonlyValueRegion.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition fold_test_xyz x : dimensions := {|dim_x:=x;dim_y:=1;dim_z:=1|}.
Definition fold_test_launch grid block : launch_shape := {|launch_grid:=fold_test_xyz grid;launch_block:=fold_test_xyz block|}.
Definition fold_test_identity id kind := GpuIdentityInstruction id
  {|identity_kind:=kind;identity_axis:=AxisX;identity_operands:=[];identity_result:=Index;identity_properties:=[]|} [].
Definition fold_test_constant id value := ScalarInstruction id
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition fold_test_index id opcode operands := ScalarInstruction id
  {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;
    scalar_properties:=[OverflowFlags false false]|} operands.
Definition fold_test_scalar_add := ScalarInstruction 29
  {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}
  [20%nat;25%nat].
Definition fold_test_fp_add := FloatingInstruction 29 (FloatBinary Binary32 NearestEven ComputeAdd) [20%nat;25%nat].
Definition fold_test_max :=
  [FloatingInstruction 26 (FloatCompare Binary32 FloatOrderedLessEqual) [20%nat;20%nat];
   FloatingInstruction 27 (FloatCompare Binary32 FloatOrderedLessEqual) [25%nat;20%nat];
   FloatingInstruction 28 (FloatSelect Binary32) [27%nat;20%nat;25%nat];
   FloatingInstruction 29 (FloatSelect Binary32) [26%nat;28%nat;20%nat]].
Definition fold_test_prefix rows columns :=
  [fold_test_constant 3 0;fold_test_constant 4 1;fold_test_constant 5 rows;fold_test_constant 6 columns;
   fold_test_constant 7 (rows*columns);fold_test_identity 8 GpuBlockId;fold_test_identity 9 GpuGridDim;
   fold_test_identity 10 GpuThreadId;fold_test_identity 11 GpuBlockDim].
Definition fold_test_body operations yielded := fold_right RegionDo (RegionEnd YieldExit yielded)
  ([fold_test_index 22 Mul [18%nat;6%nat];fold_test_index 23 Add [13%nat;22%nat];
    fold_test_index 24 Add [23%nat;15%nat];LoadInstruction 25 0 [24%nat]]++operations).
Definition fold_test_program rows columns ty body := fold_right RegionDo
  (RegionDo (ForInstruction 8 2 9 12 [] [] [] []
    (RegionDo (fold_test_index 13 Mul [12%nat;7%nat])
      (RegionDo (fold_test_index 14 Mul [12%nat;6%nat])
        (RegionDo (ForInstruction 10 6 11 15 [] [] [] []
          (RegionDo (fold_test_index 16 Add [13%nat;15%nat])
            (RegionDo (LoadInstruction 17 0 [16%nat])
              (RegionDo (ForInstruction 4 5 4 18 [20%nat] [17%nat] [21%nat] [ty] body)
                (RegionDo (fold_test_index 30 Add [14%nat;15%nat])
                  (RegionDo (StoreInstruction 1 21 [30%nat]) (RegionEnd YieldExit []))))))) (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit [])) (fold_test_prefix rows columns).
Definition fold_test_facts (floating:bool) batches rows columns : admission_facts :=
  [(0%nat,if floating then AdmissionFloatingView Binary32 (batches*rows*columns) true false
    else AdmissionView Store32 (batches*rows*columns) true false);
   (1%nat,if floating then AdmissionFloatingView Binary32 (batches*columns) false true
    else AdmissionView Store32 (batches*columns) false true);
   (2%nat,AdmissionIndex 0 (batches+1))].
Definition fold_test_accepts shape facts region := match certify_contextual_mapped_value_tree Index64 shape ReturnExit facts [] region with
  | Some _=>true | None=>false end.
Definition fold_test_max_program rows columns := fold_test_program rows columns (FloatingType Binary32)
  (fold_test_body fold_test_max [29%nat]).
Definition fold_test_sum_program (floating:bool) := fold_test_program 4 4
  (if floating then FloatingType Binary32 else ScalarType (Integer W32))
  (fold_test_body [if floating then fold_test_fp_add else fold_test_scalar_add] [29%nat]).
Example mapped_max_fold_is_admitted :
  fold_test_accepts (fold_test_launch 2 2) (fold_test_facts true 2 4 4) (fold_test_max_program 4 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example repeated_outputs_are_admitted :
  fold_test_accepts (fold_test_launch 1 2) (fold_test_facts true 2 4 4) (fold_test_max_program 4 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example inactive_columns_are_admitted :
  fold_test_accepts (fold_test_launch 2 8) (fold_test_facts true 2 4 4) (fold_test_max_program 4 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example realistic_launch_has_a_symbolic_certificate :
  fold_test_accepts (fold_test_launch 108 256) (fold_test_facts true 2 4 4) (fold_test_max_program 4 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example full_kernelbench_shape_has_a_symbolic_certificate :
  fold_test_accepts (fold_test_launch 128 256) (fold_test_facts true 128 4096 4095) (fold_test_max_program 4096 4095)=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_fold_uses_the_same_checker :
  fold_test_accepts (fold_test_launch 2 2) (fold_test_facts false 2 4 4) (fold_test_sum_program false)=true.
Proof. vm_compute;reflexivity. Qed.
Example ordered_fp32_sum_uses_the_same_checker :
  fold_test_accepts (fold_test_launch 2 2) (fold_test_facts true 2 4 4) (fold_test_sum_program true)=true.
Proof. vm_compute;reflexivity. Qed.
Example empty_max_fold_returns_its_first_load :
  fold_test_accepts (fold_test_launch 2 2) (fold_test_facts true 2 1 4) (fold_test_max_program 1 4)=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_fold_yield_type_is_rejected :
  fold_test_accepts (fold_test_launch 2 2) (fold_test_facts true 2 4 4)
    (fold_test_program 4 4 (FloatingType Binary32) (fold_test_body fold_test_max [26%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_fold_yield_is_rejected :
  fold_test_accepts (fold_test_launch 2 2) (fold_test_facts true 2 4 4)
    (fold_test_program 4 4 (FloatingType Binary32) (fold_test_body fold_test_max []))=false.
Proof. vm_compute;reflexivity. Qed.
Example too_small_input_view_is_rejected :
  fold_test_accepts (fold_test_launch 2 2)
    [(0%nat,AdmissionFloatingView Binary32 31 true false);(1%nat,AdmissionFloatingView Binary32 8 false true);
     (2%nat,AdmissionIndex 0 3)] (fold_test_max_program 4 4)=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_batch_bound_is_rejected :
  fold_test_accepts (fold_test_launch 2 2) (firstn 2 (fold_test_facts true 2 4 4)) (fold_test_max_program 4 4)=false.
Proof. vm_compute;reflexivity. Qed.
Example undefined_carried_representation_is_excluded :
  ~ defined_runtime_value Index64 (ScalarType (Integer W32)) (ScalarBinding (Poison (Integer W32))).
Proof. cbn [defined_runtime_value];tauto. Qed.

Definition fold_test_empty_facts : admission_facts :=
  [(0%nat,AdmissionIndex 1 2);(1%nat,AdmissionIndex 1 2);(2%nat,AdmissionIndex 1 2);(3%nat,AdmissionScalar (Integer W32))].
Definition fold_test_dead_body := RegionDo (UnsupportedInstruction "unreachable") (RegionEnd YieldExit []).
Definition fold_test_empty_program := RegionDo (ForInstruction 0 1 2 10 [11%nat] [3%nat] [12%nat]
  [ScalarType (Integer W32)] fold_test_dead_body) (RegionEnd ReturnExit []).
Example statically_empty_body_requires_no_execution_certificate :
  fold_test_accepts (fold_test_launch 1 1) fold_test_empty_facts fold_test_empty_program=true.
Proof. vm_compute;reflexivity. Qed.

Definition fold_test_carry_facts : admission_facts :=
  [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 4 5);(2%nat,AdmissionIndex 1 2);
   (3%nat,AdmissionFloating Binary32);(4%nat,AdmissionScalar (Integer W32))].
Definition fold_test_mixed_body := RegionDo (ForInstruction 0 1 2 20 [21%nat] [12%nat] [22%nat]
  [ScalarType (Integer W32)] (RegionEnd YieldExit [21%nat])) (RegionEnd YieldExit [11%nat;22%nat]).
Definition fold_test_mixed_program arguments results body := RegionDo
  (ForInstruction 0 1 2 10 arguments [3%nat;4%nat] results
    [FloatingType Binary32;ScalarType (Integer W32)] body) (RegionEnd ReturnExit []).
Example nested_mixed_carries_have_residual_certificates :
  fold_test_accepts (fold_test_launch 2 2) fold_test_carry_facts
    (fold_test_mixed_program [11%nat;12%nat] [13%nat;14%nat] fold_test_mixed_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_carried_arguments_are_rejected :
  fold_test_accepts (fold_test_launch 2 2) fold_test_carry_facts
    (fold_test_mixed_program [11%nat;11%nat] [13%nat;14%nat] (RegionEnd YieldExit [11%nat;11%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example existing_parent_result_is_rejected :
  fold_test_accepts (fold_test_launch 2 2) fold_test_carry_facts
    (fold_test_mixed_program [11%nat;12%nat] [3%nat;14%nat] (RegionEnd YieldExit [11%nat;12%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example max_fold_has_a_readonly_effect : readonly_regionb (fold_test_body fold_test_max [29%nat])=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_fold_has_a_readonly_effect : readonly_regionb (fold_test_body [fold_test_scalar_add] [29%nat])=true.
Proof. vm_compute;reflexivity. Qed.
Example nested_fold_has_a_readonly_effect : readonly_regionb fold_test_mixed_body=true.
Proof. vm_compute;reflexivity. Qed.
Example whole_output_program_has_a_write_effect : readonly_regionb (fold_test_max_program 4 4)=false.
Proof. vm_compute;reflexivity. Qed.
Example store_inside_a_fold_is_excluded_from_readonly_effects :
  readonly_regionb (RegionDo (StoreInstruction 1 20 [18%nat]) (RegionEnd YieldExit [20%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example hidden_store_inside_a_nested_fold_is_excluded :
  readonly_regionb (RegionDo (ForInstruction 0 1 2 10 [11%nat] [3%nat] [12%nat] [ScalarType (Integer W32)]
    (RegionDo (StoreInstruction 1 11 [10%nat]) (RegionEnd YieldExit [11%nat]))) (RegionEnd YieldExit [12%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Definition fold_test_readonly_accepts facts types region := match certify_readonly_value_region Index64
  (launch_context_scope (fold_test_launch 2 2)) (certify_contextual_launch_instruction Index64 (fold_test_launch 2 2))
  YieldExit facts types region with Some _=>true | None=>false end.
Example typed_readonly_fold_combines_completion_and_memory_effects :
  fold_test_readonly_accepts fold_test_carry_facts [ScalarType (Integer W32)]
    (RegionDo (ForInstruction 0 1 2 10 [11%nat] [4%nat] [12%nat] [ScalarType (Integer W32)]
      (RegionEnd YieldExit [11%nat])) (RegionEnd YieldExit [12%nat]))=true.
Proof. vm_compute;reflexivity. Qed.
Example readonly_shape_alone_does_not_admit_an_unbound_result :
  fold_test_readonly_accepts fold_test_carry_facts [ScalarType (Integer W32)] (RegionEnd YieldExit [99%nat])=false.
Proof. vm_compute;reflexivity. Qed.

Print Assumptions contextual_typed_bounded_loop.
Print Assumptions contextual_empty_typed_loop.
Print Assumptions contextual_value_tree_admission.
Print Assumptions contextual_value_enter_loop_admitted.
Print Assumptions contextual_value_control_step.
Print Assumptions contextual_value_control_step_preserves.
Print Assumptions contextual_value_control_total.
Print Assumptions contextual_value_source_participant_complete.
