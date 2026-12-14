(** Source-position and saved-frame regressions for generic affine indices. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments execution.IterationFootprints mapping.NestedOwnership memory.IndexProvenance mapping.NestedIndexOwnership affine.AffineAccessFootprints collective.CollectiveControlInvariant collective.NestedCollectiveIndices mapping.RectangularAccessPlan mapping.NestedAccessEvents mapping.NestedElementIndependence execution.IterationIndependence.
Import ListNotations.
Open Scope Z_scope.
Definition provenance_ids := {|nested_row_lower:=0; nested_row_upper:=1; nested_row_step:=2; nested_row_induction:=8;
  nested_column_lower:=3; nested_column_upper:=4; nested_column_step:=5; nested_column_induction:=9|}.
Definition provenance_constant id bits := ScalarInstruction id
  {|scalar_instruction:=Constant bits;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition provenance_binary id opcode operands := ScalarInstruction id
  {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;
    scalar_properties:=[OverflowFlags false false]|} operands.
Definition provenance_prefix := [provenance_constant 0 0;provenance_constant 1 5;provenance_constant 2 2;
  provenance_constant 3 1;provenance_constant 4 8;provenance_constant 5 3].
Definition provenance_setup := [provenance_binary 10 Mul [8%nat;4%nat]].
Definition provenance_body := RegionDo (provenance_binary 11 Add [10%nat;9%nat]) (RegionEnd YieldExit []).
Definition provenance_row_facts := nested_row_affine provenance_ids provenance_prefix provenance_setup.
Definition provenance_element_facts := affine_prefix_facts
  (nested_column_seed provenance_ids provenance_prefix provenance_setup) [provenance_binary 11 Add [10%nat;9%nat]].
Definition provenance_linear := {|affine_row:=8;affine_column:=1;affine_constant:=0|}.
Example source_multiplication_and_addition_derive_the_row_major_index :
  affine_lookup provenance_element_facts 11=Some provenance_linear.
Proof. vm_compute;reflexivity. Qed.
Example exchanged_multiplication_operands_keep_the_same_index :
  affine_lookup (affine_prefix_facts (nested_row_seed provenance_ids provenance_prefix)
    [provenance_binary 10 Mul [4%nat;8%nat]]) 10=Some {|affine_row:=8;affine_column:=0;affine_constant:=0|}.
Proof. vm_compute;reflexivity. Qed.
Example exchanged_addition_operands_keep_the_same_index :
  affine_lookup (affine_prefix_facts (nested_column_seed provenance_ids provenance_prefix provenance_setup)
    [provenance_binary 11 Add [9%nat;10%nat]]) 11=Some provenance_linear.
Proof. vm_compute;reflexivity. Qed.
Example row_setup_can_be_reused_at_each_column : affine_column_freeb provenance_row_facts=true.
Proof. vm_compute;reflexivity. Qed.
Example multiplication_of_two_loop_coordinates_has_no_affine_fact :
  affine_lookup (affine_prefix_facts (nested_column_seed provenance_ids provenance_prefix provenance_setup)
    [provenance_binary 11 Mul [8%nat;9%nat]]) 11=None.
Proof. vm_compute;reflexivity. Qed.
Example division_has_no_affine_fact :
  affine_lookup (affine_prefix_facts (nested_column_seed provenance_ids provenance_prefix provenance_setup)
    [provenance_binary 11 DivU [10%nat;9%nat]]) 11=None.
Proof. vm_compute;reflexivity. Qed.

Definition provenance_parameters := [(20%nat,MemrefType (rank_one_constraints Store32 40));
  (21%nat,MemrefType (rank_one_constraints Store32 5));(22%nat,MemrefType (rank_one_constraints Store32 40))].
Definition provenance_fp_parameters := [(20%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 40));
  (21%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 5));(22%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 40))].
Definition provenance_access_region arithmetic := RegionDo (provenance_binary 11 Add [10%nat;9%nat])
  (RegionDo (LoadInstruction 12 20 [11%nat])
    (RegionDo arithmetic (RegionDo (StoreInstruction 22 13 [11%nat]) (RegionEnd YieldExit [])))).
Definition provenance_fp_arithmetic := FloatingInstruction 13 (FloatBinary Binary32 NearestEven ComputeMultiply) [12%nat;14%nat].
Definition provenance_int_arithmetic := ScalarInstruction 13
  {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}
  [12%nat;14%nat].
Definition provenance_access_summary parameters arithmetic := match region_affine_footprints parameters
  (nested_column_seed provenance_ids provenance_prefix provenance_setup) (provenance_access_region arithmetic) with
  | Some footprints=>Some (map (fun footprint=>(affine_access_expression footprint,
      iteration_argument (affine_access_slot footprint),iteration_mode (affine_access_slot footprint))) footprints)
  | None=>None end.
Example fp32_body_uses_the_same_source_derived_access_certificates :
  provenance_access_summary provenance_fp_parameters provenance_fp_arithmetic=Some [(provenance_linear,0%nat,ReadAccess);(provenance_linear,2%nat,WriteAccess)].
Proof. vm_compute;reflexivity. Qed.
Example integer_body_uses_the_same_source_derived_access_certificates :
  provenance_access_summary provenance_parameters provenance_int_arithmetic=Some [(provenance_linear,0%nat,ReadAccess);(provenance_linear,2%nat,WriteAccess)].
Proof. vm_compute;reflexivity. Qed.
Example an_index_defined_after_the_load_is_rejected :
  region_affine_footprints provenance_parameters (nested_column_seed provenance_ids provenance_prefix provenance_setup)
    (RegionDo (LoadInstruction 12 20 [11%nat]) provenance_body)=None.
Proof. vm_compute;reflexivity. Qed.
Example an_unknown_index_is_rejected :
  region_affine_footprints provenance_parameters provenance_element_facts
    (RegionDo (LoadInstruction 12 20 [100%nat]) (RegionEnd YieldExit []))=None.
Proof. vm_compute;reflexivity. Qed.
Example a_nonaffine_address_is_rejected :
  region_affine_footprints provenance_parameters (nested_column_seed provenance_ids provenance_prefix provenance_setup)
    (RegionDo (provenance_binary 11 Mul [8%nat;9%nat])
      (RegionDo (StoreInstruction 22 13 [11%nat]) (RegionEnd YieldExit [])))=None.
Proof. vm_compute;reflexivity. Qed.
Example multidimensional_index_lists_are_rejected :
  region_affine_footprints provenance_parameters provenance_element_facts
    (RegionDo (LoadInstruction 12 20 [8%nat;9%nat]) (RegionEnd YieldExit []))=None.
Proof. vm_compute;reflexivity. Qed.
Example the_pitch_comes_from_the_actual_source_constant :
  affine_lookup (affine_prefix_facts (nested_row_seed provenance_ids
    [provenance_constant 4 1]) [provenance_binary 10 Mul [8%nat;4%nat]]) 10=Some affine_row_index.
Proof. vm_compute;reflexivity. Qed.
Example index_normalization_can_wrap_a_large_affine_address :
  make_bits Index32 Index (affine_value provenance_linear 536870912 0)=Bits Index 0.
Proof. vm_compute;reflexivity. Qed.
Example rectangular_bounds_supply_exact_unwrapped_bindings : forall env row column,
  affine_environment_models Index64 row column provenance_element_facts env ->
  0<=row<5 -> 0<=column<8 ->
  env 11%nat=Some (ScalarBinding (Bits Index (8*row+column))).
Proof.
  intros env row column Hmodels Hrow Hcolumn.
  replace (8*row+column) with (affine_value provenance_linear row column) by
    (unfold affine_value,provenance_linear;cbn [affine_row affine_column affine_constant];ring).
  eapply affine_fact_exact_index;[exact Hmodels|exact source_multiplication_and_addition_derive_the_row_major_index|].
  change (0<=8*row+1*column+0<18446744073709551616);nia.
Qed.
Definition provenance_initial : runtime_environment := fun _=>None.
Definition provenance_memory : byte_memory := fun _=>None.
Example the_actual_nested_machine_execution_has_the_derived_index_invariant : forall cfg steps control final,
  run_thread_steps steps Index64 cfg (LogicalContext {|context_block:=0;context_thread:=0|})
    (initial_thread_control (nested_top_region provenance_ids provenance_prefix provenance_setup provenance_body) provenance_initial)
    provenance_memory=Returned (control,final) ->
  nested_index_owned Index64 (LogicalContext {|context_block:=0;context_thread:=0|}) provenance_ids
    provenance_prefix provenance_initial provenance_setup provenance_body control.
Proof.
  intros cfg steps control final E;eapply (nested_index_execution_preserves Index64 cfg
    (LogicalContext {|context_block:=0;context_thread:=0|}) provenance_ids provenance_prefix provenance_initial provenance_setup provenance_body
    (initial_thread_control (nested_top_region provenance_ids provenance_prefix provenance_setup provenance_body) provenance_initial)
    provenance_memory control final).
  - reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - exact row_setup_can_be_reused_at_each_column.
  - change (nested_index_owned Index64 (LogicalContext {|context_block:=0;context_thread:=0|}) provenance_ids
      provenance_prefix provenance_initial provenance_setup provenance_body
      (ThreadRunning ReturnExit [] (nested_top_region provenance_ids provenance_prefix provenance_setup provenance_body) provenance_initial FinishThread)).
    eapply (NestedIndexPrefix _ _ _ _ _ _ _ [] provenance_prefix provenance_initial);reflexivity.
  - eapply run_thread_steps_execution;exact E.
Qed.
Definition provenance_plan parameters arithmetic := check_rectangular_access_plan Index64 parameters provenance_ids
  provenance_prefix provenance_setup (provenance_access_region arithmetic).
Example fp32_rectangular_plan_is_derived_from_the_source :
  match provenance_plan provenance_fp_parameters provenance_fp_arithmetic with Some plan=>rectangular_plan_pitch plan=8 | None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example integer_rectangular_plan_is_derived_from_the_source :
  match provenance_plan provenance_parameters provenance_int_arithmetic with Some plan=>rectangular_plan_pitch plan=8 | None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example a_pitch_mismatched_with_the_inner_loop_bound_is_rejected :
  check_rectangular_access_plan Index64 provenance_fp_parameters provenance_ids
    (provenance_prefix++[provenance_constant 6 1]) [provenance_binary 10 Mul [8%nat;6%nat]]
    (provenance_access_region provenance_fp_arithmetic)=None.
Proof. vm_compute;reflexivity. Qed.
Example a_store_in_row_setup_is_rejected :
  check_rectangular_access_plan Index64 provenance_parameters provenance_ids provenance_prefix
    (provenance_setup++[StoreInstruction 21 13 [8%nat]]) (provenance_access_region provenance_int_arithmetic)=None.
Proof. vm_compute;reflexivity. Qed.
Example a_zero_inner_bound_has_no_rectangular_plan :
  check_rectangular_access_plan Index64 provenance_parameters provenance_ids [provenance_constant 4 0]
    provenance_setup (provenance_access_region provenance_int_arithmetic)=None.
Proof. vm_compute;reflexivity. Qed.
Example a_row_setup_read_can_share_the_generic_plan :
  match check_rectangular_access_plan Index64 provenance_parameters provenance_ids provenance_prefix
    (LoadInstruction 14 21 [8%nat]::provenance_setup) (provenance_access_region provenance_int_arithmetic) with
  | Some plan=>length (rectangular_plan_row_accesses plan)=1%nat /\ rectangular_plan_pitch plan=8
  | None=>False end.
Proof. vm_compute;auto. Qed.
Print Assumptions checked_rectangular_access_plan.
Print Assumptions rectangular_plan_inner_upper_binding.

Print Assumptions derive_affine_scalar_value.
Print Assumptions affine_instruction_facts_sound.
Print Assumptions affine_prefix_facts_sound.
Print Assumptions affine_pure_prefix_facts_sound.
Print Assumptions affine_fact_exact_index.
Print Assumptions nested_index_step_preserves.
Print Assumptions nested_index_execution_preserves.
Print Assumptions instruction_affine_event.
Print Assumptions region_affine_event_at_prefix.
Print Assumptions the_actual_nested_machine_execution_has_the_derived_index_invariant.

Print Assumptions collective_control_invariant_step.
Print Assumptions collective_control_invariant_reachable.
Print Assumptions nested_collective_indices_step.
Print Assumptions nested_collective_indices_reachable.

Definition provenance_arithmetic_plan : rectangular_access_plan := {|rectangular_plan_pitch:=8;
  rectangular_plan_row_accesses:=[];rectangular_plan_element_accesses:=[]|}.
Example every_actual_inner_frame_caches_the_checked_source_pitch : forall cfg steps suffix env inner outer final,
  run_thread_steps steps Index64 cfg (LogicalContext {|context_block:=0;context_thread:=0|})
    (initial_thread_control (nested_top_region provenance_ids provenance_prefix provenance_setup provenance_body) provenance_initial)
    provenance_memory=Returned (ThreadRunning YieldExit [] suffix env (ResumeLoop inner (ResumeLoop outer FinishThread)),final) ->
  loop_upper inner=8.
Proof.
  intros cfg steps suffix env inner outer final E.
  change (loop_upper inner=rectangular_plan_pitch provenance_arithmetic_plan).
  eapply rectangular_plan_cached_inner_bound with (iw:=Index64)
    (context:=LogicalContext {|context_block:=0;context_thread:=0|}) (parameters:=[]) (ids:=provenance_ids) (prefix:=provenance_prefix)
    (initial:=provenance_initial) (setup:=provenance_setup) (body:=provenance_body).
  - vm_compute;reflexivity.
  - eapply the_actual_nested_machine_execution_has_the_derived_index_invariant;exact E.
Qed.
Example a_source_row_bound_supplies_nonwrapping_capacity : rectangular_index_capacity_check Index64
  [(1%nat,AdmissionIndex 0 6)] 1 provenance_arithmetic_plan=true.
Proof. vm_compute;reflexivity. Qed.
Example the_signed_index_boundary_is_checked : rectangular_index_capacity_check Index32
  [(1%nat,AdmissionIndex 0 268435457)] 1 provenance_arithmetic_plan=true.
Proof. vm_compute;reflexivity. Qed.
Example a_row_bound_that_can_wrap_is_rejected : rectangular_index_capacity_check Index32
  [(1%nat,AdmissionIndex 0 268435458)] 1 provenance_arithmetic_plan=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_row_bounds_do_not_supply_capacity : rectangular_index_capacity_check Index64
  [(1%nat,AdmissionScalar Index)] 1 provenance_arithmetic_plan=false.
Proof. vm_compute;reflexivity. Qed.
Definition provenance_pair_schema separations : input_contract_schema := {|contract_scalars:=[];contract_buffers:=[];
  contract_separations:=separations|}.
Definition provenance_element_pairs separations := match provenance_plan provenance_fp_parameters provenance_fp_arithmetic with
  | Some plan=>iteration_footprints_check (provenance_pair_schema separations)
    (map affine_access_slot (rectangular_plan_element_accesses plan)) | None=>false end.
Example checked_caller_separation_permits_the_actual_element_plan : provenance_element_pairs [(0%nat,2%nat)]=true.
Proof. vm_compute;reflexivity. Qed.
Example absent_caller_separation_rejects_the_actual_element_plan : provenance_element_pairs []=false.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions nested_active_owner_coordinates.
Print Assumptions nested_active_element_affine_facts.
Print Assumptions rectangular_plan_cached_inner_bound.
Print Assumptions rectangular_index_capacity_from_source_facts.
Print Assumptions rectangular_active_element_event.
Print Assumptions rectangular_actual_elements_nonconflicting.
