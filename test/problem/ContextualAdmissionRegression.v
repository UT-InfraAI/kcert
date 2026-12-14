(** Shared nested mapped admission for FP32 row scaling and integer row addition. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep ThreadCorrespondence AccessEvents SingleThread
  CompactParticipants Interleaving Barrier FixedViews Trace Progress CollectiveRank PhaseSchedule TraceFraming.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualSourceAdmission contextual.ContextualAdmissionTree contextual.ContextualControlAdmission contextual.ContextualCollectiveAdmission base.LaunchInitialization base.CompleteLaunchInitialization mapping.NestedOwnership mapping.NestedIndexOwnership mapping.RectangularAccessPlan execution.ParameterFactFrame publication.NestedCapacity admission.ArgumentAdmission affine.AffineAccessFootprints mapping.NestedAccessEvents mapping.RectangularIndependence collective.NestedCollectiveIndependence execution.IterationIndependence execution.IterationFootprints correspondence.CanonicalParametricIteration correspondence.CanonicalParametricGroup collective.CollectiveGroupExecution base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.IterationFrontier correspondence.CanonicalIterationSchedule readonly.ReadonlySetup collective.CollectiveReadonlySetup correspondence.CanonicalParametricEntry correspondence.SerialLoopEvaluation correspondence.SerialReadonlyLoopEvaluation correspondence.CanonicalGroupedIteration correspondence.CanonicalReadonlyLoop correspondence.CanonicalReadonlyLoopExecution mapping.NestedRowResumption mapping.NestedRowExecution mapping.NestedGroupedExecution mapping.NestedGroupedCompletion mapping.NestedLoopMappingRefinement mapping.NestedGroupedInitialization prefix.PurePrefix prefix.PurePrefixCorrespondence.
Import ListNotations.
Open Scope Z_scope.
Definition admission_xyz x : dimensions := {|dim_x:=x;dim_y:=1;dim_z:=1|}.
Definition admission_launch grid block : launch_shape := {|launch_grid:=admission_xyz grid;launch_block:=admission_xyz block|}.
Definition admission_identity id kind := GpuIdentityInstruction id
  {|identity_kind:=kind;identity_axis:=AxisX;identity_operands:=[];identity_result:=Index;identity_properties:=[]|} [].
Definition admission_constant := ScalarInstruction 4
  {|scalar_instruction:=Constant 4;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition admission_index id opcode operands := ScalarInstruction id
  {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;
    scalar_properties:=[OverflowFlags false false]|} operands.
Definition admission_prefix := [admission_constant;admission_identity 5 GpuBlockId;admission_identity 6 GpuGridDim;
  admission_identity 7 GpuThreadId;admission_identity 8 GpuBlockDim].
Definition admission_inner arithmetic := RegionDo (admission_index 14 Add [12%nat;13%nat])
  (RegionDo (LoadInstruction 15 1 [14%nat])
    (RegionDo arithmetic (RegionDo (StoreInstruction 2 16 [14%nat]) (RegionEnd YieldExit [])))).
Definition admission_nested arithmetic := fold_right RegionDo
  (RegionDo (ForInstruction 5 3 6 10 [] [] [] []
    (RegionDo (LoadInstruction 11 0 [10%nat])
      (RegionDo (admission_index 12 Mul [10%nat;4%nat])
        (RegionDo (ForInstruction 7 4 8 13 [] [] [] [] (admission_inner arithmetic)) (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit [])) admission_prefix.
Definition admission_fp_multiply := FloatingInstruction 16 (FloatBinary Binary32 NearestEven ComputeMultiply) [11%nat;15%nat].
Definition admission_int_add := ScalarInstruction 16
  {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}
  [11%nat;15%nat].
Definition admission_fp_facts : admission_facts := [(0%nat,AdmissionFloatingView Binary32 4 true false);
  (1%nat,AdmissionFloatingView Binary32 16 true false);(2%nat,AdmissionFloatingView Binary32 16 false true);
  (3%nat,AdmissionIndex 0 5)].
Definition admission_int_facts : admission_facts := [(0%nat,AdmissionView Store32 4 true false);
  (1%nat,AdmissionView Store32 16 true false);(2%nat,AdmissionView Store32 16 false true);(3%nat,AdmissionIndex 0 5)].
Definition admission_accepts shape facts region := match certify_contextual_mapped_region Index64 shape ReturnExit facts region with
  | Some _=>true | None=>false end.
Example fp32_row_scaling_has_a_recursive_launch_bound_certificate :
  admission_accepts (admission_launch 2 2) admission_fp_facts (admission_nested admission_fp_multiply)=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_row_addition_uses_the_same_composition :
  admission_accepts (admission_launch 2 2) admission_int_facts (admission_nested admission_int_add)=true.
Proof. vm_compute;reflexivity. Qed.
Example multiple_rows_per_block_are_admitted :
  admission_accepts (admission_launch 1 2) admission_fp_facts (admission_nested admission_fp_multiply)=true.
Proof. vm_compute;reflexivity. Qed.
Example inactive_columns_are_admitted :
  admission_accepts (admission_launch 2 8) admission_fp_facts (admission_nested admission_fp_multiply)=true.
Proof. vm_compute;reflexivity. Qed.
Example matrix_access_exceeding_the_declared_extent_is_rejected :
  admission_accepts (admission_launch 2 2)
    [(0%nat,AdmissionFloatingView Binary32 4 true false);(1%nat,AdmissionFloatingView Binary32 15 true false);
     (2%nat,AdmissionFloatingView Binary32 16 false true);(3%nat,AdmissionIndex 0 5)]
    (admission_nested admission_fp_multiply)=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_input_initialization_is_rejected :
  admission_accepts (admission_launch 2 2)
    [(0%nat,AdmissionFloatingView Binary32 4 false false);(1%nat,AdmissionFloatingView Binary32 16 true false);
     (2%nat,AdmissionFloatingView Binary32 16 false true);(3%nat,AdmissionIndex 0 5)]
    (admission_nested admission_fp_multiply)=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_carried_values_are_rejected : admission_accepts (admission_launch 2 2)
  [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 4 5);(2%nat,AdmissionIndex 1 2)]
  (RegionDo (ForInstruction 0 1 2 10 [11%nat] [0%nat] [12%nat] [ScalarType Index] (RegionEnd YieldExit [11%nat]))
    (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example induction_bindings_do_not_escape_their_loop : admission_accepts (admission_launch 2 2)
  [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 4 5);(2%nat,AdmissionIndex 1 2)]
  (RegionDo (ForInstruction 0 1 2 10 [] [] [] [] (RegionEnd YieldExit []))
    (RegionDo (admission_index 14 Add [10%nat;0%nat]) (RegionEnd ReturnExit [])))=false.
Proof. vm_compute;reflexivity. Qed.

Print Assumptions contextual_bounded_loop.
Print Assumptions certify_contextual_mapped_region.
Print Assumptions contextual_mapped_source_participant_complete.

Definition admission_tree_accepts shape facts region := match certify_contextual_mapped_tree Index64 shape ReturnExit facts region with
  | Some _=>true | None=>false end.
Example fp32_nested_launch_has_structural_residual_evidence :
  admission_tree_accepts (admission_launch 2 2) admission_fp_facts (admission_nested admission_fp_multiply)=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_nested_launch_has_structural_residual_evidence :
  admission_tree_accepts (admission_launch 2 2) admission_int_facts (admission_nested admission_int_add)=true.
Proof. vm_compute;reflexivity. Qed.
Example structural_evidence_supports_multiple_rows_per_block :
  admission_tree_accepts (admission_launch 1 2) admission_fp_facts (admission_nested admission_fp_multiply)=true.
Proof. vm_compute;reflexivity. Qed.
Example structural_evidence_supports_inactive_columns :
  admission_tree_accepts (admission_launch 2 8) admission_fp_facts (admission_nested admission_fp_multiply)=true.
Proof. vm_compute;reflexivity. Qed.
Example structural_evidence_rejects_missing_initialization :
  admission_tree_accepts (admission_launch 2 2)
    [(0%nat,AdmissionFloatingView Binary32 4 false false);(1%nat,AdmissionFloatingView Binary32 16 true false);
     (2%nat,AdmissionFloatingView Binary32 16 false true);(3%nat,AdmissionIndex 0 5)]
    (admission_nested admission_fp_multiply)=false.
Proof. vm_compute;reflexivity. Qed.
Example structural_evidence_rejects_loop_carried_values : admission_tree_accepts (admission_launch 2 2)
  [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 4 5);(2%nat,AdmissionIndex 1 2)]
  (RegionDo (ForInstruction 0 1 2 10 [11%nat] [0%nat] [12%nat] [ScalarType Index] (RegionEnd YieldExit [11%nat]))
    (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions contextual_tree_admission.
Print Assumptions contextual_primitive_step_total.
Print Assumptions certify_contextual_mapped_tree.
Print Assumptions contextual_enter_loop_admitted.
Print Assumptions contextual_control_step.
Print Assumptions contextual_control_total.

(** A concrete collective run exercises stores while peer loop frames remain
    parked. Padding and the unused output tail stay in the oracle. *)
Definition contextual_test_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun _=>4;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition contextual_test_limits : launch_limits := {|launch_index_width:=Index64;
  maximum_grid:=admission_xyz 16;maximum_block:=admission_xyz 16;maximum_block_threads:=16|}.
Definition contextual_test_capabilities : barrier_capabilities := {|block_barrier_supported:=true;
  barrier_workgroup_visibility:=true;barrier_global_visibility:=true|}.
Definition contextual_test_constraints count : memref_constraints := {|constraint_element:=Store32;constraint_space:=GlobalSpace;
  constraint_offset:=Some 0;constraint_extents:=[Some count];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition contextual_test_parameters : list parameter := [(0%nat,MemrefType (contextual_test_constraints 4));
  (1%nat,MemrefType (contextual_test_constraints 16));(2%nat,MemrefType (contextual_test_constraints 16));(3%nat,ScalarType Index)].
Definition contextual_test_buffer argument read write length : buffer_requirement := {|buffer_argument:=argument;buffer_alignment:=4;
  buffer_readable:=read;buffer_writable:=write;buffer_initialized:=
    if read then [{|initialized_start:=ContractViewOffset argument;initialized_length:=ContractConstant length|}] else []|}.
Definition contextual_test_schema : input_contract_schema := {|contract_scalars:=[{|scalar_argument:=3;scalar_lower:=0;scalar_upper:=4|}];
  contract_buffers:=[contextual_test_buffer 0 true false 16;contextual_test_buffer 1 true false 64;
    contextual_test_buffer 2 false true 0];contract_separations:=[(0%nat,2%nat);(1%nat,2%nat)]|}.
Definition contextual_test_view id count : memref_descriptor := {|view_allocation:=id;view_element:=Store32;view_space:=GlobalSpace;
  view_offset:=0;view_extents:=[count];view_strides:=[1]|}.
Definition contextual_test_values rows := [MemrefBinding (contextual_test_view 0 4);MemrefBinding (contextual_test_view 1 16);
  MemrefBinding (contextual_test_view 2 16);ScalarBinding (Bits Index rows)].
Definition contextual_test_allocation base size bias writable : byte_allocation := {|allocation_domain:=GlobalDomain;
  allocation_base:=base;allocation_size:=size;allocation_live:=true;allocation_readable:=true;allocation_writable:=writable;
  allocation_cells:=fun offset=>if (0<=?offset) && (offset<?size) && negb writable
    then Some (if offset mod 4=?0 then offset/4+bias else 0) else None|}.
Definition contextual_test_entry id base size bias writable virtual : allocation_entry := {|entry_identity:=id;
  entry_allocation:=contextual_test_allocation base size bias writable;entry_virtual_base:=virtual|}.
Definition contextual_test_entries := [contextual_test_entry 0 256 32 1 false 4096;
  contextual_test_entry 1 512 80 3 false 8192;contextual_test_entry 2 768 80 0 true 12288].
Definition contextual_test_arguments rows := match attach_arguments contextual_test_parameters (contextual_test_values rows) with
  | Returned arguments=>arguments | _=>[] end.
Definition contextual_test_settings shape : interleaving_settings := {|settings_limits:=contextual_test_limits;
  settings_shape:=shape;settings_memory:=contextual_test_cfg|}.
Definition contextual_test_initial shape rows := initial_launch_state (contextual_test_settings shape) contextual_test_capabilities
  (materialize_participants shape CompleteLaunchParticipants) (admission_nested admission_int_add)
  (argument_environment (contextual_test_arguments rows)) (listed_memory contextual_test_entries).
Definition contextual_test_run shape rows := run_phase_schedule 512
  (contextual_test_initial shape rows).
Definition contextual_test_byte shape rows id offset := match contextual_test_run shape rows with
  | Returned (_, (final,_))=>memory_cell (collective_memory final) id offset | _=>None end.
Definition contextual_test_complete shape rows := match contextual_test_run shape rows with
  | Returned (_, (final,_))=>collective_finishedb final | _=>false end.
Example concrete_caller_contract_is_valid : check_input_contract Index64 contextual_test_cfg
  (map snd contextual_test_parameters) contextual_test_schema (contextual_test_values 3) contextual_test_entries=true.
Proof. vm_compute;reflexivity. Qed.
Example caller_facts_produce_structural_evidence : match certify_contextual_mapped_execution_tree Index64 contextual_test_cfg
  contextual_test_schema contextual_test_parameters (admission_nested admission_int_add) (admission_launch 2 2) with
  | Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example all_nested_participants_finish_after_stores : contextual_test_complete (admission_launch 2 2) 3=true.
Proof. vm_compute;reflexivity. Qed.
Example the_first_element_uses_the_actual_row_and_matrix_values : contextual_test_byte (admission_launch 2 2) 3 2 0=Some 4.
Proof. vm_compute;reflexivity. Qed.
Example an_outer_resume_writes_the_next_owned_row : contextual_test_byte (admission_launch 2 2) 3 2 44=Some 17.
Proof. vm_compute;reflexivity. Qed.
Example inactive_output_rows_remain_uninitialized : contextual_test_byte (admission_launch 2 2) 3 2 48=None.
Proof. vm_compute;reflexivity. Qed.
Example output_allocation_padding_remains_uninitialized : contextual_test_byte (admission_launch 2 2) 4 2 64=None.
Proof. vm_compute;reflexivity. Qed.
Example input_allocation_padding_is_preserved : contextual_test_byte (admission_launch 2 2) 3 1 64=Some 19.
Proof. vm_compute;reflexivity. Qed.
Example inactive_columns_finish_without_accesses : contextual_test_complete (admission_launch 2 8) 3=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_rows_complete_without_output_writes : contextual_test_complete (admission_launch 2 2) 0=true /\
  contextual_test_byte (admission_launch 2 2) 0 2 0=None.
Proof. vm_compute;auto. Qed.
Print Assumptions contextual_control_step_preserves.
Print Assumptions contextual_caller_initial_control_admitted.
Print Assumptions certify_contextual_mapped_execution_tree.
Print Assumptions contextual_collective_step_preserves.
Print Assumptions contextual_collective_reachable.
Print Assumptions contextual_collective_local_safety.
Print Assumptions contextual_collective_progress.
Print Assumptions contextual_collective_complete.
Print Assumptions contextual_caller_launch_admitted.

Example structural_launch_evidence_scales_without_context_enumeration :
  admission_tree_accepts (admission_launch 108 256) admission_fp_facts (admission_nested admission_fp_multiply)=true.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions contextual_complete_caller_launch_admitted.

Definition contextual_test_interleaved_run rows := bind_execution
  (run_trace (concat (repeat (map AdvanceThread (seq 0 4)) 14)) (contextual_test_initial (admission_launch 2 2) rows))
  (fun '(middle,_)=>run_phase_schedule 512 middle).
Example peer_loop_frames_resume_after_other_participant_stores : match contextual_test_interleaved_run 3 with
  | Returned (_, (final,_))=>collective_finishedb final=true /\ memory_cell (collective_memory final) 2 0=Some 4 /\
    memory_cell (collective_memory final) 2 44=Some 17 /\ memory_cell (collective_memory final) 2 48=None
  | _=>False end.
Proof. vm_compute;auto. Qed.

Definition contextual_test_ids : nested_loop_ids := {|nested_row_lower:=5;nested_row_upper:=3;nested_row_step:=6;nested_row_induction:=10;
  nested_column_lower:=7;nested_column_upper:=4;nested_column_step:=8;nested_column_induction:=13|}.
Definition contextual_test_setup := [LoadInstruction 11 0 [10%nat];admission_index 12 Mul [10%nat;4%nat]].
Definition contextual_test_plan := match check_rectangular_access_plan Index64 contextual_test_parameters contextual_test_ids
  admission_prefix contextual_test_setup (admission_inner admission_int_add) with
  | Some plan=>plan | None=>{|rectangular_plan_pitch:=0;rectangular_plan_row_accesses:=[];rectangular_plan_element_accesses:=[]|} end.
Definition contextual_test_caller_facts := match derive_parameter_facts Index64 contextual_test_cfg contextual_test_schema 0
  contextual_test_parameters with Some facts=>facts | None=>[] end.
Example the_capacity_fixture_uses_the_actual_nested_source : nested_top_region contextual_test_ids admission_prefix
  contextual_test_setup (admission_inner admission_int_add)=admission_nested admission_int_add.
Proof. vm_compute;reflexivity. Qed.
Example the_checked_caller_row_range_supplies_capacity : rectangular_index_capacity_check Index64 contextual_test_caller_facts
  (nested_row_upper contextual_test_ids) contextual_test_plan=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_outer_frames_get_capacity_from_every_valid_caller : forall context values entries initial ro rs co cs suffix env inner outer,
  input_contract_valid Index64 contextual_test_cfg (map snd contextual_test_parameters) contextual_test_schema values entries ->
  nested_control_owned Index64 context contextual_test_parameters values contextual_test_ids admission_prefix initial contextual_test_setup
    (admission_inner admission_int_add) ro rs co cs (ThreadRunning YieldExit [] suffix env (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  nested_index_owned Index64 context contextual_test_ids admission_prefix initial contextual_test_setup (admission_inner admission_int_add)
    (ThreadRunning YieldExit [] suffix env (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  loop_upper outer*rectangular_plan_pitch contextual_test_plan<=scalar_modulus Index64 Index.
Proof.
  intros context values entries initial ro rs co cs suffix env inner outer Hi Howned Hindices.
  eapply rectangular_element_capacity_from_caller with (iw:=Index64) (cfg:=contextual_test_cfg) (context:=context)
    (suffix:=suffix) (local:=env) (inner:=inner) (parameters:=contextual_test_parameters)
    (schema:=contextual_test_schema) (values:=values) (entries:=entries) (facts:=contextual_test_caller_facts)
    (ids:=contextual_test_ids) (prefix:=admission_prefix) (initial:=initial) (setup:=contextual_test_setup)
    (body:=admission_inner admission_int_add) (ro:=ro) (rs:=rs) (co:=co) (cs:=cs).
  - exact Hi.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - exact the_checked_caller_row_range_supplies_capacity.
  - exact Howned.
  - exact Hindices.
Qed.
Print Assumptions caller_parameter_facts_frame.
Print Assumptions admission_known_facts_frame.
Print Assumptions nested_index_outer_cache.
Print Assumptions nested_owned_outer_parameters.
Print Assumptions rectangular_cached_outer_capacity.
Print Assumptions rectangular_element_capacity_from_caller.
Print Assumptions actual_outer_frames_get_capacity_from_every_valid_caller.


Definition contextual_schema_with_separations separations : input_contract_schema :=
  {|contract_scalars:=contract_scalars contextual_test_schema;contract_buffers:=contract_buffers contextual_test_schema;
    contract_separations:=separations|}.
Example complete_access_plan_checks_row_reads_and_element_stores :
  rectangular_independence_check contextual_test_schema contextual_test_plan=true.
Proof. vm_compute;reflexivity. Qed.
Example absent_row_output_separation_rejects_the_complete_plan :
  rectangular_independence_check (contextual_schema_with_separations [(1%nat,2%nat)]) contextual_test_plan=false.
Proof. vm_compute;reflexivity. Qed.
Example element_checks_alone_do_not_detect_the_missing_row_separation :
  iteration_footprints_check (contextual_schema_with_separations [(1%nat,2%nat)])
    (map affine_access_slot (rectangular_plan_element_accesses contextual_test_plan))=true.
Proof. vm_compute;reflexivity. Qed.
Example reversed_caller_separation_clauses_also_cover_row_reads :
  rectangular_independence_check (contextual_schema_with_separations [(2%nat,0%nat);(2%nat,1%nat)]) contextual_test_plan=true.
Proof. vm_compute;reflexivity. Qed.
Definition contextual_alias_reader_plan := match check_rectangular_access_plan Index64 contextual_test_parameters contextual_test_ids
  admission_prefix [LoadInstruction 11 1 [10%nat];admission_index 12 Mul [10%nat;4%nat]] (admission_inner admission_int_add) with
  | Some plan=>plan | None=>contextual_test_plan end.
Example row_and_element_readers_can_use_the_same_argument :
  rectangular_independence_check (contextual_schema_with_separations [(1%nat,2%nat)]) contextual_alias_reader_plan=true.
Proof. vm_compute;reflexivity. Qed.
Definition contextual_pair_slot argument mode : iteration_footprint :=
  {|iteration_argument:=argument;iteration_width:=Store32;iteration_extent:=16;iteration_mode:=mode;iteration_indexed:=true|}.
Example readonly_pairs_need_no_caller_separation :
  iteration_separated_pair_check (contextual_schema_with_separations [])
    (contextual_pair_slot 0 ReadAccess) (contextual_pair_slot 0 ReadAccess)=true.
Proof. vm_compute;reflexivity. Qed.
Example a_same_argument_row_read_and_element_write_need_separation :
  iteration_separated_pair_check (contextual_schema_with_separations [])
    (contextual_pair_slot 0 ReadAccess) (contextual_pair_slot 0 WriteAccess)=false.
Proof. vm_compute;reflexivity. Qed.
Definition contextual_row_event block thread :=
  let context:=PhysicalContext contextual_test_limits
    {|context_launch:=admission_launch 2 2;context_block_coordinates:={|dim_x:=block;dim_y:=0;dim_z:=0|};
      context_thread_coordinates:={|dim_x:=thread;dim_y:=0;dim_z:=0|}|} in
  bind_execution (run_thread_steps 6 Index64 contextual_test_cfg context
    (initial_thread_control (admission_nested admission_int_add) (argument_environment (contextual_test_arguments 3)))
    (listed_memory contextual_test_entries)) (fun '(control,memory)=>thread_access Index64 contextual_test_cfg context control memory).
Example the_actual_first_row_read_has_the_source_footprint : match contextual_row_event 0 1 with
  | Returned (Some event)=>event_mode event=ReadAccess /\ event_allocation event=0%nat /\ event_offset event=0
  | _=>False end.
Proof. vm_compute;auto. Qed.
Example the_actual_next_block_read_uses_its_row_index : match contextual_row_event 1 0 with
  | Returned (Some event)=>event_mode event=ReadAccess /\ event_allocation event=0%nat /\ event_offset event=4
  | _=>False end.
Proof. vm_compute;auto. Qed.
Example all_owned_access_controls_get_capacity_from_the_caller : forall context values entries initial ro rs co cs control,
  input_contract_valid Index64 contextual_test_cfg (map snd contextual_test_parameters) contextual_test_schema values entries ->
  nested_control_owned Index64 context contextual_test_parameters values contextual_test_ids admission_prefix initial contextual_test_setup
    (admission_inner admission_int_add) ro rs co cs control ->
  nested_index_owned Index64 context contextual_test_ids admission_prefix initial contextual_test_setup (admission_inner admission_int_add) control ->
  nested_access_capacity Index64 contextual_test_plan control.
Proof.
  intros context values entries initial ro rs co cs control Hi Howned Hindices.
  eapply nested_access_capacity_from_caller with (cfg:=contextual_test_cfg) (schema:=contextual_test_schema)
    (facts:=contextual_test_caller_facts) (parameters:=contextual_test_parameters) (values:=values) (entries:=entries)
    (ids:=contextual_test_ids) (prefix:=admission_prefix) (initial:=initial) (setup:=contextual_test_setup)
    (body:=admission_inner admission_int_add) (context:=context) (ro:=ro) (rs:=rs) (co:=co) (cs:=cs);
    [exact Hi| | |exact the_checked_caller_row_range_supplies_capacity|exact Howned|exact Hindices].
  all:vm_compute;reflexivity.
Qed.
Print Assumptions rectangular_row_capacity_from_caller.
Print Assumptions list_affine_event_at_prefix.
Print Assumptions nested_active_row_owner_coordinate.
Print Assumptions nested_active_row_affine_facts.
Print Assumptions rectangular_active_row_event.
Print Assumptions rectangular_actual_event_origin.
Print Assumptions iteration_separated_pair_check_sound.
Print Assumptions rectangular_row_element_pairs_check_sound.
Print Assumptions rectangular_actual_accesses_nonconflicting.
Print Assumptions nested_access_capacity_from_caller.
Print Assumptions nested_collective_frontier.
Print Assumptions all_owned_access_controls_get_capacity_from_the_caller.

Print Assumptions initialized_extension_headers.
Print Assumptions nested_collective_operational_certificate.

Print Assumptions nested_collective_phase_order.
Print Assumptions nested_collective_phase_certificate.


(** Generated indices are fresh above the source identity bound. *)
Definition canonical_test_ids : nested_loop_ids := {|nested_row_lower:=100;nested_row_upper:=3;nested_row_step:=101;nested_row_induction:=10;
  nested_column_lower:=102;nested_column_upper:=4;nested_column_step:=103;nested_column_induction:=13|}.
Definition canonical_test_prefix := [admission_constant;admission_identity 100 GpuBlockId;admission_identity 101 GpuGridDim;
  admission_identity 102 GpuThreadId;admission_identity 103 GpuBlockDim].
Definition canonical_test_source := nested_top_region canonical_test_ids canonical_test_prefix contextual_test_setup (admission_inner admission_int_add).
Definition canonical_test_context block thread : launch_context := {|context_launch:=admission_launch 2 2;
  context_block_coordinates:={|dim_x:=block;dim_y:=0;dim_z:=0|};context_thread_coordinates:={|dim_x:=thread;dim_y:=0;dim_z:=0|}|}.
Definition canonical_test_steps count context := run_thread_steps count Index64 contextual_test_cfg
  (PhysicalContext contextual_test_limits context) (initial_thread_control canonical_test_source
    (argument_environment (contextual_test_arguments 3))) (listed_memory contextual_test_entries).
Definition canonical_test_control context := match canonical_test_steps 9 context with
  | Returned (control,_)=>control | _=>ThreadFinished end.
Definition canonical_test_parent context := match canonical_test_steps 8 context with
  | Returned (ThreadRunning _ _ _ env _,_)=>env | _=>fun _=>None end.
Definition canonical_test_rest context := match canonical_test_steps 8 context with
  | Returned (ThreadRunning _ _ _ _ rest,_)=>rest | _=>FinishThread end.
Definition canonical_test_following (_:launch_context) := RegionEnd YieldExit [].
Definition canonical_test_owner context := dim_x (context_thread_coordinates context).
Definition canonical_test_first := canonical_test_parent (canonical_test_context 1 0).
Definition canonical_test_thread block column := single_thread (canonical_test_context block column)
  (canonical_test_control (canonical_test_context block column)).
Definition canonical_test_threads := [canonical_test_thread 0 0;canonical_test_thread 0 1;canonical_test_thread 1 0;canonical_test_thread 1 1].
Definition canonical_test_initial := initial_launch_state (contextual_test_settings (admission_launch 2 2)) contextual_test_capabilities
  (materialize_participants (admission_launch 2 2) CompleteLaunchParticipants) canonical_test_source
  (argument_environment (contextual_test_arguments 3)) (listed_memory contextual_test_entries).
Definition canonical_test_full := with_collective canonical_test_initial canonical_test_threads (listed_memory contextual_test_entries) [].
Definition canonical_test_group := with_collective canonical_test_full [canonical_test_thread 1 0;canonical_test_thread 1 1]
  (listed_memory contextual_test_entries) [].
Definition canonical_test_reference_body := loop_region_body Index64 (iteration_parent canonical_test_first) 13 [] []
  (admission_inner admission_int_add) (eval_region_in_context 64 Index64 contextual_test_cfg (LogicalContext {|context_block:=0;context_thread:=0|})).
Definition canonical_test_reference_run := run_runtime_for 5 Index64 [] canonical_test_reference_body 0 4 1 [] (listed_memory contextual_test_entries).
Definition canonical_test_reference_memory := match canonical_test_reference_run with Returned (_,memory)=>memory | _=>listed_memory contextual_test_entries end.
Example the_canonical_group_starts_after_actual_setup_steps : match run_trace
  (concat (map (fun index=>repeat (AdvanceThread index) 9) (seq 0 4))) canonical_test_initial with
  | Returned (state,_)=>state=canonical_test_full | _=>False end.
Proof. vm_compute;reflexivity. Qed.
Example the_serial_row_result_contains_all_four_stores : canonical_test_reference_run=Returned ([],canonical_test_reference_memory).
Proof. vm_compute;reflexivity. Qed.
Example the_serial_row_values_match_the_source_inputs : memory_cell canonical_test_reference_memory 2 16=Some 9 /\
  memory_cell canonical_test_reference_memory 2 28=Some 12 /\ memory_cell canonical_test_reference_memory 2 0=None /\
  memory_cell canonical_test_reference_memory 2 32=None /\ memory_cell canonical_test_reference_memory 2 64=None.
Proof. vm_compute;auto. Qed.
Lemma canonical_test_participant_frontier : forall column,column=0 \/ column=1 ->
  canonical_parametric_participant 17 (contextual_test_settings (admission_launch 2 2)) (fun _=>True) YieldExit canonical_test_first
    canonical_test_following canonical_test_rest 13 (admission_inner admission_int_add) canonical_test_owner 4 2 0
    (canonical_test_thread 1 column).
Proof.
  intros column Hcolumn.
  exists (canonical_test_context 1 column),(canonical_test_parent (canonical_test_context 1 column)),
    (canonical_test_control (canonical_test_context 1 column));split;[reflexivity|];split.
  - destruct Hcolumn as [Ecolumn | Ecolumn];subst column;vm_compute;reflexivity.
  - split.
    + destruct Hcolumn as [Ecolumn | Ecolumn];subst column;vm_compute;intuition discriminate.
    + split.
      * destruct Hcolumn as [Ecolumn | Ecolumn];subst column;intros id Hid;do 17 (destruct id as [|id];[vm_compute;reflexivity|]);lia.
      * split.
        -- destruct Hcolumn as [Ecolumn | Ecolumn];subst column;vm_compute;repeat split;intros;try exact I;
          match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
        -- destruct Hcolumn as [Ecolumn | Ecolumn];subst column;vm_compute;reflexivity.
Qed.
Example the_row_group_has_the_shared_canonical_frontier :
  canonical_parametric_frontier 17 (contextual_test_settings (admission_launch 2 2)) (fun _=>True) YieldExit canonical_test_first
    canonical_test_following canonical_test_rest 13 (admission_inner admission_int_add) canonical_test_owner [0;1] 4 2 0 canonical_test_group.
Proof.
  split;[reflexivity|];split.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - split;[vm_compute;reflexivity|];constructor;[apply canonical_test_participant_frontier;auto|].
    constructor;[apply canonical_test_participant_frontier;auto|constructor].
Qed.
Example the_shared_scheduler_refines_a_row_inside_the_full_pool : exists schedule events next,
  run_trace schedule canonical_test_full=Returned
    (embed_collective_group canonical_test_full [canonical_test_thread 0 0;canonical_test_thread 0 1] [] next,events) /\
  canonical_parametric_resumed 17 (contextual_test_settings (admission_launch 2 2)) (fun _=>True) YieldExit canonical_test_first
    canonical_test_following canonical_test_rest canonical_test_owner [0;1] 2 next /\
  collective_memory next=canonical_test_reference_memory.
Proof.
  eapply reference_loop_canonical_group with (iterations:=5%nat) (induction:=13%nat) (body:=admission_inner admission_int_add)
    (upper:=4) (cutoff:=0) (reference_body:=canonical_test_reference_body) (group:=canonical_test_group).
  - lia.
  - lia.
  - vm_compute;intuition discriminate.
  - constructor;[cbn;intuition discriminate|].
    constructor;[cbn;tauto|constructor].
  - intros value Hvalue;assert (value=0 \/ value=1) by lia;destruct H as [Evalue | Evalue];subst value;cbn;auto.
  - eapply canonical_parametric_scalar_executor with (fuel:=64%nat);[reflexivity|lia|].
    apply bounded_elementwise_regionb_sound;vm_compute;reflexivity.
  - exact the_row_group_has_the_shared_canonical_frontier.
  - exact the_serial_row_result_contains_all_four_stores.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Print Assumptions canonical_parametric_scalar_executor.
Print Assumptions canonical_parametric_advance_with_executor.
Print Assumptions canonical_parametric_finish.
Print Assumptions reference_loop_canonical_parametric.
Print Assumptions traced_advance_group_embed.
Print Assumptions advance_trace_group_embed.
Print Assumptions fixed_view_trace_advances.
Print Assumptions reference_loop_canonical_group.
Print Assumptions the_shared_scheduler_refines_a_row_inside_the_full_pool.

(** Row setup is taken from the source and repeated before any inner stores. *)
Definition canonical_setup_parent context := match canonical_test_steps 6 context with
  | Returned (ThreadRunning _ _ _ env _,_)=>env | _=>fun _=>None end.
Definition canonical_setup_control context := match canonical_test_steps 6 context with
  | Returned (control,_)=>control | _=>ThreadFinished end.
Definition canonical_setup_rest context := match canonical_test_steps 6 context with
  | Returned (ThreadRunning _ _ _ _ rest,_)=>rest | _=>FinishThread end.
Definition canonical_setup_first := canonical_setup_parent (canonical_test_context 1 0).
Definition canonical_setup_following (_:launch_context) := nested_inner_region canonical_test_ids (admission_inner admission_int_add).
Definition canonical_setup_thread column := single_thread (canonical_test_context 1 column)
  (canonical_setup_control (canonical_test_context 1 column)).
Definition canonical_setup_full := with_collective canonical_test_initial
  [canonical_test_thread 0 0;canonical_test_thread 0 1;canonical_setup_thread 0;canonical_setup_thread 1]
  (listed_memory contextual_test_entries) [].
Definition canonical_setup_serial_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Example readonly_setup_evidence_comes_from_the_source_evaluator : exists local remaining,
  eval_readonly_setup Index64 contextual_test_cfg canonical_setup_serial_context contextual_test_setup canonical_setup_first
    (listed_memory contextual_test_entries)=Returned (local,listed_memory contextual_test_entries) /\
  eval_region_in_context remaining Index64 contextual_test_cfg canonical_setup_serial_context YieldExit [] (RegionEnd YieldExit [])
    local (listed_memory contextual_test_entries)=Returned ([],listed_memory contextual_test_entries).
Proof.
  eapply readonly_setup_source_prefix with (fuel:=16%nat);[reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Example source_setup_produces_the_inner_reference_environment :
  eval_readonly_setup Index64 contextual_test_cfg canonical_setup_serial_context contextual_test_setup canonical_setup_first
    (listed_memory contextual_test_entries)=Returned (canonical_test_first,listed_memory contextual_test_entries).
Proof. vm_compute;reflexivity. Qed.
Example the_setup_frontier_is_reached_from_an_actual_launch : match run_trace
  (repeat (AdvanceThread 0) 9++repeat (AdvanceThread 1) 9++repeat (AdvanceThread 2) 6++repeat (AdvanceThread 3) 6)
    canonical_test_initial with
  | Returned (state,_)=>state=canonical_setup_full | _=>False end.
Proof. vm_compute;reflexivity. Qed.
Lemma canonical_setup_participant_ready : forall column,column=0 \/ column=1 ->
  readonly_setup_participant 17 (contextual_test_settings (admission_launch 2 2)) (fun _=>True) YieldExit [] canonical_setup_first
    contextual_test_setup canonical_setup_following canonical_setup_rest (canonical_setup_thread column).
Proof.
  intros column Hcolumn;exists (canonical_test_context 1 column),(canonical_setup_parent (canonical_test_context 1 column));split.
  - destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;reflexivity.
  - split.
    + destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;reflexivity.
    + split.
      * destruct Hcolumn as [Ecolumn|Ecolumn];subst column;intros id Hid;do 17 (destruct id as [|id];[vm_compute;reflexivity|]);lia.
      * destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;repeat split;intros;try exact I;
          match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
Qed.
Example shared_row_setup_retains_parked_threads_and_complete_memory : exists schedule events mapped,
  run_trace schedule canonical_setup_full=Returned
    (with_collective canonical_setup_full ([canonical_test_thread 0 0;canonical_test_thread 0 1]++mapped++[])
      (listed_memory contextual_test_entries) [],events) /\
  Forall (readonly_setup_participant 17 (contextual_test_settings (admission_launch 2 2)) (fun _=>True) YieldExit [] canonical_test_first
    [] canonical_setup_following canonical_setup_rest) mapped /\
  map participant_setup_context [canonical_setup_thread 0;canonical_setup_thread 1]=map participant_setup_context mapped.
Proof.
  eapply collective_readonly_setup with (instructions:=contextual_test_setup) (first:=canonical_setup_first)
    (serial_context:=canonical_setup_serial_context) (threads:=[canonical_setup_thread 0;canonical_setup_thread 1]) (suffix:=[]).
  - reflexivity.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - exact source_setup_produces_the_inner_reference_environment.
  - constructor;[apply canonical_setup_participant_ready;auto|].
    constructor;[apply canonical_setup_participant_ready;auto|constructor].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Example a_store_cannot_be_repeated_as_row_setup :
  readonly_setup_instructionb (StoreInstruction 2 15 [14%nat])=false.
Proof. reflexivity. Qed.
Print Assumptions readonly_setup_instruction_memory.
Print Assumptions readonly_setup_memory.
Print Assumptions bounded_readonly_setup_correspondence.
Print Assumptions readonly_setup_thread_execution.
Print Assumptions readonly_setup_instruction_runner_independent.
Print Assumptions readonly_setup_source_prefix.
Print Assumptions readonly_setup_participant_execute.
Print Assumptions collective_readonly_setup.
Print Assumptions readonly_setup_evidence_comes_from_the_source_evaluator.
Print Assumptions shared_row_setup_retains_parked_threads_and_complete_memory.

Definition canonical_entry_thread column := single_thread (canonical_test_context 1 column)
  (match canonical_test_steps 8 (canonical_test_context 1 column) with Returned (control,_)=>control | _=>ThreadFinished end).
Definition canonical_entry_group := with_collective canonical_test_full [canonical_entry_thread 0;canonical_entry_thread 1]
  (listed_memory contextual_test_entries) [].
Lemma canonical_entry_participant_ready : forall column,column=0 \/ column=1 ->
  canonical_parametric_entry 17 (contextual_test_settings (admission_launch 2 2)) (fun _=>True) YieldExit canonical_test_first
    canonical_test_following canonical_test_rest 102 4 103 13 (admission_inner admission_int_add) canonical_test_owner 4 2
    (canonical_entry_thread column).
Proof.
  intros column Hcolumn;exists (canonical_test_context 1 column),(canonical_test_parent (canonical_test_context 1 column));split.
  - destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;reflexivity.
  - split.
    + destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;reflexivity.
    + split.
      * destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;intuition discriminate.
      * split.
        -- destruct Hcolumn as [Ecolumn|Ecolumn];subst column;intros id Hid;do 17 (destruct id as [|id];[vm_compute;reflexivity|]);lia.
        -- split.
           ++ destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;repeat split;intros;try exact I;
                match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
           ++ destruct Hcolumn as [Ecolumn|Ecolumn];subst column;vm_compute;auto.
Qed.
Example the_shared_entry_constructs_the_inner_frontier : exists schedule events next,
  run_trace schedule canonical_entry_group=Returned (next,events) /\
  canonical_parametric_frontier 17 (contextual_test_settings (admission_launch 2 2)) (fun _=>True) YieldExit canonical_test_first
    canonical_test_following canonical_test_rest 13 (admission_inner admission_int_add) canonical_test_owner [0;1] 4 2 0 next /\
  collective_memory next=listed_memory contextual_test_entries /\ collective_publications next=collective_publications canonical_entry_group.
Proof.
  eapply canonical_parametric_enter_pool with (lower:=102%nat) (upper_id:=4%nat) (step:=103%nat)
    (threads:=[canonical_entry_thread 0;canonical_entry_thread 1]).
  - lia.
  - vm_compute;reflexivity.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - lia.
  - vm_compute;intuition discriminate.
  - vm_compute;intuition discriminate.
  - reflexivity.
  - constructor;[apply canonical_entry_participant_ready;auto|].
    constructor;[apply canonical_entry_participant_ready;auto|constructor].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Print Assumptions void_parametric_loop_step_entry.
Print Assumptions canonical_parametric_entry_execute.
Print Assumptions canonical_parametric_enter_pool.
Print Assumptions the_shared_entry_constructs_the_inner_frontier.

Definition canonical_source_row_environment : runtime_environment := fun id=>
  if Nat.eqb id 5 then Some (ScalarBinding (Bits Index 0)) else
  if Nat.eqb id 6 then Some (ScalarBinding (Bits Index 1)) else canonical_setup_first id.
Definition canonical_source_row := fold_right RegionDo
  (RegionDo (ForInstruction 5 4 6 13 [] [] [] [] (admission_inner admission_int_add)) (RegionEnd YieldExit [])) contextual_test_setup.
Example the_actual_serial_row_matches_the_reference_complete_memory :
  eval_region_in_context 64 Index64 contextual_test_cfg canonical_setup_serial_context YieldExit [] canonical_source_row
    canonical_source_row_environment (listed_memory contextual_test_entries)=Returned ([],canonical_test_reference_memory).
Proof. vm_compute;reflexivity. Qed.
Example shared_source_decomposition_recovers_setup_and_inner_effects : exists local body_fuel,
  eval_readonly_setup Index64 contextual_test_cfg canonical_setup_serial_context contextual_test_setup canonical_source_row_environment
    (listed_memory contextual_test_entries)=Returned (local,listed_memory contextual_test_entries) /\
  run_runtime_for body_fuel Index64 []
    (loop_region_body Index64 (iteration_parent local) 13 [] [] (admission_inner admission_int_add)
      (eval_region_in_context body_fuel Index64 contextual_test_cfg canonical_setup_serial_context))
    0 4 1 [] (listed_memory contextual_test_entries)=Returned ([],canonical_test_reference_memory).
Proof.
  eapply serial_readonly_loop_evaluation with (fuel:=64%nat) (expected:=YieldExit) (lower:=5%nat) (upper:=4%nat) (step:=6%nat).
  - reflexivity.
  - vm_compute;reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - vm_compute;intuition discriminate.
  - exact the_actual_serial_row_matches_the_reference_complete_memory.
Qed.
Print Assumptions serial_empty_loop_evaluation.
Print Assumptions serial_void_loop_evaluation.
Print Assumptions readonly_setup_instruction_preserves_existing.
Print Assumptions readonly_setup_preserves_existing.
Print Assumptions serial_readonly_loop_evaluation.
Print Assumptions shared_source_decomposition_recovers_setup_and_inner_effects.

(** Complete source-order row scheduling uses all shared proofs. *)
Definition nested_complete_constant id value := ScalarInstruction id
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition nested_complete_source_prefix := [admission_constant;nested_complete_constant 5 0;nested_complete_constant 6 1].
Definition nested_complete_source_row := readonly_row_region contextual_test_setup 5 4 6 13 (admission_inner admission_int_add).
Definition nested_complete_source_outer := iteration_loop_region 5 3 6 10 nested_complete_source_row.
Definition nested_complete_source := fold_right RegionDo nested_complete_source_outer nested_complete_source_prefix.
Definition nested_complete_mapped_row := readonly_row_region contextual_test_setup 102 4 103 13 (admission_inner admission_int_add).
Definition nested_complete_mapped_prefix := nested_complete_source_prefix++
  [admission_identity 100 GpuBlockId;admission_identity 101 GpuGridDim;admission_identity 102 GpuThreadId;admission_identity 103 GpuBlockDim].
Definition nested_complete_mapped := fold_right RegionDo (iteration_loop_region 100 3 101 10 nested_complete_mapped_row) nested_complete_mapped_prefix.
Definition nested_complete_first := match run_thread_steps 3 Index64 contextual_test_cfg canonical_setup_serial_context
  (initial_thread_control nested_complete_source (argument_environment (contextual_test_arguments 3))) (listed_memory contextual_test_entries) with
  | Returned (ThreadRunning _ _ _ env _,_)=>env | _=>fun _=>None end.
Definition nested_complete_steps count context := run_thread_steps count Index64 contextual_test_cfg
  (PhysicalContext contextual_test_limits context) (initial_thread_control nested_complete_mapped
    (argument_environment (contextual_test_arguments 3))) (listed_memory contextual_test_entries).
Definition nested_complete_parents context := match nested_complete_steps 7 context with
  | Returned (ThreadRunning _ _ _ env _,_)=>env | _=>fun _=>None end.
Definition nested_complete_control context := match nested_complete_steps 8 context with
  | Returned (control,_)=>control | _=>ThreadFinished end.
Definition nested_complete_thread block column := single_thread (canonical_test_context block column)
  (nested_complete_control (canonical_test_context block column)).
Definition nested_complete_group block : iteration_group := {|iteration_group_owner:=block;
  iteration_group_threads:=[nested_complete_thread block 0;nested_complete_thread block 1]|}.
Definition nested_complete_groups := [nested_complete_group 0;nested_complete_group 1].
Definition nested_complete_initial := initial_launch_state (contextual_test_settings (admission_launch 2 2)) contextual_test_capabilities
  (materialize_participants (admission_launch 2 2) CompleteLaunchParticipants) nested_complete_mapped
  (argument_environment (contextual_test_arguments 3)) (listed_memory contextual_test_entries).
Definition nested_complete_frontier := with_collective nested_complete_initial (iteration_group_pool nested_complete_groups)
  (listed_memory contextual_test_entries) [].
Definition nested_complete_source_run := eval_region_in_context 64 Index64 contextual_test_cfg canonical_setup_serial_context ReturnExit []
  nested_complete_source_outer nested_complete_first (listed_memory contextual_test_entries).
Definition nested_complete_reference := match nested_complete_source_run with Returned (_,memory)=>memory | _=>listed_memory contextual_test_entries end.
Example actual_prefix_and_outer_entry_reach_the_group_frontier : match run_trace
  (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))) nested_complete_initial with
  | Returned (state,_)=>state=nested_complete_frontier | _=>False end.
Proof. vm_compute;reflexivity. Qed.
Example the_complete_serial_source_executes_three_rows :
  eval_region_in_context 64 Index64 contextual_test_cfg canonical_setup_serial_context ReturnExit [] nested_complete_source
    (argument_environment (contextual_test_arguments 3)) (listed_memory contextual_test_entries)=Returned ([],nested_complete_reference).
Proof. vm_compute;reflexivity. Qed.
Example the_serial_outer_loop_supplies_its_actual_final_memory :
  nested_complete_source_run=Returned ([],nested_complete_reference).
Proof. vm_compute;reflexivity. Qed.
Example the_complete_serial_oracle_retains_inactive_bytes_and_padding :
  memory_cell nested_complete_reference 2 0=Some 4 /\ memory_cell nested_complete_reference 2 16=Some 9 /\
  memory_cell nested_complete_reference 2 32=Some 14 /\ memory_cell nested_complete_reference 2 44=Some 17 /\
  memory_cell nested_complete_reference 2 48=None /\ memory_cell nested_complete_reference 2 64=None /\
  memory_cell nested_complete_reference 0 16=Some 5 /\ memory_cell nested_complete_reference 1 64=Some 19.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma nested_complete_context_cases : forall context,
  check_bound_launch_context contextual_test_limits (admission_launch 2 2) context=Returned tt ->
  exists block column,(block=0 \/ block=1) /\ (column=0 \/ column=1) /\ context=canonical_test_context block column.
Proof.
  intros [shape [bx block_y block_z] [tx thread_y thread_z]] Hcontext.
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Eshape [Hlimits [Hlaunch [Hblock Hthread]]]].
  cbn in Eshape;subst shape;unfold coordinates_in_bounds in Hblock,Hthread;cbn in Hblock,Hthread.
  assert (block_y=0 /\ block_z=0 /\ thread_y=0 /\ thread_z=0) as [Eby [Ebz [Ety Etz]]] by lia;subst block_y block_z thread_y thread_z.
  exists bx,tx;split;[lia|];split;[lia|reflexivity].
Qed.
Lemma nested_complete_parent_family : nested_parent_compatibility 17 (contextual_test_settings (admission_launch 2 2)) nested_complete_first
  nested_complete_parents 102 103 canonical_test_owner 2.
Proof.
  intros context Hcontext;destruct (nested_complete_context_cases context Hcontext) as [block [column [Hblock [Hcolumn Econtext]]]];subst context.
  destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;split.
  all:try (intros id Hid;do 17 (destruct id as [|id];[vm_compute;reflexivity|]);lia).
  all:vm_compute;repeat split;intuition discriminate.
Qed.
Lemma nested_complete_outer_participant : forall block column,(block=0 \/ block=1) -> (column=0 \/ column=1) ->
  outer_row_entered (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_complete_parents 10 nested_complete_mapped_row block 3 2
    (nested_complete_thread block column).
Proof.
  intros block column Hblock Hcolumn;exists (canonical_test_context block column),(nested_complete_control (canonical_test_context block column));
    split;[reflexivity|];split.
  - destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;reflexivity.
  - split.
    + destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;repeat split;intros;try exact I;
        match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
    + destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;reflexivity.
Qed.
Lemma nested_complete_group_phase : forall block,block=0 \/ block=1 ->
  nested_group_phase (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_complete_parents 10 nested_complete_mapped_row
    canonical_test_owner 2 3 2 0 (nested_complete_group block).
Proof.
  intros block Hblock;unfold nested_group_phase;split.
  - destruct Hblock as [Eblock|Eblock];subst block;vm_compute;intuition discriminate.
  - assert (Eowners:map (participant_iteration_owner canonical_test_owner) (iteration_group_threads (nested_complete_group block))=[0;1]) by reflexivity.
    split;[rewrite Eowners;constructor;[cbn;intuition discriminate|constructor;[cbn;tauto|constructor]]|];split.
    + rewrite Eowners;intros value Hvalue;assert (value=0 \/ value=1) by lia;destruct H as [Evalue|Evalue];subst value;cbn;auto.
    + assert (Efront:iteration_frontier 0 block 2=block).
      { destruct Hblock as [Eblock|Eblock];subst block;vm_compute;reflexivity. }
      cbn [nested_complete_group iteration_group_owner iteration_group_threads];rewrite Efront;constructor;[apply nested_complete_outer_participant;auto|].
      constructor;[apply nested_complete_outer_participant;auto|constructor].
Qed.
Lemma nested_complete_checked_frontier : grouped_iteration_frontier (contextual_test_settings (admission_launch 2 2))
  (nested_group_phase (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_complete_parents 10 nested_complete_mapped_row
    canonical_test_owner 2 3 2) 0 nested_complete_groups nested_complete_frontier.
Proof.
  split;[reflexivity|];split;[eapply caller_memory_global_domains;vm_compute;reflexivity|];split;[reflexivity|].
  constructor;[apply nested_complete_group_phase;auto|];constructor;[apply nested_complete_group_phase;auto|constructor].
Qed.
Lemma nested_complete_frontier_refinement : forall groups state,
  collective_memory state=listed_memory contextual_test_entries -> map iteration_group_owner groups=[0;1] ->
  grouped_iteration_frontier (contextual_test_settings (admission_launch 2 2))
    (nested_group_phase (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_complete_parents 10 nested_complete_mapped_row
      canonical_test_owner 2 3 2) 0 groups state ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ collective_finished next /\ collective_memory next=nested_complete_reference.
Proof.
  intros groups state Ememory Eowners Hfrontier.
  eapply nested_loop_mapping_complete with (bound:=17%nat) (first:=nested_complete_first) (row_induction:=10%nat) (column_induction:=13%nat)
    (instructions:=contextual_test_setup) (source_lower:=5%nat) (rows_id:=3%nat) (upper_id:=4%nat) (source_step:=6%nat)
    (lower:=102%nat) (step:=103%nat) (body:=admission_inner admission_int_add) (columns:=4) (fuel:=64%nat)
    (serial_context:=canonical_setup_serial_context) (groups:=groups)
    (settings:=contextual_test_settings (admission_launch 2 2)) (P:=fun _=>True) (parents:=nested_complete_parents)
    (owner:=canonical_test_owner) (column_stride:=2) (rows:=3) (row_stride:=2).
  - reflexivity.
  - lia.
  - lia.
  - lia.
  - discriminate.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - apply bounded_elementwise_regionb_sound;vm_compute;reflexivity.
  - exact nested_complete_parent_family.
  - lia.
  - vm_compute;intuition discriminate.
  - vm_compute;intuition discriminate.
  - lia.
  - lia.
  - vm_compute;intuition discriminate.
  - rewrite Eowners;constructor;[cbn;intuition discriminate|constructor;[cbn;tauto|constructor]].
  - rewrite Eowners;intros value Hvalue;assert (value=0 \/ value=1) by lia;destruct H as [Evalue|Evalue];subst value;cbn;auto.
  - exact Hfrontier.
  - rewrite Ememory;exact the_serial_outer_loop_supplies_its_actual_final_memory.
Qed.
Example the_shared_nested_mapping_proof_refines_all_source_rows : exists schedule events next,
  run_trace schedule nested_complete_frontier=Returned (next,events) /\ collective_finished next /\ collective_memory next=nested_complete_reference.
Proof. eapply nested_complete_frontier_refinement with (groups:=nested_complete_groups);[reflexivity|reflexivity|exact nested_complete_checked_frontier]. Qed.
Example the_shared_nested_proof_constructs_a_complete_initial_launch_execution : exists schedule events next,
  run_trace schedule nested_complete_initial=Returned (next,events) /\ collective_finished next /\ collective_memory next=nested_complete_reference.
Proof.
  destruct the_shared_nested_mapping_proof_refines_all_source_rows as [suffix [later [next [Esuffix Hnext]]]].
  exists (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))++suffix),
    (match run_trace (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))) nested_complete_initial with
      | Returned (_,events)=>events++later | _=>later end),next;split;[|exact Hnext].
  rewrite run_trace_append.
  pose proof actual_prefix_and_outer_entry_reach_the_group_frontier as Eprefix.
  destruct (run_trace (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))) nested_complete_initial)
    as [[front events]|r| |r|r] eqn:Erun;try contradiction;subst front.
  cbn [bind_execution];rewrite Esuffix;reflexivity.
Qed.
Example row_setup_cannot_define_the_inner_induction_identity :
  forallb (readonly_setup_frames_id 13) [nested_complete_constant 13 0]=false.
Proof. reflexivity. Qed.
Print Assumptions grouped_iteration_advance.
Print Assumptions reference_loop_canonical_grouped.
Print Assumptions readonly_setup_instruction_frame.
Print Assumptions readonly_setup_frame.
Print Assumptions canonical_readonly_loop_setup_pool.
Print Assumptions advance_trace_configuration.
Print Assumptions source_readonly_loop_canonical.
Print Assumptions resumed_row_participant.
Print Assumptions collective_row_resumption.
Print Assumptions outer_row_setup_ready.
Print Assumptions nested_source_row_execution.
Print Assumptions nested_group_waiting.
Print Assumptions nested_group_executor.
Print Assumptions outer_row_entered_finish.
Print Assumptions nested_group_finish.
Print Assumptions nested_grouped_reference_complete.
Print Assumptions nested_loop_mapping_complete.
Print Assumptions the_shared_nested_mapping_proof_refines_all_source_rows.
Print Assumptions the_shared_nested_proof_constructs_a_complete_initial_launch_execution.

(** The empty source still requires every launched participant to return. *)
Definition nested_empty_steps count context := run_thread_steps count Index64 contextual_test_cfg
  (PhysicalContext contextual_test_limits context) (initial_thread_control nested_complete_mapped
    (argument_environment (contextual_test_arguments 0))) (listed_memory contextual_test_entries).
Definition nested_empty_parents context := match nested_empty_steps 7 context with
  | Returned (ThreadRunning _ _ _ env _,_)=>env | _=>fun _=>None end.
Definition nested_empty_control context := match nested_empty_steps 8 context with
  | Returned (control,_)=>control | _=>ThreadFinished end.
Definition nested_empty_thread block column := single_thread (canonical_test_context block column)
  (nested_empty_control (canonical_test_context block column)).
Definition nested_empty_group block : iteration_group := {|iteration_group_owner:=block;
  iteration_group_threads:=[nested_empty_thread block 0;nested_empty_thread block 1]|}.
Definition nested_empty_groups := [nested_empty_group 0;nested_empty_group 1].
Definition nested_empty_initial := initial_launch_state (contextual_test_settings (admission_launch 2 2)) contextual_test_capabilities
  (materialize_participants (admission_launch 2 2) CompleteLaunchParticipants) nested_complete_mapped
  (argument_environment (contextual_test_arguments 0)) (listed_memory contextual_test_entries).
Definition nested_empty_frontier := with_collective nested_empty_initial (iteration_group_pool nested_empty_groups)
  (listed_memory contextual_test_entries) [].
Example the_empty_serial_source_retains_its_complete_initial_memory :
  eval_region_in_context 64 Index64 contextual_test_cfg canonical_setup_serial_context ReturnExit [] nested_complete_source
    (argument_environment (contextual_test_arguments 0)) (listed_memory contextual_test_entries)=Returned ([],listed_memory contextual_test_entries).
Proof. vm_compute;reflexivity. Qed.
Example actual_empty_prefix_and_outer_entry_reach_the_group_frontier : match run_trace
  (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))) nested_empty_initial with
  | Returned (state,_)=>state=nested_empty_frontier | _=>False end.
Proof. vm_compute;reflexivity. Qed.
Lemma nested_empty_outer_participant : forall block column,(block=0 \/ block=1) -> (column=0 \/ column=1) ->
  outer_row_entered (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_empty_parents 10 nested_complete_mapped_row block 0 2
    (nested_empty_thread block column).
Proof.
  intros block column Hblock Hcolumn;exists (canonical_test_context block column),(nested_empty_control (canonical_test_context block column));
    split;[reflexivity|];split.
  - destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;reflexivity.
  - split.
    + destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;repeat split;intros;try exact I;
        match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
    + destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;reflexivity.
Qed.
Lemma nested_empty_group_phase : forall block,block=0 \/ block=1 ->
  nested_group_phase (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_empty_parents 10 nested_complete_mapped_row
    canonical_test_owner 2 0 2 0 (nested_empty_group block).
Proof.
  intros block Hblock;unfold nested_group_phase;split.
  - destruct Hblock as [Eblock|Eblock];subst block;vm_compute;intuition discriminate.
  - assert (Eowners:map (participant_iteration_owner canonical_test_owner) (iteration_group_threads (nested_empty_group block))=[0;1]) by reflexivity.
    split;[rewrite Eowners;constructor;[cbn;intuition discriminate|constructor;[cbn;tauto|constructor]]|];split.
    + rewrite Eowners;intros value Hvalue;assert (value=0 \/ value=1) by lia;destruct H as [Evalue|Evalue];subst value;cbn;auto.
    + assert (Efront:iteration_frontier 0 block 2=block).
      { destruct Hblock as [Eblock|Eblock];subst block;vm_compute;reflexivity. }
      cbn [nested_empty_group iteration_group_owner iteration_group_threads];rewrite Efront;
        constructor;[apply nested_empty_outer_participant;auto|].
      constructor;[apply nested_empty_outer_participant;auto|constructor].
Qed.
Lemma nested_empty_checked_frontier : grouped_iteration_frontier (contextual_test_settings (admission_launch 2 2))
  (nested_group_phase (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_empty_parents 10 nested_complete_mapped_row
    canonical_test_owner 2 0 2) 0 nested_empty_groups nested_empty_frontier.
Proof.
  split;[reflexivity|];split;[eapply caller_memory_global_domains;vm_compute;reflexivity|];split;[reflexivity|].
  constructor;[apply nested_empty_group_phase;auto|];constructor;[apply nested_empty_group_phase;auto|constructor].
Qed.
Example the_shared_finish_proof_completes_every_empty_launch_participant : exists schedule events next,
  run_trace schedule nested_empty_frontier=Returned (next,events) /\ collective_finished next /\ collective_memory next=listed_memory contextual_test_entries.
Proof.
  eapply nested_group_finish with (settings:=contextual_test_settings (admission_launch 2 2)) (P:=fun _=>True)
    (parents:=nested_empty_parents) (row_induction:=10%nat) (row_body:=nested_complete_mapped_row)
    (owner:=canonical_test_owner) (columns_stride:=2) (rows:=0) (row_stride:=2) (cutoff:=0) (groups:=nested_empty_groups).
  - lia.
  - lia.
  - exact nested_empty_checked_frontier.
Qed.
Example the_shared_empty_proof_constructs_a_complete_initial_launch_execution : exists schedule events next,
  run_trace schedule nested_empty_initial=Returned (next,events) /\ collective_finished next /\ collective_memory next=listed_memory contextual_test_entries.
Proof.
  destruct the_shared_finish_proof_completes_every_empty_launch_participant as [suffix [later [next [Esuffix Hnext]]]].
  exists (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))++suffix),
    (match run_trace (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))) nested_empty_initial with
      | Returned (_,events)=>events++later | _=>later end),next;split;[|exact Hnext].
  rewrite run_trace_append.
  pose proof actual_empty_prefix_and_outer_entry_reach_the_group_frontier as Eprefix.
  destruct (run_trace (concat (map (fun index=>repeat (AdvanceThread index) 8) (seq 0 4))) nested_empty_initial)
    as [[front events]|r| |r|r] eqn:Erun;try contradiction;subst front.
  cbn [bind_execution];rewrite Esuffix;reflexivity.
Qed.
Print Assumptions the_shared_finish_proof_completes_every_empty_launch_participant.
Print Assumptions the_shared_empty_proof_constructs_a_complete_initial_launch_execution.

(** Shared initialization constructs the frontier from fresh launch controls. *)
Definition nested_complete_row_owner context := dim_x (context_block_coordinates context).
Definition nested_complete_seed_thread block column := single_thread (canonical_test_context block column)
  (initial_thread_control nested_complete_mapped (argument_environment (contextual_test_arguments 3))).
Definition nested_complete_seed_group block : iteration_group := {|iteration_group_owner:=block;
  iteration_group_threads:=[nested_complete_seed_thread block 0;nested_complete_seed_thread block 1]|}.
Definition nested_complete_seed_groups := [nested_complete_seed_group 0;nested_complete_seed_group 1].
Lemma nested_complete_actual_parent_bindings : forall context,
  check_bound_launch_context contextual_test_limits (admission_launch 2 2) context=Returned tt ->
  eval_pure_prefix Index64 (PhysicalContext contextual_test_limits context) nested_complete_mapped_prefix
    (argument_environment (contextual_test_arguments 3))=Returned (nested_complete_parents context) /\
  nested_complete_parents context 100%nat=Some (ScalarBinding (Bits Index (nested_complete_row_owner context))) /\
  nested_complete_parents context 3%nat=Some (ScalarBinding (Bits Index 3)) /\
  nested_complete_parents context 101%nat=Some (ScalarBinding (Bits Index 2)) /\ nested_complete_parents context 10%nat=None.
Proof.
  intros context Hcontext;destruct (nested_complete_context_cases context Hcontext) as [block [column [Hblock [Hcolumn Econtext]]]];subst context.
  destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;repeat split;reflexivity.
Qed.
Lemma nested_complete_seed_participant : forall block column,(block=0 \/ block=1) -> (column=0 \/ column=1) ->
  exists context,nested_complete_seed_thread block column=single_thread context
    (initial_thread_control nested_complete_mapped (argument_environment (contextual_test_arguments 3))) /\
    check_bound_launch_context contextual_test_limits (admission_launch 2 2) context=Returned tt /\
    nested_complete_row_owner context=block /\ control_views (fun _=>True)
      (initial_thread_control nested_complete_mapped (argument_environment (contextual_test_arguments 3))).
Proof.
  intros block column Hblock Hcolumn;exists (canonical_test_context block column);split;[reflexivity|];split.
  - destruct Hblock as [Eblock|Eblock];destruct Hcolumn as [Ecolumn|Ecolumn];subst block column;vm_compute;reflexivity.
  - split;[reflexivity|];vm_compute;repeat split;intros;try exact I;
      match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
Qed.
Lemma nested_complete_seed_group_ready : forall block,block=0 \/ block=1 ->
  nested_initial_group (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_complete_mapped
    (argument_environment (contextual_test_arguments 3)) nested_complete_row_owner canonical_test_owner 2 2 (nested_complete_seed_group block).
Proof.
  intros block Hblock;unfold nested_initial_group;split.
  - destruct Hblock as [Eblock|Eblock];subst block;vm_compute;intuition discriminate.
  - assert (Eowners:map (participant_iteration_owner canonical_test_owner) (iteration_group_threads (nested_complete_seed_group block))=[0;1]) by reflexivity.
    split;[rewrite Eowners;constructor;[cbn;intuition discriminate|constructor;[cbn;tauto|constructor]]|];split.
    + rewrite Eowners;intros value Hvalue;assert (value=0 \/ value=1) by lia;destruct H as [Evalue|Evalue];subst value;cbn;auto.
    + cbn [nested_complete_seed_group iteration_group_owner iteration_group_threads];constructor;[apply nested_complete_seed_participant;auto|].
      constructor;[apply nested_complete_seed_participant;auto|constructor].
Qed.
Example shared_initialization_constructs_the_nested_outer_frontier : exists schedule events groups next,
  run_trace schedule nested_complete_initial=Returned (next,events) /\ collective_memory next=listed_memory contextual_test_entries /\
  map iteration_group_owner groups=[0;1] /\
  grouped_iteration_frontier (contextual_test_settings (admission_launch 2 2))
    (nested_group_phase (contextual_test_settings (admission_launch 2 2)) (fun _=>True) nested_complete_parents 10 nested_complete_mapped_row
      canonical_test_owner 2 3 2) 0 groups next.
Proof.
  eapply nested_initial_groups_execute with (settings:=contextual_test_settings (admission_launch 2 2)) (P:=fun _=>True)
    (prefix:=nested_complete_mapped_prefix) (initial:=argument_environment (contextual_test_arguments 3)) (parents:=nested_complete_parents)
    (lower:=100%nat) (upper:=3%nat) (step:=101%nat) (induction:=10%nat) (body:=nested_complete_mapped_row)
    (row_owner:=nested_complete_row_owner) (column_owner:=canonical_test_owner) (column_stride:=2) (rows:=3) (row_stride:=2)
    (memory:=listed_memory contextual_test_entries) (groups:=nested_complete_seed_groups).
  - vm_compute;reflexivity.
  - exact nested_complete_actual_parent_bindings.
  - lia.
  - vm_compute;intuition discriminate.
  - vm_compute;intuition discriminate.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - constructor;[apply nested_complete_seed_group_ready;auto|];constructor;[apply nested_complete_seed_group_ready;auto|constructor].
  - reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
Qed.
Example shared_initialization_and_mapping_complete_the_fresh_launch : exists schedule events next,
  run_trace schedule nested_complete_initial=Returned (next,events) /\ collective_finished next /\ collective_memory next=nested_complete_reference.
Proof.
  destruct shared_initialization_constructs_the_nested_outer_frontier as [prefix [early [groups [middle [Eprefix [Ememory [Eowners Hfrontier]]]]]]].
  destruct (nested_complete_frontier_refinement groups middle Ememory Eowners Hfrontier)
    as [suffix [later [next [Esuffix Hnext]]]].
  exists (prefix++suffix),(early++later),next;split;[|exact Hnext].
  rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
Qed.
Print Assumptions nested_outer_prefix_participant.
Print Assumptions nested_initial_group_execute.
Print Assumptions group_thread_relation_pool.
Print Assumptions finite_iteration_group_choices.
Print Assumptions nested_initial_groups_execute.
Print Assumptions nested_complete_frontier_refinement.
Print Assumptions shared_initialization_constructs_the_nested_outer_frontier.
Print Assumptions shared_initialization_and_mapping_complete_the_fresh_launch.
