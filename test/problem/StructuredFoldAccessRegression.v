(** Nested access provenance, saved caller bindings, and affine output checks.
    The fixtures reuse max and sum syntax through shared production queries. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps ExecutionOutcome RuntimeBinding StaticTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence AccessEvents.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments memory.RankOneAccess execution.IterationFootprints execution.IterationControl execution.IterationIndependence memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan execution.StructuredBindingFrame execution.StructuredControlFrame execution.StructuredFootprints mapping.OutputFoldAccess readonly.ReadonlyRegion.
From Kcert.Test.problem Require Import ContextualValueAdmissionRegression.
Import ListNotations.
Open Scope Z_scope.
Definition access_test_parameters (floating:bool) : list (nat*runtime_type) :=
  [(0%nat,if floating then FloatingMemrefType Binary32 (rank_one_constraints Store32 32)
    else MemrefType (rank_one_constraints Store32 32));
   (1%nat,if floating then FloatingMemrefType Binary32 (rank_one_constraints Store32 8)
    else MemrefType (rank_one_constraints Store32 8));(2%nat,ScalarType Index)].
Definition access_test_slot argument extent mode : iteration_footprint :=
  {|iteration_argument:=argument;iteration_width:=Store32;iteration_extent:=extent;iteration_mode:=mode;iteration_indexed:=true|}.
Definition access_test_read := access_test_slot 0 32 ReadAccess.
Definition access_test_write := access_test_slot 1 8 WriteAccess.
Example nested_max_reads_and_final_write_are_collected :
  caller_region_footprints (access_test_parameters true) (fold_test_max_program 4 4)=
    Some [access_test_read;access_test_read;access_test_write].
Proof. vm_compute;reflexivity. Qed.
Example integer_sum_reuses_nested_access_query :
  caller_region_footprints (access_test_parameters false) (fold_test_sum_program false)=
    Some [access_test_read;access_test_read;access_test_write].
Proof. vm_compute;reflexivity. Qed.
Example ordered_fp_sum_reuses_nested_access_query :
  caller_region_footprints (access_test_parameters true) (fold_test_sum_program true)=
    Some [access_test_read;access_test_read;access_test_write].
Proof. vm_compute;reflexivity. Qed.
Definition access_test_full_parameters : list (nat*runtime_type) :=
  [(0%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 (128*4096*4095)));
   (1%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 (128*4095)));(2%nat,ScalarType Index)].
Example full_shape_uses_the_same_structural_access_query :
  caller_region_footprints access_test_full_parameters (fold_test_max_program 4096 4095)=Some
    [access_test_slot 0 (128*4096*4095) ReadAccess;access_test_slot 0 (128*4096*4095) ReadAccess;
     access_test_slot 1 (128*4095) WriteAccess].
Proof. vm_compute;reflexivity. Qed.
Example reduction_read_can_use_a_different_index_from_output :
  caller_instruction_footprints (access_test_parameters true) (LoadInstruction 25 0 [24%nat])=Some [access_test_read].
Proof. vm_compute;reflexivity. Qed.
Example untracked_derived_view_is_rejected :
  caller_region_footprints (access_test_parameters true)
    (RegionDo (CastInstruction 40 0 (rank_one_constraints Store32 32))
      (RegionDo (LoadInstruction 41 40 [24%nat]) (RegionEnd YieldExit [41%nat])))=None.
Proof. vm_compute;reflexivity. Qed.
Example multidimensional_access_is_rejected :
  caller_instruction_footprints (access_test_parameters true) (LoadInstruction 25 0 [23%nat;24%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example barrier_has_no_access_certificate :
  caller_instruction_footprints (access_test_parameters true) (BarrierInstruction {|barrier_site:=0;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|} [])=None.
Proof. vm_compute;reflexivity. Qed.
Definition access_test_branch := RegionDo (IfInstruction 26 [40%nat] [FloatingType Binary32]
  (RegionDo (LoadInstruction 41 0 [24%nat]) (RegionEnd YieldExit [41%nat]))
  (RegionDo (LoadInstruction 42 0 [16%nat]) (RegionEnd YieldExit [42%nat]))) (RegionEnd YieldExit [40%nat]).
Example both_branch_arms_are_in_the_source_footprint :
  caller_region_footprints (access_test_parameters true) access_test_branch=Some [access_test_read;access_test_read].
Proof. vm_compute;reflexivity. Qed.
Example readonly_branch_has_no_write_effect : readonly_regionb access_test_branch=true.
Proof. vm_compute;reflexivity. Qed.
Definition access_test_schema pairs : input_contract_schema :=
  {|contract_scalars:=[];contract_buffers:=[];contract_separations:=pairs|}.
Example separation_allows_arbitrary_fold_read_offsets :
  caller_footprints_separatedb (access_test_schema [(0%nat,1%nat)]) [access_test_read] [access_test_write]=true.
Proof. vm_compute;reflexivity. Qed.
Example reversed_separation_clause_is_accepted :
  caller_footprints_separatedb (access_test_schema [(1%nat,0%nat)]) [access_test_read] [access_test_write]=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_input_output_separation_is_rejected :
  caller_footprints_separatedb (access_test_schema []) [access_test_read] [access_test_write]=false.
Proof. vm_compute;reflexivity. Qed.
Example read_read_aliases_need_no_separation :
  caller_footprints_separatedb (access_test_schema []) [access_test_read] [access_test_read]=true.
Proof. vm_compute;reflexivity. Qed.
Example same_output_writes_require_additional_owner_evidence :
  caller_footprints_separatedb (access_test_schema [(0%nat,1%nat)]) [access_test_write] [access_test_write]=false.
Proof. vm_compute;reflexivity. Qed.
Definition access_test_output_body ty body := RegionDo (fold_test_index 16 Add [13%nat;15%nat])
  (RegionDo (LoadInstruction 17 0 [16%nat])
    (RegionDo (ForInstruction 4 5 4 18 [20%nat] [17%nat] [21%nat] [ty] body)
      (RegionDo (fold_test_index 30 Add [14%nat;15%nat])
        (RegionDo (StoreInstruction 1 21 [30%nat]) (RegionEnd YieldExit []))))).
Definition access_test_output_facts : affine_facts :=
  [(13%nat,affine_scale 16 affine_row_index);(14%nat,affine_scale 4 affine_row_index);
   (15%nat,affine_column_index);(6%nat,affine_literal 4);(4%nat,affine_literal 1);(5%nat,affine_literal 4)].
Definition access_test_output_accepts parameters facts pitch body :=
  match check_output_fold_writes parameters facts pitch body with Some _=>true | None=>false end.
Example max_output_address_is_row_major_after_the_fold :
  access_test_output_accepts (access_test_parameters true) access_test_output_facts 4
    (access_test_output_body (FloatingType Binary32) (fold_test_body fold_test_max [29%nat]))=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_output_reuses_the_affine_query :
  access_test_output_accepts (access_test_parameters false) access_test_output_facts 4
    (access_test_output_body (ScalarType (Integer W32)) (fold_test_body [fold_test_scalar_add] [29%nat]))=true.
Proof. vm_compute;reflexivity. Qed.
Example fold_store_is_rejected_by_output_query :
  access_test_output_accepts (access_test_parameters true) access_test_output_facts 4
    (access_test_output_body (FloatingType Binary32)
      (RegionDo (StoreInstruction 1 20 [15%nat]) (RegionEnd YieldExit [20%nat])))=false.
Proof. vm_compute;reflexivity. Qed.
Example hidden_nested_store_is_rejected_by_output_query :
  access_test_output_accepts (access_test_parameters true) access_test_output_facts 4
    (access_test_output_body (FloatingType Binary32)
      (RegionDo (ForInstruction 4 5 4 50 [] [] [] []
        (RegionDo (StoreInstruction 1 20 [15%nat]) (RegionEnd YieldExit []))) (RegionEnd YieldExit [20%nat])))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_output_pitch_is_rejected :
  access_test_output_accepts (access_test_parameters true) access_test_output_facts 3
    (access_test_output_body (FloatingType Binary32) (fold_test_body fold_test_max [29%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_output_pitch_is_rejected :
  access_test_output_accepts (access_test_parameters true) access_test_output_facts 0
    (access_test_output_body (FloatingType Binary32) (fold_test_body fold_test_max [29%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_output_base_is_rejected :
  access_test_output_accepts (access_test_parameters true) [] 4
    (access_test_output_body (FloatingType Binary32) (fold_test_body fold_test_max [29%nat]))=false.
Proof. vm_compute;reflexivity. Qed.
Example fold_local_address_does_not_escape_to_parent_facts :
  output_fold_writes (access_test_parameters true) access_test_output_facts
    (RegionDo (ForInstruction 4 5 4 18 [20%nat] [17%nat] [21%nat] [FloatingType Binary32]
      (fold_test_body fold_test_max [29%nat]))
      (RegionDo (StoreInstruction 1 21 [24%nat]) (RegionEnd YieldExit [])))=None.
Proof. vm_compute;reflexivity. Qed.

(** Observe saved scopes after several real machine steps, including a branch
    within a scalar-carry loop. Completion and access certificates remain separate. *)
Definition access_test_cfg : byte_memory_config :=
  {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
    config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition access_test_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition access_test_env upper : runtime_environment := fun id=>match id with
  | 0%nat=>Some (ScalarBinding (Bits (Integer W32) 42))
  | 1%nat=>Some (ScalarBinding (Bits Index 0))
  | 2%nat=>Some (ScalarBinding (Bits Index upper))
  | 3%nat=>Some (ScalarBinding (Bits Index 1))
  | 4%nat=>Some (ScalarBinding (Bits (Integer W1) 1)) | _=>None end.
Definition access_test_loop result body := RegionDo (ForInstruction 1 2 3 10 [11%nat] [0%nat] [result]
  [ScalarType (Integer W32)] body) (RegionEnd ReturnExit []).
Definition access_test_observe steps upper body := match run_thread_steps steps Index64 access_test_cfg access_test_context
  (initial_thread_control body (access_test_env upper)) (fun _=>None) with
  | Returned (ThreadRunning _ _ _ env _,_)=>Some (map env [0%nat;10%nat;11%nat;12%nat;15%nat])
  | _=>None end.
Definition access_test_parent_observation := Some [Some (ScalarBinding (Bits (Integer W32) 42));None;None;
  Some (ScalarBinding (Bits (Integer W32) 42));None].
Example caller_bindings_survive_two_fold_iterations :
  access_test_observe 3 2 (access_test_loop 12 (RegionEnd YieldExit [11%nat]))=access_test_parent_observation.
Proof. vm_compute;reflexivity. Qed.
Example empty_fold_returns_initial_value_in_parent_scope :
  access_test_observe 1 0 (access_test_loop 12 (RegionEnd YieldExit [11%nat]))=access_test_parent_observation.
Proof. vm_compute;reflexivity. Qed.
Definition access_test_branch_body := RegionDo (IfInstruction 4 [15%nat] [ScalarType (Integer W32)]
  (RegionEnd YieldExit [11%nat]) (RegionEnd YieldExit [0%nat])) (RegionEnd YieldExit [15%nat]).
Example nested_branch_frames_preserve_caller_and_erase_locals :
  access_test_observe 7 2 (access_test_loop 12 access_test_branch_body)=access_test_parent_observation.
Proof. vm_compute;reflexivity. Qed.
Example a_loop_result_cannot_overwrite_the_caller_binding :
  access_test_observe 3 2 (access_test_loop 0 (RegionEnd YieldExit [11%nat]))=None.
Proof. vm_compute;reflexivity. Qed.

Print Assumptions structured_instruction_preserves_existing.
Print Assumptions structured_control_step_frame.
Print Assumptions structured_execution_frame.
Print Assumptions structured_caller_execution_event.
Print Assumptions caller_pair_check_sound.
Print Assumptions structured_affine_instruction_facts_sound.
Print Assumptions readonly_control_access_mode.
Print Assumptions output_fold_store_event_at_prefix.
Print Assumptions checked_output_fold_writes.
Print Assumptions output_fold_same_argument_writes_nonconflicting.
