(** Checked collective admission and registered source refinement tests. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue FloatingOps FloatingCompute FloatingConversions StructuredIR NormalizedTypes NormalizedFloating
  NormalizedPrimitive NormalizedStructured NormalizedDeclarations SequenceAdmission.
From Kcert.Spec.machine Require Import CompactParticipants ByteMemory Memref FiniteMemory NormalizedInvocation SourceInitialization
  SerialInvocation Barrier CollectiveRank Progress BinaryPhaseSchedule.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Analyses Require Import affine.GridStride base.AnalysisInterface admission.LaunchAdmission admission.LoopAdmission admission.MappedLoopAdmission admission.MappedProgramAdmission admission.MappedSourceAdmission.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Core Require Import StrictPassCatalog.
From Kcert.Forms.loop_parallelize Require Import Rewrite Preparation Admission Extension MappedRefinement.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Tests Require Import InputContractRegression SourceAdmissionRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.

Definition parallel_request site grid block :=
  {|parameter_sites:=[site];parameter_integers:=[grid;block];parameter_strings:=[]|}.
Definition parallel_integer_source:=source false.
Definition parallel_integer_prototype grid block:=parallel_rewrite_source (parallel_request 2 grid block) parallel_integer_source.
Definition parallel_integer_prepared schema grid block :=
  match intake_serial_source target parallel_integer_source selector schema (values 2) (entries 16) with
  | Some checked=>match prepare_parallel_source _ _ _ _ checked (parallel_request 2 grid block) with Some _=>true | None=>false end
  | None=>false end.
Example prototype_is_an_actual_ast_change : parallel_integer_prototype 2 2<>Some parallel_integer_source.
Proof. vm_compute;discriminate. Qed.
Example unchanged_integer_body_has_checked_parallel_premises : parallel_integer_prepared full_schema 2 2=true.
Proof. vm_compute;reflexivity. Qed.
Example multiple_iterations_per_thread_have_checked_premises : parallel_integer_prepared full_schema 1 2=true.
Proof. vm_compute;reflexivity. Qed.
Example inactive_threads_have_checked_premises : parallel_integer_prepared full_schema 2 8=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_grid_is_rejected : parallel_integer_prototype 0 2=None.
Proof. vm_compute;reflexivity. Qed.
Example negative_block_is_rejected : parallel_integer_prototype 2 (-1)=None.
Proof. vm_compute;reflexivity. Qed.
Example dimensions_above_signed_i32_are_rejected : parallel_integer_prototype (2^31) 2=None.
Proof. vm_compute;reflexivity. Qed.
Example target_block_limit_is_checked : parallel_integer_prepared full_schema 1 2048=false.
Proof. vm_compute;reflexivity. Qed.
Example generated_product_overflow_cannot_supply_a_range : derive_index_arithmetic_fact Index32
  [(0%nat,AdmissionIndex 65536 65537);(1%nat,AdmissionIndex 65536 65537)] IndexProduct 0 1=None.
Proof. vm_compute;reflexivity. Qed.
Example final_induction_update_overflow_is_rejected : check_mapped_loop_geometry Index64
  [(0%nat,AdmissionIndex 0 4);(1%nat,AdmissionIndex 0 (2^63));(2%nat,AdmissionIndex 4 5)] 0 1 2
  {|geometry_lower:=0;geometry_upper_bound:=2^63-1;geometry_step:=4|}=false.
Proof. vm_compute;reflexivity. Qed.
Example extra_launch_parameters_are_rejected : parallel_rewrite_source
  {|parameter_sites:=[2%nat];parameter_integers:=[2;2;9];parameter_strings:=[]|} parallel_integer_source=None.
Proof. vm_compute;reflexivity. Qed.
Example string_parameters_are_rejected : parallel_rewrite_source
  {|parameter_sites:=[2%nat];parameter_integers:=[2;2];parameter_strings:=["unchecked"]|} parallel_integer_source=None.
Proof. vm_compute;reflexivity. Qed.
Example nested_site_schema_is_rejected : parallel_rewrite_source
  {|parameter_sites:=[2%nat;0%nat];parameter_integers:=[2;2];parameter_strings:=[]|} parallel_integer_source=None.
Proof. vm_compute;reflexivity. Qed.
Example incorrect_loop_site_is_rejected : parallel_rewrite_source (parallel_request 1 2 2) parallel_integer_source=None.
Proof. vm_compute;reflexivity. Qed.
Definition no_parallel_separation := {|contract_scalars:=contract_scalars full_schema;
  contract_buffers:=contract_buffers full_schema;contract_separations:=[]|}.
Example a_serial_contract_does_not_imply_parallel_independence :
  parallel_integer_prepared no_parallel_separation 2 2=false.
Proof. vm_compute;reflexivity. Qed.
Example all_generated_identities_are_above_the_existing_range : parallel_generated_ids (function_source false)=
  [10%nat;11%nat;12%nat;13%nat;14%nat;15%nat;16%nat].
Proof. vm_compute;reflexivity. Qed.
Example the_proved_name_is_registered :
  option_map (source_extension_name _ _ _)
    (lookup_source_extension target selector full_schema (source_extension_registry target selector full_schema) "loop.parallelize")=Some "loop.parallelize".
Proof. vm_compute;reflexivity. Qed.

Definition parallel_floating_view:=NormalizedFloatingMemref Binary32 GlobalSpace [Some 4] NormalizedIdentity.
Definition parallel_floating_parameters := [(0%nat,parallel_floating_view);(1%nat,parallel_floating_view);(2%nat,NormalizedIndex)].
Definition parallel_floating_body:=region [(6%nat,NormalizedIndex)]
  (primitive "memref.load" [(0%nat,parallel_floating_view);(6%nat,NormalizedIndex)] [(7%nat,NormalizedFloating Binary32)]
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.cmpf"
    [(7%nat,NormalizedFloating Binary32);(5%nat,NormalizedFloating Binary32)] [(8%nat,NormalizedInteger 1 Signless)]
    [("predicate",FloatingAttribute (FloatingPredicate FloatOrderedLessEqual));("fastmath",FloatingAttribute (FloatingFastMath []))] 0))
  (primitive "arith.select" [(8%nat,NormalizedInteger 1 Signless);(5%nat,NormalizedFloating Binary32);(7%nat,NormalizedFloating Binary32)]
    [(9%nat,NormalizedFloating Binary32)]
  (primitive "memref.store" [(9%nat,NormalizedFloating Binary32);(1%nat,parallel_floating_view);(6%nat,NormalizedIndex)] []
    (NormalizedEnd (operation "scf.yield" [] [] [] 0)))))).
Definition parallel_floating_entry:=region parallel_floating_parameters
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(3%nat,NormalizedIndex)] [("value",IntegerLiteral 0 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(4%nat,NormalizedIndex)] [("value",IntegerLiteral 1 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(5%nat,NormalizedFloating Binary32)]
    [("value",FloatingAttribute (FloatingLiteral 0 (NormalizedFloating Binary32)))] 0))
  (NormalizedDo (NormalizedForInstruction (operation "scf.for" [(3%nat,NormalizedIndex);(2%nat,NormalizedIndex);(4%nat,NormalizedIndex)] [] [] 1)
    parallel_floating_body) (NormalizedEnd (operation "gpu.return" [] [] [] 0)))))).
Definition parallel_floating_function : normalized_function := {|function_operation:="gpu.func";function_symbol:="transport";
  function_parameters:=parallel_floating_parameters;function_returns:=[];function_workgroup:=[];function_private:=[];
  function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;function_extra_fields:=[];
  function_operands:=[];function_results:=[];function_body:=parallel_floating_entry|}.
Definition parallel_floating_source:=module_for_function parallel_floating_function.
Definition parallel_floating_selector : kernel_selector:={|selector_module:="device";selector_function:="transport"|}.
Definition parallel_floating_schema : input_contract_schema :=
  {|contract_scalars:=[{|scalar_argument:=2;scalar_lower:=0;scalar_upper:=4|}];
    contract_buffers:=[buffer 0 true false [full_region 0];buffer 1 false true []];contract_separations:=[(0%nat,1%nat)]|}.
Definition parallel_floating_values := [Kcert.Spec.ir.RuntimeBinding.FloatingMemrefBinding Binary32 (view 0);
  Kcert.Spec.ir.RuntimeBinding.FloatingMemrefBinding Binary32 (view 1);Kcert.Spec.ir.RuntimeBinding.ScalarBinding (Bits Index 4)].
Definition parallel_floating_target:=a100_floating_default_target "parallel-prototype-device".
Example unchanged_floating_body_uses_the_same_checked_premises :
  match intake_serial_source parallel_floating_target parallel_floating_source parallel_floating_selector parallel_floating_schema
    parallel_floating_values (entries 16) with
  | Some checked=>match prepare_parallel_source _ _ _ _ checked (parallel_request 3 2 2) with Some _=>true | None=>false end
  | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Definition parallel_integer_emission:=match parallel_integer_prototype 2 2 with
  | Some next=>print_normalized_module_checked next | None=>None end.
Definition parallel_floating_emission:=match parallel_rewrite_source (parallel_request 3 2 2) parallel_floating_source with
  | Some next=>print_normalized_module_checked next | None=>None end.
Example generated_dimension_queries_are_printed :
  match parallel_integer_emission,parallel_floating_emission with Some _,Some _=>true | _,_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example empty_length_has_no_active_iteration : ~grid_stride_iteration 16 8 0 (-1).
Proof. unfold grid_stride_iteration;lia. Qed.
Example boundary_iteration_has_one_owner : grid_stride_iteration 16 15 0 15.
Proof. unfold grid_stride_iteration;lia. Qed.
Example partial_last_round_has_one_owner : grid_stride_iteration 16 0 1 16.
Proof. unfold grid_stride_iteration;lia. Qed.

Definition prototype_allocation_cells (memory:byte_memory) (id:nat) := match memory id with
  | Some allocation=>Some (map (fun offset=>allocation_cells allocation (Z.of_nat offset)) (seq 0 16))
  | None=>None end.
Definition prototype_initialized_entries :=
  [entry 0 (allocation 256 16 false) 4096;entry 1 (allocation 512 16 true) 8192].
Definition prototype_collective_observation source shape n :=
  let plan:={|source_plan_shape:=shape;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|} in
  match prepare_source_invocation target source selector (source_launch_input plan (serial_input (values n) prototype_initialized_entries)) with
  | Returned prepared=>match run_binary_phase_schedule 1000%N (prepared_initial prepared) with
    | Returned (_, (final,_))=>if collective_finishedb final then
        Some (prototype_allocation_cells (collective_memory final) 0%nat,prototype_allocation_cells (collective_memory final) 1%nat)
      else None
    | _=>None end
  | _=>None end.
Definition parallel_integer_finite_observation grid block n:=match parallel_integer_prototype grid block with
  | Some next=>prototype_collective_observation next (parallel_shape grid block) n
  | None=>None end.
Definition serial_integer_finite_observation n:=prototype_collective_observation parallel_integer_source serial_launch_shape n.
Example actual_empty_collective_matches_the_serial_reference :
  parallel_integer_finite_observation 2 2 0=serial_integer_finite_observation 0 /\ serial_integer_finite_observation 0<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Example actual_one_element_collective_matches_the_serial_reference :
  parallel_integer_finite_observation 2 2 1=serial_integer_finite_observation 1 /\ serial_integer_finite_observation 1<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Example actual_partial_collective_matches_the_serial_reference :
  parallel_integer_finite_observation 2 2 3=serial_integer_finite_observation 3 /\ serial_integer_finite_observation 3<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Example actual_boundary_collective_matches_the_serial_reference :
  parallel_integer_finite_observation 2 2 4=serial_integer_finite_observation 4 /\ serial_integer_finite_observation 4<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Example actual_repeated_iterations_match_the_serial_reference :
  parallel_integer_finite_observation 1 2 4=serial_integer_finite_observation 4 /\ serial_integer_finite_observation 4<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Example actual_inactive_threads_match_the_serial_reference :
  parallel_integer_finite_observation 2 8 1=serial_integer_finite_observation 1 /\ serial_integer_finite_observation 1<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.


Definition parallel_integer_admitted_stage schema grid block :
    option {candidate:normalized_module & admitted_launch_source target candidate selector schema} :=
  match intake_serial_source target parallel_integer_source selector schema (values 2) (entries 16) with
  | Some checked=>match prepare_parallel_source _ _ _ _ checked (parallel_request 2 grid block) with
      | Some prepared=>Some (existT _ (mapped_next_source _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))
          (prepared_parallel_admitted _ _ _ _ _ _ prepared))
      | None=>None end
  | None=>None end.
Example integer_mapping_has_universal_collective_admission :
  match parallel_integer_admitted_stage full_schema 2 2 with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition parallel_floating_admitted_stage : option {candidate:normalized_module &
    admitted_launch_source parallel_floating_target candidate parallel_floating_selector parallel_floating_schema} :=
  match intake_serial_source parallel_floating_target parallel_floating_source parallel_floating_selector parallel_floating_schema
      parallel_floating_values (entries 16) with
  | Some checked=>match prepare_parallel_source _ _ _ _ checked (parallel_request 3 2 2) with
      | Some prepared=>Some (existT _ (mapped_next_source _ _ _ _ _ _ (parallel_mapped _ _ _ _ _ _ prepared))
          (prepared_parallel_admitted _ _ _ _ _ _ prepared))
      | None=>None end
  | None=>None end.
Example floating_mapping_has_the_same_universal_collective_admission :
  match parallel_floating_admitted_stage with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Definition parallel_registered_integer grid block :=
  match intake_serial_source target parallel_integer_source selector full_schema (values 2) (entries 16) with
  | Some checked=>match source_stage_apply _ _ _ _ _ (initial_source_stage _ _ _ _ checked)
      {|source_proposal_generation:=0;source_proposal_request:={|requested_pass:="loop.parallelize";
        requested_version:=1;requested_stage:=NormalizedGpuStage;requested_parameters:=parallel_request 2 grid block|}|} with
      | ExtensionAccepted next=>Some (stage_source _ _ _ _ _ next,stage_generation _ _ _ _ _ next)
      | ExtensionRejected _=>None end
  | None=>None end.
Example registered_parallel_integer_is_the_actual_rewrite : parallel_registered_integer 2 2=
  option_map (fun next=>(next,1%nat)) (parallel_integer_prototype 2 2).
Proof. vm_compute;reflexivity. Qed.
Example the_registered_integer_mapping_is_accepted : parallel_registered_integer 2 2<>None.
Proof. vm_compute;discriminate. Qed.
Example registered_block_overflow_is_rejected : parallel_registered_integer 1 2048=None.
Proof. vm_compute;reflexivity. Qed.
