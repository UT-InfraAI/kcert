(** A distinct eight-lane protocol exercises the actual publication scheduler.
    K=0 still publishes both typed words for every capacity participant. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace Progress.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValuePrefix correspondence.OwnedOriginalEntryAgreement mapping.RectangularPrefixBindings.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanCollectiveControl.
From Kcert.Analyses Require Import boolean.CheckedBooleanCollectiveAdmission.
Import ListNotations.
Definition returned{A}(outcome:execution_outcome A):bool:=match outcome with Returned _=>true|_=>false end.
Definition eight_shape:launch_shape:={|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=8;dim_y:=1;dim_z:=1|}|}.
Definition eight_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=eight_shape;settings_memory:=a100_byte_memory_config|}.
Definition eight_physical lane:launch_context:={|context_launch:=eight_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};context_thread_coordinates:={|dim_x:=lane;dim_y:=0;dim_z:=0|}|}.
Definition eight_partial:memref_descriptor:={|view_allocation:=100;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[8];view_strides:=[1]|}.
Definition eight_flag:memref_descriptor:={|view_allocation:=101;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[8];view_strides:=[1]|}.
Definition eight_holes base:byte_allocation:={|allocation_domain:=WorkgroupDomain 0;allocation_base:=base;allocation_size:=32;allocation_live:=true;
 allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition eight_memory:byte_memory:=fun id=>if Nat.eqb id 100 then Some(eight_holes 4096)else if Nat.eqb id 101 then Some(eight_holes 4128)else None.
Definition eight_environment:runtime_environment:=fun id=>
 if Nat.eqb id 0 then Some(ScalarBinding(Bits Index 0))else
 if Nat.eqb id 1 then Some(ScalarBinding(Bits Index 8))else
 if Nat.eqb id 2 then Some(FloatingBinding(FloatBits Binary32 0))else
 if Nat.eqb id 3 then Some(ScalarBinding(Bits(Integer W1)1))else
 if Nat.eqb id 10 then Some(FloatingMemrefBinding Binary32 eight_partial)else
 if Nat.eqb id 11 then Some(MemrefBinding eight_flag)else None.
Definition eight_facts:admission_facts:=[(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 8 9);(2%nat,AdmissionFloating Binary32);
 (3%nat,AdmissionScalar(Integer W1));(10%nat,AdmissionFloatingView Binary32 8 false true);(11%nat,AdmissionView Store32 8 false true)].
Definition eight_barrier:barrier_operation:={|barrier_site:=42;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition eight_syntax local following:boolean_block_protocol_syntax:={|
 protocol_setup:=[generated_identity_instruction GpuThreadId 4];protocol_partial_view_id:=10;protocol_flag_view_id:=11;protocol_tid_id:=4;
 protocol_upper_id:=0;protocol_stride_id:=1;protocol_induction_id:=5;protocol_partial_argument:=6;protocol_validity_argument:=7;
 protocol_partial_initial:=2;protocol_validity_initial:=3;protocol_partial_result:=8;protocol_validity_result:=9;protocol_flag_word_result:=12;
 protocol_local_body:=local;protocol_barrier:=eight_barrier;protocol_post:=following|}.
Definition eight_protocol:=eight_syntax(RegionEnd YieldExit[6%nat;7%nat])(RegionEnd ReturnExit[]).
Definition eight_body:=boolean_protocol_source eight_protocol.
Definition eight_checked:=certify_boolean_block_protocol Index64(launch_context_scope eight_shape)(certify_contextual_value_instruction Index64 eight_shape)
 eight_facts eight_body[]eight_protocol.
Example distinct_eight_lane_factory_accepts:match eight_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition eight_participants:=map(fun lane=>{|participant_context:=eight_physical(Z.of_nat lane);participant_environment:=eight_environment|})(seq 0 8).
Definition eight_initialized:=initialize_barriers eight_settings a100_barrier_capabilities eight_body eight_participants eight_memory.
Example actual_full_eight_lane_initializer_accepts:returned eight_initialized=true.
Proof. vm_compute;reflexivity. Qed.
Definition eight_before_release_schedule:=flat_map(fun lane=>repeat(AdvanceThread lane)6)(seq 0 8).
Definition eight_complete_schedule:=eight_before_release_schedule++[ReleaseBlock 0]++map AdvanceThread(seq 0 8).
Definition eight_complete:=bind_execution eight_initialized(run_trace eight_complete_schedule).
Example actual_zero_k_complete_pool_finishes:match eight_complete with Returned(state,_)=>collective_finishedb state|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_zero_k_release_covers_all_capacity_lanes:match eight_complete with
 |Returned(state,_)=>map(fun publication=>length(publication_participants publication))(collective_publications state)|_=>[]end=[8%nat].
Proof. vm_compute;reflexivity. Qed.
Definition eight_load memory view lane:=eval_runtime_memref_load Index64 a100_byte_memory_config {|context_block:=0;context_thread:=0|}memory view[Bits Index lane].
Example scratch_has_no_initial_read_evidence:returned(eight_load eight_memory(MemrefBinding eight_flag)0)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_release_initializes_all_boolean_words:match eight_complete with
 |Returned(state,_)=>map(fun lane=>eight_load(collective_memory state)(MemrefBinding eight_flag)(Z.of_nat lane))(seq 0 8)
 |_=>[]end=repeat(Returned(ScalarBinding(Bits(Integer W32)1)))8.
Proof. vm_compute;reflexivity. Qed.
Example actual_release_initializes_all_zero_fp32_partials:match eight_complete with
 |Returned(state,_)=>map(fun lane=>eight_load(collective_memory state)(FloatingMemrefBinding Binary32 eight_partial)(Z.of_nat lane))(seq 0 8)
 |_=>[]end=repeat(Returned(FloatingBinding(FloatBits Binary32 0)))8.
Proof. vm_compute;reflexivity. Qed.
Example actual_release_cannot_omit_other_capacity_lanes:match bind_execution eight_initialized(run_trace(repeat(AdvanceThread 0)6++[ReleaseBlock 0]))with
 |Blocked _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example incomplete_participant_initializer_refuses:returned(initialize_barriers eight_settings a100_barrier_capabilities eight_body(firstn 7 eight_participants)eight_memory)=false.
Proof. vm_compute;reflexivity. Qed.
Definition eight_nested_barrier:=eight_syntax(RegionDo(BarrierInstruction eight_barrier[])(RegionEnd YieldExit[6%nat;7%nat]))(RegionEnd ReturnExit[]).
Example finite_factory_refuses_local_barrier:match certify_boolean_block_protocol Index64(launch_context_scope eight_shape)(certify_contextual_value_instruction Index64 eight_shape)
 eight_facts(boolean_protocol_source eight_nested_barrier)[]eight_nested_barrier with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition eight_extra_barrier:=eight_syntax(RegionEnd YieldExit[6%nat;7%nat])(RegionDo(BarrierInstruction eight_barrier[])(RegionEnd ReturnExit[])).
Example finite_factory_refuses_post_barrier:match certify_boolean_block_protocol Index64(launch_context_scope eight_shape)(certify_contextual_value_instruction Index64 eight_shape)
 eight_facts(boolean_protocol_source eight_extra_barrier)[]eight_extra_barrier with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
