(** Complete modeled barrier execution with two virtual participants per thread. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier PhaseSchedule.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedThreadSetup coarsen.CoarsenedMemberCall affine.LaunchDimensionConstants coarsen.CoarsenedPhaseProgram.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition planned_xyz x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition planned_source_shape:launch_shape:={|launch_grid:=planned_xyz 1 1 1;launch_block:=planned_xyz 4 1 1|}.
Definition planned_target_shape:=coarsened_launch 2 planned_source_shape.
Definition planned_context shape tid:launch_context:={|context_launch:=shape;context_block_coordinates:=planned_xyz 0 0 0;context_thread_coordinates:=planned_xyz tid 0 0|}.
Definition planned_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition planned_view allocation space:memref_descriptor:={|view_allocation:=allocation;view_element:=Store32;view_space:=space;
 view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition planned_env:runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding(planned_view 0 WorkgroupSpace))
 |3%nat=>Some(MemrefBinding(planned_view 1 GlobalSpace))
 |8%nat=>Some(ScalarBinding(Bits(Integer W1)1))|_=>None end.
Definition planned_allocation domain:byte_allocation:={|allocation_domain:=domain;allocation_base:=0;allocation_size:=16;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition planned_memory:byte_memory:=fun id=>match id with
 |0%nat=>Some(planned_allocation(WorkgroupDomain 0))|1%nat=>Some(planned_allocation GlobalDomain)|_=>None end.
Definition planned_query kind:gpu_identity_operation:={|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;
 identity_operands:=[];identity_properties:=[]|}.
Definition planned_prefix:=[GpuIdentityInstruction 1(planned_query GpuThreadId)[];
 GpuIdentityInstruction 2(planned_query GpuBlockDim)[];
 ScalarInstruction 4{|scalar_instruction:=Constant 42;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[];
 ScalarInstruction 6{|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;scalar_properties:=[]|}[1]%nat;
 ScalarInstruction 7{|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}[4;6]%nat].
Definition planned_pre:=RegionDo(StoreInstruction 0 7[1]%nat)(RegionEnd YieldExit[]).
Definition planned_post:=RegionDo(LoadInstruction 5 0[1]%nat)(RegionDo(StoreInstruction 3 5[1]%nat)(RegionEnd YieldExit[])).
Definition planned_barrier:barrier_operation:={|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition planned_source_call body:=IfInstruction 8[][](fold_right RegionDo body planned_prefix)(RegionEnd YieldExit[]).
Definition planned_source_program:=RegionDo(planned_source_call planned_pre)
 (RegionDo(BarrierInstruction planned_barrier[])(RegionDo(planned_source_call planned_post)(RegionEnd ReturnExit[]))).
Definition planned_target_call member body:=IfInstruction 8[][]
 (fold_right RegionDo
  (RegionDo(coarsened_member_call planned_source_shape 104 105 8 planned_prefix body)(RegionEnd YieldExit[]))
  (coarsened_thread_setup 2 member 100++[ScalarInstruction 105(launch_index_constant 0)[]]))(RegionEnd YieldExit[]).
Definition planned_target_program:=RegionDo(planned_target_call 0 planned_pre)
 (RegionDo(planned_target_call 1 planned_pre)(RegionDo(BarrierInstruction planned_barrier[])
 (RegionDo(planned_target_call 0 planned_post)(RegionDo(planned_target_call 1 planned_post)(RegionEnd ReturnExit[]))))).
Definition planned_participants shape tids:=map(fun tid=>{|participant_context:=planned_context shape tid;participant_environment:=planned_env|})tids.
Definition planned_settings shape:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=planned_config|}.
Definition planned_schedule shape tids program:=bind_execution
 (initialize_barriers(planned_settings shape)a100_barrier_capabilities program(planned_participants shape tids)planned_memory)
 (run_phase_schedule 600).
Definition planned_observation shape tids program:=bind_execution(planned_schedule shape tids program)(fun '(_,(final,_))=>
 match phase_choice final with Some _=>Exhausted|None=>
 bind_execution(eval_byte_load Index64 planned_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 0 Store32)(fun a=>
 bind_execution(eval_byte_load Index64 planned_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 4 Store32)(fun b=>
 bind_execution(eval_byte_load Index64 planned_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 8 Store32)(fun c=>
 bind_execution(eval_byte_load Index64 planned_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 12 Store32)(fun d=>
 Returned([a;b;c;d],map publication_occurrence(collective_publications final))))))end).

Definition planned_source:coarsened_phase_source:={|
 coarsened_phase_setup:=planned_prefix;
 coarsened_phase_before:=[StoreInstruction 0 7[1]%nat];
 coarsened_phase_barrier:=planned_barrier;
 coarsened_phase_after:=RegionDo(LoadInstruction 5 0[1]%nat)(RegionDo(StoreInstruction 3 5[1]%nat)(RegionEnd ReturnExit[]))|}.
Definition planned_checked factor bound parameters source:=match certify_coarsened_phase_plan a100_launch_limits factor planned_source_shape bound parameters source with Some _=>true|None=>false end.
Example source_phase_plan_is_checked_from_finite_fields:
 planned_checked 2 100[0;3;8]%nat planned_source=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_grouped_program_completes_all_outputs_and_one_barrier:
 planned_observation planned_target_shape[0;1](coarsened_phase_program 2 planned_source_shape 100 planned_source)=
 Returned(map(fun value=>Bits(Integer W32)value)[42;43;44;45],[{|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|}]).
Proof. vm_compute;reflexivity. Qed.
Example generated_candidate_matches_its_immutable_source_phase:
 planned_observation planned_target_shape[0;1](coarsened_phase_program 2 planned_source_shape 100 planned_source)=
 planned_observation planned_source_shape[0;1;2;3](coarsened_phase_source_region planned_source).
Proof. vm_compute;reflexivity. Qed.
Example generated_candidate_is_independent_of_physical_participant_order:
 planned_observation planned_target_shape[1;0](coarsened_phase_program 2 planned_source_shape 100 planned_source)=
 planned_observation planned_target_shape[0;1](coarsened_phase_program 2 planned_source_shape 100 planned_source).
Proof. vm_compute;reflexivity. Qed.
Example incomplete_member_groups_are_rejected_by_the_plan:
 planned_checked 3 100[0;3;8]%nat planned_source=false.
Proof. vm_compute;reflexivity. Qed.
Example generated_ssa_cannot_overlap_a_source_parameter:
 planned_checked 2 100[0;3;100]%nat planned_source=false.
Proof. vm_compute;reflexivity. Qed.
Example post_barrier_use_of_a_pre_barrier_result_is_rejected:
 planned_checked 2 100[0;3;8]%nat{|coarsened_phase_setup:=planned_prefix;
 coarsened_phase_before:=[ScalarInstruction 9{|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[]];
 coarsened_phase_barrier:=planned_barrier;coarsened_phase_after:=RegionDo(StoreInstruction 3 9[1]%nat)(RegionEnd ReturnExit[])|}=false.
Proof. vm_compute;reflexivity. Qed.
Example additional_collectives_are_rejected_by_the_segment_checker:
 planned_checked 2 100[0;3;8]%nat{|coarsened_phase_setup:=planned_prefix;
 coarsened_phase_before:=[BarrierInstruction planned_barrier[]];coarsened_phase_barrier:=planned_barrier;
 coarsened_phase_after:=coarsened_phase_after planned_source|}=false.
Proof. vm_compute;reflexivity. Qed.
Example a_nonvoid_source_return_is_rejected:
 planned_checked 2 100[0;3;8]%nat{|coarsened_phase_setup:=planned_prefix;coarsened_phase_before:=coarsened_phase_before planned_source;
 coarsened_phase_barrier:=planned_barrier;coarsened_phase_after:=RegionEnd ReturnExit[7]%nat|}=false.
Proof. vm_compute;reflexivity. Qed.
Example a_top_level_yield_cannot_replace_the_source_kernel_return:
 planned_checked 2 100[0;3;8]%nat{|coarsened_phase_setup:=planned_prefix;coarsened_phase_before:=coarsened_phase_before planned_source;
 coarsened_phase_barrier:=planned_barrier;coarsened_phase_after:=RegionEnd YieldExit[]|}=false.
Proof. vm_compute;reflexivity. Qed.
From Kcert.Analyses Require Import coarsen.CoarsenedPhaseDecode.
Example candidate_is_derived_from_the_immutable_source_region:
 coarsened_source_candidate a100_launch_limits 2 planned_source_shape 100[0;3;8]%nat(coarsened_phase_source_region planned_source)=
 Some(coarsened_phase_program 2 planned_source_shape 100 planned_source).
Proof. vm_compute;reflexivity. Qed.
Example source_derived_candidate_completes_the_full_modeled_kernel:
 match coarsened_source_candidate a100_launch_limits 2 planned_source_shape 100[0;3;8]%nat(coarsened_phase_source_region planned_source)with
 |Some candidate=>planned_observation planned_target_shape[0;1]candidate|None=>Unsupported "source phase refused"end=
 Returned(map(fun value=>Bits(Integer W32)value)[42;43;44;45],[{|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|}]).
Proof. vm_compute;reflexivity. Qed.
Example source_without_a_barrier_has_no_grouped_phase_candidate:
 coarsened_source_candidate a100_launch_limits 2 planned_source_shape 100[0;3;8]%nat(RegionEnd ReturnExit[])=None.
Proof. vm_compute;reflexivity. Qed.
Example malformed_barrier_operands_are_refused_before_phase_construction:
 coarsened_source_candidate a100_launch_limits 2 planned_source_shape 100[0;3;8]%nat
 (RegionDo(BarrierInstruction planned_barrier[8]%nat)(RegionEnd ReturnExit[]))=None.
Proof. vm_compute;reflexivity. Qed.
Example source_decoding_preserves_the_checked_phase_description:
 match certify_source_coarsened_phase a100_launch_limits 2 planned_source_shape 100[0;3;8]%nat(coarsened_phase_source_region planned_source)with
 |Some checked=>checked_source_phase _ _ _ _ _ _ checked=planned_source|None=>False end.
Proof. vm_compute;reflexivity. Qed.

From Kcert.Analyses Require Import coarsen.CoarsenedPhaseMemberExecution scheduling.WorkgroupMemoryContext base.BoundedEnvironment base.BoundedBindingDomain.
Definition planned_generated_parent:runtime_environment:=fun id=>
 if Nat.eqb id 100 then Some(ScalarBinding(Bits(Integer W1)1))else planned_env id.
Example generated_member_runs_the_virtual_thread_and_restores_its_parent:
 bind_execution(eval_instruction_in_context Index64 planned_config
 (PhysicalContext a100_launch_limits(planned_context planned_target_shape 0))1000
 (eval_region_in_context 1000 Index64 planned_config(PhysicalContext a100_launch_limits(planned_context planned_target_shape 0)))
 (coarsened_phase_member 2 planned_source_shape 100 1 planned_prefix planned_pre)planned_generated_parent planned_memory)
 (fun '(local,final)=>bind_execution(eval_byte_load Index64 planned_config{|context_block:=0;context_thread:=0|}final 0 4 Store32)
 (fun value=>Returned(value,local 1%nat,local 100%nat)))=
 Returned(Bits(Integer W32)43,None,Some(ScalarBinding(Bits(Integer W1)1))).
Proof. vm_compute;reflexivity. Qed.
Example generated_member_completion_follows_from_any_complete_source_segment:
 forall source_fuel final,
 eval_region_in_context source_fuel Index64 planned_config
 (PhysicalContext a100_launch_limits(planned_context planned_source_shape 1))YieldExit[]
 (fold_right RegionDo planned_pre planned_prefix)planned_env planned_memory=Returned([],final)->
 exists fuel,eval_instruction_in_context Index64 planned_config
 (PhysicalContext a100_launch_limits(planned_context planned_target_shape 0))fuel
 (eval_region_in_context fuel Index64 planned_config(PhysicalContext a100_launch_limits(planned_context planned_target_shape 0)))
 (coarsened_phase_member 2 planned_source_shape 100 1 planned_prefix planned_pre)planned_generated_parent planned_memory=
 Returned(planned_generated_parent,final)/\memory_nonprivate_domains final.
Proof.
 intros source_fuel final Source.
 eapply(coarsened_phase_member_complete source_fuel 100 a100_launch_limits 2 planned_source_shape
 (planned_context planned_target_shape 0)1 planned_prefix planned_pre planned_config planned_env planned_generated_parent
 planned_memory final).
 - constructor;vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - cbn;lia.
 - intros id Above;unfold planned_generated_parent.
   assert(Different:Nat.eqb id 100=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;unfold planned_env.
   do 9(destruct id as[|id];[lia|]);reflexivity.
 - intros id Below;unfold planned_generated_parent.
   assert(Different:Nat.eqb id 100=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - intros id allocation Lookup;unfold planned_memory in Lookup.
   destruct id as[|[|id]];try discriminate;injection Lookup as <-;exact I.
 - exact Source.
Qed.

From Kcert.Analyses Require Import coarsen.CoarsenedPhaseCallsExecution execution.GroupedExecutionFold.
Definition planned_virtual_pre_step:=coarsened_virtual_segment_step 1000 a100_launch_limits 2 planned_source_shape
 (planned_context planned_target_shape 0)planned_config planned_prefix planned_pre(fun _=>planned_env).
Definition planned_first_pair_values memory:=
 bind_execution(eval_byte_load Index64 planned_config{|context_block:=0;context_thread:=0|}memory 0 0 Store32)(fun first=>
 bind_execution(eval_byte_load Index64 planned_config{|context_block:=0;context_thread:=0|}memory 0 4 Store32)(fun second=>Returned[first;second])).
Example complete_virtual_range_publishes_distinct_source_values:
 bind_execution(execute_participant_range planned_virtual_pre_step 2 0 planned_memory)planned_first_pair_values=
 Returned[Bits(Integer W32)42;Bits(Integer W32)43].
Proof. vm_compute;reflexivity. Qed.
Example generated_member_sequence_matches_the_complete_virtual_range:
 bind_execution(eval_region_in_context 2000 Index64 planned_config
 (PhysicalContext a100_launch_limits(planned_context planned_target_shape 0))YieldExit[]
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_member_calls 2 planned_source_shape 100 planned_source planned_pre))
 planned_generated_parent planned_memory)(fun '(_,final)=>planned_first_pair_values final)=
 bind_execution(execute_participant_range planned_virtual_pre_step 2 0 planned_memory)planned_first_pair_values.
Proof. vm_compute;reflexivity. Qed.
