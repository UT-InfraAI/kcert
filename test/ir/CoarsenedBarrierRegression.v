(** Complete modeled barrier execution with two virtual participants per thread. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier PhaseSchedule.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedThreadSetup coarsen.CoarsenedMemberCall affine.LaunchDimensionConstants.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition grouped_xyz x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition grouped_source_shape:launch_shape:={|launch_grid:=grouped_xyz 1 1 1;launch_block:=grouped_xyz 4 1 1|}.
Definition grouped_target_shape:=coarsened_launch 2 grouped_source_shape.
Definition grouped_context shape tid:launch_context:={|context_launch:=shape;context_block_coordinates:=grouped_xyz 0 0 0;context_thread_coordinates:=grouped_xyz tid 0 0|}.
Definition grouped_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition grouped_view allocation space:memref_descriptor:={|view_allocation:=allocation;view_element:=Store32;view_space:=space;
 view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition grouped_env:runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding(grouped_view 0 WorkgroupSpace))
 |3%nat=>Some(MemrefBinding(grouped_view 1 GlobalSpace))
 |8%nat=>Some(ScalarBinding(Bits(Integer W1)1))|_=>None end.
Definition grouped_allocation domain:byte_allocation:={|allocation_domain:=domain;allocation_base:=0;allocation_size:=16;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition grouped_memory:byte_memory:=fun id=>match id with
 |0%nat=>Some(grouped_allocation(WorkgroupDomain 0))|1%nat=>Some(grouped_allocation GlobalDomain)|_=>None end.
Definition grouped_query kind:gpu_identity_operation:={|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;
 identity_operands:=[];identity_properties:=[]|}.
Definition grouped_prefix:=[GpuIdentityInstruction 1(grouped_query GpuThreadId)[];
 GpuIdentityInstruction 2(grouped_query GpuBlockDim)[];
 ScalarInstruction 4{|scalar_instruction:=Constant 42;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[];
 ScalarInstruction 6{|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;scalar_properties:=[]|}[1]%nat;
 ScalarInstruction 7{|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}[4;6]%nat].
Definition grouped_pre:=RegionDo(StoreInstruction 0 7[1]%nat)(RegionEnd YieldExit[]).
Definition grouped_post:=RegionDo(LoadInstruction 5 0[1]%nat)(RegionDo(StoreInstruction 3 5[1]%nat)(RegionEnd YieldExit[])).
Definition grouped_barrier:barrier_operation:={|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition grouped_source_call body:=IfInstruction 8[][](fold_right RegionDo body grouped_prefix)(RegionEnd YieldExit[]).
Definition grouped_source_program:=RegionDo(grouped_source_call grouped_pre)
 (RegionDo(BarrierInstruction grouped_barrier[])(RegionDo(grouped_source_call grouped_post)(RegionEnd ReturnExit[]))).
Definition grouped_target_call member body:=IfInstruction 8[][]
 (fold_right RegionDo
  (RegionDo(coarsened_member_call grouped_source_shape 104 105 8 grouped_prefix body)(RegionEnd YieldExit[]))
  (coarsened_thread_setup 2 member 100++[ScalarInstruction 105(launch_index_constant 0)[]]))(RegionEnd YieldExit[]).
Definition grouped_target_program:=RegionDo(grouped_target_call 0 grouped_pre)
 (RegionDo(grouped_target_call 1 grouped_pre)(RegionDo(BarrierInstruction grouped_barrier[])
 (RegionDo(grouped_target_call 0 grouped_post)(RegionDo(grouped_target_call 1 grouped_post)(RegionEnd ReturnExit[]))))).
Definition grouped_participants shape tids:=map(fun tid=>{|participant_context:=grouped_context shape tid;participant_environment:=grouped_env|})tids.
Definition grouped_settings shape:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=grouped_config|}.
Definition grouped_schedule shape tids program:=bind_execution
 (initialize_barriers(grouped_settings shape)a100_barrier_capabilities program(grouped_participants shape tids)grouped_memory)
 (run_phase_schedule 600).
Definition grouped_observation shape tids program:=bind_execution(grouped_schedule shape tids program)(fun '(_,(final,_))=>
 match phase_choice final with Some _=>Exhausted|None=>
 bind_execution(eval_byte_load Index64 grouped_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 0 Store32)(fun a=>
 bind_execution(eval_byte_load Index64 grouped_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 4 Store32)(fun b=>
 bind_execution(eval_byte_load Index64 grouped_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 8 Store32)(fun c=>
 bind_execution(eval_byte_load Index64 grouped_config{|context_block:=0;context_thread:=0|}(collective_memory final)1 12 Store32)(fun d=>
 Returned([a;b;c;d],map publication_occurrence(collective_publications final))))))end).
Example original_four_participant_kernel_completes_one_barrier:
 grouped_observation grouped_source_shape[0;1;2;3]grouped_source_program=
 Returned(map(fun value=>Bits(Integer W32)value)[42;43;44;45],[{|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|}]).
Proof. vm_compute;reflexivity. Qed.
Example two_physical_threads_complete_both_publications_before_one_barrier:
 grouped_observation grouped_target_shape[0;1]grouped_target_program=
 Returned(map(fun value=>Bits(Integer W32)value)[42;43;44;45],[{|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|}]).
Proof. vm_compute;reflexivity. Qed.
Example coarsened_complete_kernel_preserves_all_output_words_and_barrier_occurrence:
 grouped_observation grouped_source_shape[0;1;2;3]grouped_source_program=
 grouped_observation grouped_target_shape[0;1]grouped_target_program.
Proof. vm_compute;reflexivity. Qed.
Example reversing_physical_participant_order_preserves_the_complete_observation:
 grouped_observation grouped_target_shape[1;0]grouped_target_program=
 grouped_observation grouped_target_shape[0;1]grouped_target_program.
Proof. vm_compute;reflexivity. Qed.
Example missing_physical_participant_cannot_be_replaced_by_two_virtual_members:
 initialize_barriers(grouped_settings grouped_target_shape)a100_barrier_capabilities grouped_target_program
 (grouped_participants grouped_target_shape[0])grouped_memory=Unsupported "incomplete block participants".
Proof. vm_compute;reflexivity. Qed.
