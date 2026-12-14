(** Virtual participants retain query values and shared-memory visibility. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix coarsen.CoarsenedLaunch coarsen.CoarsenedIndexArithmetic coarsen.CoarsenedThreadSetup coarsen.CoarsenedQueryTransport scheduling.WorkgroupMemoryContext.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition coarsen_xyz x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition coarsen_original:launch_shape:={|launch_grid:=coarsen_xyz 512 2 1;launch_block:=coarsen_xyz 256 1 1|}.
Definition coarsen_physical:launch_context:={|context_launch:=coarsened_launch 2 coarsen_original;
 context_block_coordinates:=coarsen_xyz 3 1 0;context_thread_coordinates:=coarsen_xyz 7 0 0|}.
Definition coarsen_virtual member:=coarsened_virtual_context 2 coarsen_original coarsen_physical member.
Definition checked_launch factor shape:=match certify_coarsened_launch a100_launch_limits factor shape with Some _=>true|None=>false end.
Example coarsened_launch_has_half_the_threads_and_the_same_grid:
 checked_launch 2 coarsen_original=true/\coarsened_launch 2 coarsen_original=
 {|launch_grid:=coarsen_xyz 512 2 1;launch_block:=coarsen_xyz 128 1 1|}.
Proof. vm_compute;split;reflexivity. Qed.
Example partial_and_empty_participant_groups_are_rejected:
 map(fun factor=>checked_launch factor coarsen_original)[0;1;3;512]=[false;false;false;false].
Proof. vm_compute;reflexivity. Qed.
Example multidimensional_thread_blocks_are_rejected:
 checked_launch 2{|launch_grid:=coarsen_xyz 512 1 1;launch_block:=coarsen_xyz 128 2 1|}=false.
Proof. vm_compute;reflexivity. Qed.
Example both_virtual_members_are_valid_source_participants:
 [check_launch_context a100_launch_limits(coarsen_virtual 0);check_launch_context a100_launch_limits(coarsen_virtual 1)]=[Returned tt;Returned tt].
Proof. vm_compute;reflexivity. Qed.
Example physical_and_member_coordinates_are_recovered:
 coarsened_physical_context 2 coarsen_original(coarsen_virtual 1)=coarsen_physical/\
 coarsened_context_member 2(coarsen_virtual 1)=1.
Proof. vm_compute;split;reflexivity. Qed.
Example last_physical_thread_covers_the_last_two_virtual_threads:
 let physical:={|context_launch:=coarsened_launch 2 coarsen_original;context_block_coordinates:=coarsen_xyz 511 1 0;
 context_thread_coordinates:=coarsen_xyz 127 0 0|}in
 map(fun member=>dim_x(context_thread_coordinates(coarsened_virtual_context 2 coarsen_original physical member)))[0;1]=[254;255].
Proof. vm_compute;reflexivity. Qed.
Definition coarsen_empty_env:runtime_environment:=fun _=>None.
Definition actual_virtual_index member:=match eval_pure_prefix Index64(PhysicalContext a100_launch_limits coarsen_physical)
 (coarsened_thread_setup 2 member 100)coarsen_empty_env with
 |Returned after=>after 104%nat|_=>None end.
Example generated_ssa_setup_computes_both_virtual_indices:
 [actual_virtual_index 0;actual_virtual_index 1]=[Some(ScalarBinding(Bits Index 14));Some(ScalarBinding(Bits Index 15))].
Proof. vm_compute;reflexivity. Qed.
Definition coarsen_query kind axis:gpu_identity_operation:={|identity_kind:=kind;identity_axis:=axis;
 identity_result:=Index;identity_operands:=[];identity_properties:=[]|}.
Definition coarsen_query_env:runtime_environment:=fun id=>match id with
 |100%nat=>Some(ScalarBinding(Bits Index 15))|101%nat=>Some(ScalarBinding(Bits Index 0))|_=>None end.
Definition rewritten_query_value kind axis:=match eval_pure_instruction Index64(PhysicalContext a100_launch_limits coarsen_physical)
 (coarsened_identity_instruction coarsen_original 100 101 1(coarsen_query kind axis))coarsen_query_env with
 |Returned after=>after 1%nat|_=>None end.
Example rewritten_queries_retain_virtual_values_for_all_kinds_and_axes:
 map(fun kind=>map(rewritten_query_value kind)[AxisX;AxisY;AxisZ])[GpuThreadId;GpuBlockId;GpuBlockDim;GpuGridDim]=
 map(map(fun value=>Some(ScalarBinding(Bits Index value))))[[15;0;0];[3;1;0];[256;1;1];[512;2;1]].
Proof. vm_compute;reflexivity. Qed.
Example virtual_and_physical_threads_have_the_same_block_owner:
 context_block(physical_access_context(coarsen_virtual 1))=context_block(physical_access_context coarsen_physical)/\
 context_thread(physical_access_context(coarsen_virtual 1))<>context_thread(physical_access_context coarsen_physical).
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Definition coarsen_memory_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition coarsen_allocation domain:byte_allocation:={|allocation_domain:=domain;allocation_base:=0;allocation_size:=16;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>Some 0|}.
Definition coarsen_memory domain:byte_memory:=fun id=>if Nat.eqb id 0 then Some(coarsen_allocation domain)else None.
Definition coarsen_block:=context_block(physical_access_context coarsen_physical).
Example source_shared_publication_is_visible_to_the_coarsened_thread:
 bind_execution(eval_byte_store Index64 coarsen_memory_config(physical_access_context(coarsen_virtual 1))
 (coarsen_memory(WorkgroupDomain coarsen_block))0 0 Store32(Bits(Integer W32)42))
 (fun memory=>eval_byte_load Index64 coarsen_memory_config(physical_access_context coarsen_physical)memory 0 0 Store32)=Returned(Bits(Integer W32)42).
Proof. vm_compute;reflexivity. Qed.
Example shared_half_bits_retain_the_nan_payload:
 bind_execution(eval_byte_store Index64 coarsen_memory_config(physical_access_context coarsen_physical)
 (coarsen_memory(WorkgroupDomain coarsen_block))0 0 Store16(Bits(Integer W16)32341))
 (fun memory=>eval_byte_load Index64 coarsen_memory_config(physical_access_context(coarsen_virtual 1))memory 0 0 Store16)=Returned(Bits(Integer W16)32341).
Proof. vm_compute;reflexivity. Qed.
Example another_block_cannot_read_the_shared_allocation:
 eval_byte_load Index64 coarsen_memory_config{|context_block:=0;context_thread:=7|}
 (coarsen_memory(WorkgroupDomain coarsen_block))0 0 Store32=Undefined "invalid byte read".
Proof. vm_compute;reflexivity. Qed.
Example private_allocation_shows_why_private_state_is_excluded:
 let memory:=coarsen_memory(PrivateDomain coarsen_block 15)in
 eval_byte_load Index64 coarsen_memory_config(physical_access_context(coarsen_virtual 1))memory 0 0 Store32=Returned(Bits(Integer W32)0)/\
 eval_byte_load Index64 coarsen_memory_config(physical_access_context coarsen_physical)memory 0 0 Store32=Undefined "invalid byte read".
Proof. vm_compute;split;reflexivity. Qed.
From Kcert.Spec.ir Require Import ScalarOps.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Analyses Require Import coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall execution.StructuredBodyCorrespondence.
Definition coarsen_publication_prefix:=
 [GpuIdentityInstruction 1(coarsen_query GpuThreadId AxisX)[];
  GpuIdentityInstruction 2(coarsen_query GpuBlockDim AxisX)[];
  ScalarInstruction 4{|scalar_instruction:=Constant 42;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[]].
Definition coarsen_publication_body:=RegionDo(StoreInstruction 0 4[1]%nat)(RegionEnd YieldExit[]).
Definition coarsen_scratch_view:memref_descriptor:={|view_allocation:=0;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[256];view_strides:=[1]|}.
Definition coarsen_publication_env:runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding coarsen_scratch_view)
 |100%nat=>Some(ScalarBinding(Bits Index 14))|101%nat=>Some(ScalarBinding(Bits Index 15))
 |102%nat=>Some(ScalarBinding(Bits Index 0))|103%nat=>Some(ScalarBinding(Bits(Integer W1)1))|_=>None end.
Definition coarsen_scratch_allocation:byte_allocation:={|allocation_domain:=WorkgroupDomain coarsen_block;allocation_base:=0;allocation_size:=1024;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>Some 0|}.
Definition coarsen_scratch_memory:byte_memory:=fun id=>if Nat.eqb id 0 then Some coarsen_scratch_allocation else None.
Definition coarsen_two_publications:=RegionDo
 (coarsened_member_call coarsen_original 100 102 103 coarsen_publication_prefix coarsen_publication_body)
 (RegionDo(coarsened_member_call coarsen_original 101 102 103 coarsen_publication_prefix coarsen_publication_body)(RegionEnd YieldExit[])).
Definition coarsen_read_publications(outcome:execution_outcome runtime_region_result):=bind_execution outcome(fun '(_,memory)=>
 bind_execution(eval_byte_load Index64 coarsen_memory_config(physical_access_context coarsen_physical)memory 0 56 Store32)
 (fun first=>bind_execution(eval_byte_load Index64 coarsen_memory_config(physical_access_context coarsen_physical)memory 0 60 Store32)
 (fun second=>Returned[first;second]))).
Example both_group_members_publish_distinct_scratch_slots:
 coarsen_read_publications(eval_region_in_context 32 Index64 coarsen_memory_config(PhysicalContext a100_launch_limits coarsen_physical)
 YieldExit[]coarsen_two_publications coarsen_publication_env coarsen_scratch_memory)=Returned[Bits(Integer W32)42;Bits(Integer W32)42].
Proof. vm_compute;reflexivity. Qed.
Example grouped_publications_match_the_original_virtual_participant_executions:
 coarsen_read_publications(eval_region_in_context 32 Index64 coarsen_memory_config(PhysicalContext a100_launch_limits coarsen_physical)
 YieldExit[]coarsen_two_publications coarsen_publication_env coarsen_scratch_memory)=
 coarsen_read_publications(bind_execution(eval_region_in_context 32 Index64 coarsen_memory_config(PhysicalContext a100_launch_limits(coarsen_virtual 0))
 YieldExit[](fold_right RegionDo coarsen_publication_body coarsen_publication_prefix)coarsen_publication_env coarsen_scratch_memory)
 (fun '(_,memory)=>eval_region_in_context 32 Index64 coarsen_memory_config(PhysicalContext a100_launch_limits(coarsen_virtual 1))
 YieldExit[](fold_right RegionDo coarsen_publication_body coarsen_publication_prefix)coarsen_publication_env memory)).
Proof. vm_compute;reflexivity. Qed.
Example one_member_call_keeps_original_local_names_out_of_its_parent:
 match eval_instruction_in_context Index64 coarsen_memory_config(PhysicalContext a100_launch_limits coarsen_physical)32
 (eval_region_in_context 32 Index64 coarsen_memory_config(PhysicalContext a100_launch_limits coarsen_physical))
 (coarsened_member_call coarsen_original 100 102 103 coarsen_publication_prefix coarsen_publication_body)coarsen_publication_env coarsen_scratch_memory with
 |Returned(after,_)=>[after 1%nat;after 2%nat;after 4%nat]|_=>[]end=[None;None;None].
Proof. vm_compute;reflexivity. Qed.
Example participant_setup_and_publication_syntax_pass_the_finite_checks:
 forallb(coarsened_prefix_instruction_checkb 10)coarsen_publication_prefix=true/\
 bounded_structured_regionb 10 coarsen_publication_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example unsupported_query_properties_are_rejected:
 coarsened_prefix_instruction_checkb 10(GpuIdentityInstruction 1{|identity_kind:=GpuThreadId;identity_axis:=AxisX;identity_result:=Index;
 identity_operands:=[];identity_properties:=[IdentityUpperBound 256]|}[])=false.
Proof. vm_compute;reflexivity. Qed.
