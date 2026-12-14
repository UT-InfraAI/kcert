(** Complete executions test shared scratch, barrier publication, and caller output bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref StaticScratch StaticAttributions AttributedInvocation
 LaunchContext CompactParticipants ThreadStep Interleaving Barrier Progress Trace TraceAdmission.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Analyses Require Import memory.BoundedIndexArithmetic affine.LaunchDimensionConstants mapping.RectangularPrefixBindings coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetup.
Import ListNotations.
Open Scope Z_scope.
Definition execution_dim x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition execution_shape:launch_shape:={|launch_grid:=execution_dim 6 1 1;launch_block:=execution_dim 2 1 1|}.
Definition execution_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition execution_settings shape:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=execution_cfg|}.
Definition execution_barrier:Barrier.barrier_operation:={|Barrier.barrier_site:=7;Barrier.barrier_operand_types:=[];Barrier.barrier_result_types:=[];Barrier.barrier_properties:=[]|}.
Definition execution_declaration extent:static_attribution:={|attribution_identity:=60;attribution_kind_id:=WorkgroupAttribution;
 attribution_element:=Store32;attribution_format:=None;attribution_offset:=0;attribution_extents:=[extent];attribution_strides:=[1]|}.
Definition execution_instance id block bytes:attribution_instance:={|instance_declaration:=60;instance_reservation:={|scratch_identity:=id;
 scratch_owner_id:=BlockScratch block;scratch_abstract_base:=0;scratch_virtual_base:=0;scratch_byte_size:=bytes|}|}.
Definition execution_sources:=map(fun block=>execution_instance(100+block)%nat(N.of_nat block)8)(seq 0 6).
Definition execution_parents:=map(fun block=>execution_instance(200+block)%nat(N.of_nat block)24)(seq 0 2).
Definition execution_view:memref_descriptor:={|view_allocation:=7;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0;view_extents:=[12];view_strides:=[1]|}.
Definition execution_type:memref_constraints:={|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;constraint_extents:=[Some 12];
 constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition execution_caller:list allocation_entry:=[{|entry_identity:=7;entry_virtual_base:=0;entry_allocation:={|allocation_domain:=GlobalDomain;
 allocation_base:=0;allocation_size:=48;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}|}].
Definition execution_body:=coalesced_ir_instructions
 [generated_identity_instruction GpuBlockId 1;generated_identity_instruction GpuThreadId 2;
 ScalarInstruction 3(launch_index_constant 2)[];
 ScalarInstruction 4(unsigned_index_binary_operation Mul)[1%nat;3%nat];
 ScalarInstruction 5(unsigned_index_binary_operation Add)[4%nat;2%nat];
 ScalarInstruction 6{|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;scalar_properties:=[]|}[5%nat];
 StoreInstruction 60 6[2%nat];BarrierInstruction execution_barrier[];
 LoadInstruction 8 60[2%nat];StoreInstruction 0 8[5%nat]](RegionEnd ReturnExit[]).
Definition execution_changed:=match coalesced_rewrite_region 3 execution_shape[60%nat]1000 1003 execution_body with
 Some(body,_)=>coalesced_ir_instructions(coalesced_setup_prefix 3 1000)body|None=>RegionEnd ReturnExit[]end.
Definition execution_initialize shape body extent instances:=initialize_attributed_invocation(execution_settings shape)a100_barrier_capabilities body
 (materialize_participants shape CompleteLaunchParticipants)[(0%nat,MemrefType execution_type)][MemrefBinding execution_view]execution_caller[execution_declaration extent]instances.
Definition execution_default shape:barrier_state:={|collective_settings:=execution_settings shape;collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[];collective_memory:=fun _=>None;collective_publications:=[]|}.
Definition execution_source:=match execution_initialize execution_shape execution_body 2 execution_sources with Returned state=>state|_=>execution_default execution_shape end.
Definition execution_target:=match execution_initialize(coalesced_launch 3 execution_shape)execution_changed 6 execution_parents with Returned state=>state|_=>execution_default(coalesced_launch 3 execution_shape)end.
Example execution_actual_source_initializes:execution_initialize execution_shape execution_body 2 execution_sources=Returned execution_source.
Proof. vm_compute;reflexivity. Qed.
Example execution_actual_target_initializes:execution_initialize(coalesced_launch 3 execution_shape)execution_changed 6 execution_parents=Returned execution_target.
Proof. vm_compute;reflexivity. Qed.
Definition execution_round count:=flat_map(fun index=>repeat(AdvanceThread index)count)(seq 0 12).
Definition execution_source_schedule:=execution_round 8++map(fun block=>ReleaseBlock(block*2)%nat)(seq 0 6)++execution_round 3.
Definition execution_target_schedule:=execution_round 15++[ReleaseBlock 0;ReleaseBlock 6]++execution_round 5.
Definition execution_values state:=map(fun index=>match eval_memref_load Index64 execution_cfg{|context_block:=0;context_thread:=0|}
 (collective_memory state)execution_view[Bits Index(Z.of_nat index)]with Returned(Bits _ bits)=>Some bits|_=>None end)(seq 0 12).
Example execution_source_output:
 match execute_barrier_schedule execution_source_schedule execution_source with Returned state=>execution_values state|_=>[]end=
 map(fun index=>Some(Z.of_nat index))(seq 0 12).
Proof. vm_compute;reflexivity. Qed.
Example execution_coalesced_output:
 match execute_barrier_schedule execution_target_schedule execution_target with Returned state=>execution_values state|_=>[]end=
 map(fun index=>Some(Z.of_nat index))(seq 0 12).
Proof. vm_compute;reflexivity. Qed.
Definition execution_reverse_round count:=flat_map(fun index=>repeat(AdvanceThread index)count)(rev(seq 0 12)).
Definition execution_target_reverse_schedule:=execution_reverse_round 15++[ReleaseBlock 6;ReleaseBlock 0]++execution_reverse_round 5.
Example execution_coalesced_reverse_output:
 match execute_barrier_schedule execution_target_reverse_schedule execution_target with Returned state=>execution_values state|_=>[]end=
 map(fun index=>Some(Z.of_nat index))(seq 0 12).
Proof. vm_compute;reflexivity. Qed.
Example execution_missing_arrival_blocks_release:
 match run_barrier_schedule(flat_map(fun index=>repeat(AdvanceThread index)15)(seq 0 11)++[ReleaseBlock 6])execution_target with
 Blocked _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example execution_complete_trace_admitted:
 match Trace.execute_trace execution_target_schedule execution_target with Returned(state,events)=>
 check_finite_trace Index64 execution_cfg(invocation_entries execution_caller execution_parents)events|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example execution_caller_allocation_header_kept:
 match execute_barrier_schedule execution_target_schedule execution_target with Returned state=>
 match collective_memory state 7%nat with Some allocation=>
 (allocation_size allocation,allocation_live allocation,allocation_readable allocation,allocation_writable allocation)|None=>(0,false,false,false)end
 |_ =>(0,false,false,false)end=(48,true,true,true).
Proof. vm_compute;reflexivity. Qed.
