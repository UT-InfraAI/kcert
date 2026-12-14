(** * Actual N=16, W=32 publication, barrier and lane-zero combination. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingCompute FloatingOps ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding FiniteMemory KernelArguments StaticScratch StaticAttributions
  LaunchContext ThreadStep Interleaving Barrier Trace Invocation AttributedInvocation CompactParticipants AccessEvents Ordering.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout Launch Barrier.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction collective.BlockPhaseExecution.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.
Definition dims x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition shape:launch_shape:={|launch_grid:=dims 1 1 1;launch_block:=dims 32 1 1|}.
Definition settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=a100_byte_memory_config|}.
Definition partials:static_attribution:={|attribution_identity:=1000;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
  attribution_format:=Some Binary32;attribution_offset:=0;attribution_extents:=[32];attribution_strides:=[1]|}.
Definition flags:static_attribution:={|attribution_identity:=1001;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
  attribution_format:=None;attribution_offset:=0;attribution_extents:=[32];attribution_strides:=[1]|}.
Definition declarations:=[partials;flags].
Definition plan:owned_workgroup_plan settings declarations.
Proof. constructor;vm_compute;reflexivity. Defined.
Definition source:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=64;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=false;
  allocation_cells:=fun offset=>if(0<=?offset)&&(offset<?64)then nth_error[0;0;128;63](Z.to_nat(offset mod 4))else None|}.
Definition output:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=8192;allocation_size:=4;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition caller:=[{|entry_identity:=7;entry_allocation:=source;entry_virtual_base:=4096|};
  {|entry_identity:=99;entry_allocation:=output;entry_virtual_base:=8192|}].
Lemma caller_finite:check_finite_memory a100_byte_memory_config caller=true.
Proof. vm_compute;reflexivity. Qed.
Lemma caller_global:caller_globalsb caller=true.
Proof. reflexivity. Qed.
Definition realization:=realize_owned_workgroup settings declarations plan caller caller_finite caller_global.
Definition ty extent:memref_constraints:={|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
  constraint_extents:=[Some extent];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition view id extent:memref_descriptor:={|view_allocation:=id;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0;view_extents:=[extent];view_strides:=[1]|}.
Definition parameters:list parameter:=[(0%nat,FloatingMemrefType Binary32(ty 16));(1%nat,FloatingMemrefType Binary32(ty 1))].
Definition values:=[FloatingMemrefBinding Binary32(view 7 16);FloatingMemrefBinding Binary32(view 99 1)].
Definition scalar op inputs result:scalar_operation:={|scalar_instruction:=op;scalar_operands:=inputs;scalar_result:=result;scalar_properties:=[]|}.
Definition constant id value:=ScalarInstruction id(scalar(Constant value)[]Index)[].
Definition fpzero id:=FloatingInstruction id(FloatConstant Binary32 0)[].
Definition flagtrue id:=ScalarInstruction id(scalar(Constant 1)[](Integer W32))[].
Definition thread_id:=GpuIdentityInstruction 26{|identity_kind:=GpuThreadId;identity_axis:=AxisX;identity_result:=Index;
  identity_operands:=[];identity_properties:=[]|}[].
Definition barrier_op:barrier_operation:={|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition local_body:=RegionDo(LoadInstruction 33 0[30]%nat)
  (RegionDo(FloatingInstruction 34(FloatBinary Binary32 NearestEven ComputeAdd)[31;33]%nat)(RegionEnd YieldExit[34;32]%nat)).
Definition leader_body:=RegionDo(LoadInstruction 63 1000[60]%nat)
  (RegionDo(LoadInstruction 64 1001[60]%nat)
    (RegionDo(FloatingInstruction 65(FloatBinary Binary32 NearestEven ComputeAdd)[61;63]%nat)
      (RegionDo(ScalarInstruction 66(scalar(Binary And)[Integer W32;Integer W32](Integer W32))[62;64]%nat)
        (RegionEnd YieldExit[65;66]%nat)))).
Definition leader:=RegionDo(ForInstruction 20 22 23 60[61;62]%nat[24;25]%nat[70;71]%nat
  [FloatingType Binary32;ScalarType(Integer W32)]leader_body)(RegionDo(StoreInstruction 1 70[20]%nat)(RegionEnd YieldExit [])).
Definition following:=RegionDo(ScalarInstruction 42(scalar(Compare Eq)[Index;Index](Integer W1))[26;20]%nat)
  (RegionDo(IfInstruction 42[][]leader(RegionEnd YieldExit []))(RegionEnd ReturnExit [])).
Definition publishing:=RegionDo(StoreInstruction 1000 40[26]%nat)
  (RegionDo(StoreInstruction 1001 41[26]%nat)(RegionDo(BarrierInstruction barrier_op[])following)).
Definition program:=fold_right RegionDo
  (RegionDo(ForInstruction 26 21 22 30[31;32]%nat[24;25]%nat[40;41]%nat[FloatingType Binary32;ScalarType(Integer W32)]local_body)publishing)
  [constant 20 0;constant 21 16;constant 22 32;constant 23 1;fpzero 24;flagtrue 25;thread_id].
Definition initialized:=initialize_owned_invocation _ _ _ realization a100_barrier_capabilities program parameters values.
Definition publish_schedule:=flat_map(fun lane=>repeat(AdvanceThread lane)(if Nat.ltb lane 16 then 14 else 11))(seq 0 32).
Definition arrived:=bind_execution initialized(run_trace publish_schedule).
Definition released:=bind_execution arrived(fun '(state,events)=>bind_execution(traced_action(ReleaseBlock 0)state)
  (fun '(next,later)=>Returned(next,events++later))).
Definition leader_schedule:=repeat(AdvanceThread 0)166.
Definition finishing_schedule:=flat_map(fun lane=>repeat(AdvanceThread lane)4)(seq 1 31).
Definition full_schedule:=publish_schedule++ReleaseBlock 0::leader_schedule++finishing_schedule.
Definition executed:=execute_owned_invocation _ _ _ realization a100_barrier_capabilities program parameters values full_schedule.
Definition returned {A}(outcome:execution_outcome A):=match outcome with Returned _=>true|_=>false end.
Example actual_owned_initialized_block_is_complete:returned initialized=true.
Proof. vm_compute;reflexivity. Qed.
Example publication_prefix_actually_reaches_all_waits:
  bind_execution arrived(fun '(state,_)=>Returned(forallb(fun thread=>match collective_wait thread with Some _=>true|None=>false end)(collective_threads state)))=Returned true.
Proof. vm_compute;reflexivity. Qed.
Example empty_partitions_publish_positive_zero:
  bind_execution arrived(fun '(state,_)=>Returned(map(fun lane=>eval_byte_load Index64 a100_byte_memory_config
    {|context_block:=0;context_thread:=0|}(collective_memory state)100(4*Z.of_nat lane)Store32)(seq 16 16)))=
      Returned(repeat(Returned(Bits(Integer W32)0))16).
Proof. vm_compute;reflexivity. Qed.
Example active_partitions_publish_actual_fp32_one:
  bind_execution arrived(fun '(state,_)=>Returned(map(fun lane=>eval_byte_load Index64 a100_byte_memory_config
    {|context_block:=0;context_thread:=0|}(collective_memory state)100(4*Z.of_nat lane)Store32)(seq 0 16)))=
      Returned(repeat(Returned(Bits(Integer W32)1065353216))16).
Proof. vm_compute;reflexivity. Qed.
Example every_lane_publishes_initialized_true:
  bind_execution arrived(fun '(state,_)=>Returned(map(fun lane=>eval_byte_load Index64 a100_byte_memory_config
    {|context_block:=0;context_thread:=0|}(collective_memory state)101(4*Z.of_nat lane)Store32)(seq 0 32)))=
      Returned(repeat(Returned(Bits(Integer W32)1))32).
Proof. vm_compute;reflexivity. Qed.
Example actual_barrier_release_has_all_thirty_two_owners:
  bind_execution released(fun '(state,_)=>Returned(map(fun publication=>List.length(publication_participants publication))(collective_publications state)))=Returned[32]%nat.
Proof. vm_compute;reflexivity. Qed.
Example actual_leader_combination_returns_sixteen:
  bind_execution executed(fun '(state,_)=>Returned(eval_byte_load Index64 a100_byte_memory_config
    {|context_block:=0;context_thread:=0|}(collective_memory state)99 0 Store32))=Returned(Returned(Bits(Integer W32)1098907648)).
Proof. vm_compute;reflexivity. Qed.

Definition memory_events events:=flat_map(fun event=>match event with MemoryEvent access=>[access]|_=>[]end)events.
Definition writes events:=filter(fun event=>match event_mode event with WriteAccess=>true|ReadAccess=>false end)(memory_events events).
Definition reads events:=filter(fun event=>match event_mode event with ReadAccess=>true|WriteAccess=>false end)(memory_events events).
Example scratch_reads_before_publication_refuse_uninitialized_bytes:
  bind_execution initialized(fun state=>Returned(returned(eval_byte_load Index64 a100_byte_memory_config
    {|context_block:=0;context_thread:=0|}(collective_memory state)100 0 Store32)))=Returned false.
Proof. vm_compute;reflexivity. Qed.
Example initialized_scratch_has_no_assumed_zero:
  bind_execution initialized(fun state=>Returned(match collective_memory state 100%nat with
    |Some allocation=>allocation_cells allocation 0|None=>Some 255 end))=Returned None.
Proof. vm_compute;reflexivity. Qed.
Example actual_partial_write_events_bind_lane_offsets_and_owners:
  bind_execution arrived(fun '(_,events)=>Returned(map(fun event=>(event_allocation event,event_offset event,event_owner event))(writes events)))=
    Returned(flat_map(fun lane=>[(100%nat,4*Z.of_nat lane,{|context_block:=0;context_thread:=N.of_nat lane|});
      (101%nat,4*Z.of_nat lane,{|context_block:=0;context_thread:=N.of_nat lane|})])(seq 0 32)).
Proof. vm_compute;reflexivity. Qed.
Example publication_prefix_has_no_scratch_read:
  bind_execution arrived(fun '(_,events)=>Returned(forallb(fun event=>Nat.eqb(event_allocation event)7)(reads events)))=Returned true.
Proof. vm_compute;reflexivity. Qed.
Example incomplete_block_arrival_cannot_release:
  bind_execution initialized(fun state=>bind_execution(run_trace(flat_map(fun lane=>repeat(AdvanceThread lane)
    (if Nat.ltb lane 16 then 14 else 11))(seq 0 31))state)
    (fun '(middle,_)=>Returned(match traced_action(ReleaseBlock 0)middle with Blocked _=>true|_=>false end)))=Returned true.
Proof. vm_compute;reflexivity. Qed.
Example barrier_release_is_an_actual_publication_event:
  bind_execution released(fun '(_,events)=>Returned(map(fun event=>match event with PublicationEvent publication=>
    Some(publication_block publication,occurrence_site(publication_occurrence publication),List.length(publication_participants publication))|_=>None end)events))=
    Returned(map(fun _=>None)(seq 0 80)++[Some(0%N,7%N,32%nat)]).
Proof. vm_compute;reflexivity. Qed.
Example actual_leader_reads_every_lane_only_after_publication:
  bind_execution executed(fun '(_,events)=>Returned(map(fun event=>(event_allocation event,event_offset event,event_owner event))
    (filter(fun event=>negb(Nat.eqb(event_allocation event)7))(reads events))))=
    Returned(flat_map(fun lane=>[(100%nat,4*Z.of_nat lane,{|context_block:=0;context_thread:=0|});
      (101%nat,4*Z.of_nat lane,{|context_block:=0;context_thread:=0|})])(seq 0 32)).
Proof. vm_compute;reflexivity. Qed.
Example sole_global_write_is_the_lane_zero_output:
  bind_execution executed(fun '(_,events)=>Returned(map(fun event=>(event_allocation event,event_offset event,event_owner event))
    (filter(fun event=>match event_domain event with GlobalDomain=>true|_=>false end)(writes events))))=
    Returned[(99%nat,0,{|context_block:=0;context_thread:=0|})].
Proof. vm_compute;reflexivity. Qed.
Example caller_input_bits_are_framed_through_the_full_phase:
  bind_execution executed(fun '(state,_)=>Returned(map(fun lane=>eval_byte_load Index64 a100_byte_memory_config
    {|context_block:=0;context_thread:=0|}(collective_memory state)7(4*Z.of_nat lane)Store32)(seq 0 16)))=
    Returned(repeat(Returned(Bits(Integer W32)1065353216))16).
Proof. vm_compute;reflexivity. Qed.
Example scratch_lifetime_ends_after_complete_execution:
  bind_execution executed(fun '(state,_)=>Returned(map(fun id=>match collective_memory state id with
    |Some allocation=>allocation_live allocation|None=>true end)[100;101]%nat))=Returned[false;false].
Proof. vm_compute;reflexivity. Qed.
Example retired_scratch_cannot_be_read:
  bind_execution executed(fun '(state,_)=>Returned(returned(eval_byte_load Index64 a100_byte_memory_config
    {|context_block:=0;context_thread:=0|}(collective_memory state)100 0 Store32)))=Returned false.
Proof. vm_compute;reflexivity. Qed.

Example actual_trace_has_no_unordered_byte_conflict:
  bind_execution executed(fun '(_,events)=>Returned(check_no_unordered_conflict events))=Returned true.
Proof. vm_compute;reflexivity. Qed.
