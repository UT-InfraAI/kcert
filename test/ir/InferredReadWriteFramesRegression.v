(** Inferred nested read/write sets use caller clauses for global-store frames. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyFixedViews readonly.ReadonlyViewInference base.ContractArguments execution.IterationControl.
From Kcert.Test.ir Require Import ReadonlyFusionRegression.
From Kcert.Analyses Require Import execution.InferredReadWriteFrames.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Definition io_parameters:=[(0%nat,MemrefType(rank_one_constraints Store32 2));(6%nat,MemrefType(rank_one_constraints Store32 2))].
Definition io_values:=[MemrefBinding(F.fusion_view 0 GlobalSpace);MemrefBinding(F.fusion_view 2 GlobalSpace)].
Definition io_output:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=16;allocation_size:=8;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>Some 0|}.
Definition io_entries:=[{|entry_identity:=0;entry_allocation:=F.fusion_allocation GlobalDomain 7;entry_virtual_base:=0|};
 {|entry_identity:=2;entry_allocation:=io_output;entry_virtual_base:=16|}].
Definition io_schema:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=[(0%nat,1%nat)]|}.
Definition io_environment:runtime_environment:=fun id=>if Nat.eqb id 6 then Some(MemrefBinding(F.fusion_view 2 GlobalSpace))else F.fusion_environment false id.
Definition io_memory:=listed_memory io_entries.
Definition io_store:=eval_runtime_memref_store Index64 F.fusion_config F.fusion_owner io_memory
 (MemrefBinding(F.fusion_view 2 GlobalSpace))[Bits Index 0](ScalarBinding(Bits(Integer W32)41)).
Definition io_after:=match io_store with Returned memory=>memory|_=>io_memory end.
Definition io_nested_writes:=RegionDo(ForInstruction 2 3 4 10[][][][]
 (RegionDo(IfInstruction 5[][](RegionDo(StoreInstruction 6 60[2]%nat)(RegionEnd YieldExit[]))
 (RegionDo(StoreInstruction 6 61[4]%nat)(RegionEnd YieldExit[])))(RegionEnd YieldExit[])))(RegionEnd ReturnExit[]).
Example nested_write_traversal_visits_both_branches:region_write_view_ids io_nested_writes=[6;6]%nat.
Proof. vm_compute;reflexivity. Qed.
Example original_contract_separates_all_inferred_reads_and_writes:
 inferred_read_write_separationb io_parameters io_schema(region_read_view_ids F.fusion_body)(region_write_view_ids io_nested_writes)=true.
Proof. vm_compute;reflexivity. Qed.
Example reverse_separation_clause_is_accepted:
 inferred_read_write_separationb io_parameters{|contract_scalars:=[];contract_buffers:=[];contract_separations:=[(1%nat,0%nat)]|}[0]%nat[6]%nat=true.
Proof. vm_compute;reflexivity. Qed.
Example an_absent_separation_clause_is_refused:
 inferred_read_write_separationb io_parameters{|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}[0]%nat[6]%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example input_and_output_through_one_parameter_are_refused:
 inferred_read_write_separationb io_parameters io_schema[0]%nat[0]%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_write_views_are_refused:
 inferred_read_write_separationb io_parameters io_schema[0]%nat[7]%nat=false.
Proof. vm_compute;reflexivity. Qed.
Lemma io_contract_valid:input_contract_valid Index64 F.fusion_config(map snd io_parameters)io_schema io_values io_entries.
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Lemma io_parameter_environment:parameter_environment io_parameters io_values io_environment.
Proof.
 intros[|[|position]]id ty Position;cbn[io_parameters nth_error]in Position;try(destruct position;discriminate).
 all:injection Position as <- <-;eexists;split;reflexivity.
Qed.
Example global_store_completes:io_store=Returned io_after.
Proof. vm_compute;reflexivity. Qed.
Example actual_global_output_store_retains_the_whole_nested_input_allocation:
 fixed_views_memory_agree(region_read_view_ids F.fusion_body)io_environment io_after io_memory.
Proof.
 eapply inferred_caller_store_frames_reads with(parameters:=io_parameters)(schema:=io_schema)(values:=io_values)(entries:=io_entries)
 (writes:=region_write_view_ids io_nested_writes)(write_env:=io_environment)(write:=6%nat)(owner:=F.fusion_owner)
 (binding:=MemrefBinding(F.fusion_view 2 GlobalSpace))(args:=[Bits Index 0])(value:=ScalarBinding(Bits(Integer W32)41)).
 - exact io_contract_valid.
 - exact io_parameter_environment.
 - exact io_parameter_environment.
 - exact original_contract_separates_all_inferred_reads_and_writes.
 - vm_compute;auto.
 - reflexivity.
 - exact global_store_completes.
Qed.
Example global_store_keeps_input_bytes_exact:io_after 0%nat=io_memory 0%nat.
Proof. vm_compute;reflexivity. Qed.

From Kcert.Spec.machine Require Import AccessEvents Trace.
Definition io_owned_memory:byte_memory:=fun id=>if Nat.eqb id 2 then Some io_output else F.fusion_memory id.
Definition io_global_event:=access_event F.fusion_owner WriteAccess 2 io_output 0 Store32(Bits(Integer W32)41)[41;0;0;0].
Definition io_owned_global_write:=traced_runtime_memref_store Index64 F.fusion_config F.fusion_owner io_owned_memory
 (MemrefBinding(F.fusion_view 2 GlobalSpace))[Bits Index 0](ScalarBinding(Bits(Integer W32)41)).
Definition io_owned_after_global:=match io_owned_global_write with Returned(memory,_)=>memory|_=>io_owned_memory end.
Definition io_scratch_event:=access_event F.fusion_owner WriteAccess 1(F.fusion_allocation(WorkgroupDomain 0)1)4 Store32(Bits(Integer W32)31)[31;0;0;0].
Definition io_owned_scratch_write:=traced_runtime_memref_store Index64 F.fusion_config F.fusion_owner io_owned_after_global
 (MemrefBinding(F.fusion_view 1 WorkgroupSpace))[Bits Index 1](ScalarBinding(Bits(Integer W32)31)).
Definition io_owned_after_scratch:=match io_owned_scratch_write with Returned(memory,_)=>memory|_=>io_owned_after_global end.
Definition io_mixed_trace:=[MemoryEvent io_global_event;MemoryEvent io_scratch_event].
Example mixed_trace_global_store_completes:io_owned_global_write=Returned(io_owned_after_global,io_global_event).
Proof. vm_compute;reflexivity. Qed.
Example mixed_trace_scratch_store_completes:io_owned_scratch_write=Returned(io_owned_after_scratch,io_scratch_event).
Proof. vm_compute;reflexivity. Qed.
Lemma mixed_store_trace_is_actual:reference_trace Index64 F.fusion_config io_owned_memory io_mixed_trace io_owned_after_scratch.
Proof.
 pose proof(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ mixed_trace_global_store_completes)as[GlobalValid[GlobalEffect Rest]].
 pose proof(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ mixed_trace_scratch_store_completes)as[ScratchValid[ScratchEffect Rest2]].
 unfold io_mixed_trace;econstructor;[eapply ReferenceWrite;[exact GlobalValid|exact GlobalEffect]|].
 econstructor;[eapply ReferenceWrite;[exact ScratchValid|exact ScratchEffect]|constructor].
Qed.
Example mixed_trace_writes_have_checked_origins:inferred_trace_write_origins io_parameters io_values[6]%nat io_mixed_trace.
Proof.
 constructor.
 - intro Write;right;exists 6%nat,1%nat,(F.fusion_view 2 GlobalSpace);repeat split;try reflexivity;cbn;auto.
 - constructor;[intro Write;left;discriminate|constructor].
Qed.
Example a_write_to_an_input_has_no_output_origin:
 ~inferred_write_event_origin io_parameters io_values[6]%nat
 (access_event F.fusion_owner WriteAccess 0(F.fusion_allocation GlobalDomain 7)0 Store32(Bits(Integer W32)41)[41;0;0;0]).
Proof.
 intros[Domain|[id[position[view[Member[Found[Argument Equal]]]]]]];[apply Domain;reflexivity|].
 cbn in Member;destruct Member as[<-|[]];cbn[find_read_view_parameter io_parameters]in Found;injection Found as <-.
 cbn[argument_view io_values nth_error]in Argument;injection Argument as <-;discriminate.
Qed.
Lemma io_owned_caller_allocations_present:caller_allocations_present io_entries io_owned_memory.
Proof.
 intros[|[|[|id]]]allocation Known;cbn[listed_memory lookup_allocation io_entries entry_identity]in Known;try discriminate.
 all:injection Known as <-;reflexivity.
Qed.
Example the_complete_mixed_trace_retains_inferred_read_allocations:
 fixed_views_memory_agree(region_read_view_ids F.fusion_body)io_environment io_owned_after_scratch io_owned_memory.
Proof.
 eapply checked_reference_trace_frames_inferred_reads with(iw:=Index64)(cfg:=F.fusion_config)(parameters:=io_parameters)
 (schema:=io_schema)(values:=io_values)(entries:=io_entries)(writes:=[6]%nat)(events:=io_mixed_trace).
 - exact io_contract_valid.
 - exact io_parameter_environment.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - exact io_owned_caller_allocations_present.
 - exact mixed_trace_writes_have_checked_origins.
 - exact mixed_store_trace_is_actual.
Qed.
