From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Strings.String.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import collective.CollectivePostReplay collective.BlockPoolConflicts collective.SingleBarrierCollective correspondence.ActualOutputEventValues.
From Kcert.Test.ir Require Import CollectivePostReplayRegression.
From Kcert.Analyses Require Import execution.FinishedOwnerOutputFrames.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Import ListNotations.
Open Scope Z_scope.
Definition completed_replay_pool:=with_collective(replay_pool 4)
 [nonwaiting_thread(replay_context 0)4 ThreadFinished;replay_waiting]replay_final[].
Example actual_completed_leader_is_retained:
 bind_execution(run_trace[AdvanceThread 0;AdvanceThread 0](replay_pool 4))
 (fun '(state,_)=>Returned state)=Returned completed_replay_pool.
Proof. vm_compute;reflexivity. Qed.
Example completed_owner_has_the_generic_witness:finished_owner_present{|context_block:=0;context_thread:=0|}completed_replay_pool.
Proof. exists 0%nat,(nonwaiting_thread(replay_context 0)4 ThreadFinished);repeat split;reflexivity. Qed.
Example actual_finished_owner_cannot_advance:
 match traced_action(AdvanceThread 0)completed_replay_pool with Unsupported _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition half_output_allocation:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=8192;allocation_size:=4;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=fun z=>Some(if Z.eqb(z mod 2)0 then 1 else 125)|}.
Definition scratch_allocation:byte_allocation:={|allocation_domain:=WorkgroupDomain 0;allocation_base:=4096;allocation_size:=8;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition output_frame_memory:byte_memory:=fun id=>if Nat.eqb id 99 then Some half_output_allocation else if Nat.eqb id 10 then Some scratch_allocation else None.
Definition scratch_view:memref_descriptor:={|view_allocation:=10;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[2];view_strides:=[1]|}.
Definition half_output_view:memref_descriptor:={|view_allocation:=99;view_element:=Store16;view_space:=GlobalSpace;view_offset:=0;view_extents:=[2];view_strides:=[1]|}.
Definition output_frame_slot:floating_output_slot:={|output_format:=Binary16;output_allocation:=99;output_offset:=0|}.
Definition actual_scratch_write:=traced_memref_store Index64 a100_byte_memory_config{|context_block:=0;context_thread:=1|}
 output_frame_memory scratch_view[Bits Index 1](Bits(Integer W32)123).
Example other_lane_actual_publication_preserves_nan_payload:
 match actual_scratch_write with Returned(memory,_)=>floating_slot_value LittleEndian memory output_frame_slot|_=>None end=Some 32001.
Proof. vm_compute;reflexivity. Qed.
Example other_lane_uses_generic_disjointness:forall memory event,actual_scratch_write=Returned(memory,event)->
 machine_event_disjoint_floating_slot output_frame_slot(MemoryEvent event).
Proof.
 intros memory event Store;destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Store)as[Valid[Effect Rest]].
 (* the theorem is stated over the owned output profile's slot; the default half profile
    makes it convertible to output_frame_slot *)
 change output_frame_slot with{|output_format:=owned_output_format;output_allocation:=99%nat;
  output_offset:=owned_output_bytes*Z.of_N(context_block{|context_block:=0;context_thread:=0|})|}.
 eapply owned_other_owner_event_avoids_completed_half_slot with(iw:=Index64)(output:=99%nat)(cfg:=a100_byte_memory_config)
 (memory:=output_frame_memory)(inputs:=[])(slot:=fun n=>Z.of_N n)(seen:=[])(owner:={|context_block:=0;context_thread:=0|})(allocation:=half_output_allocation);
 try reflexivity.
 - exact Valid.
 - revert Store;vm_compute;intros Store;inversion Store;right;repeat split;reflexivity.
 - revert Store;vm_compute;intros Store;inversion Store;intros Same;inversion Same.
 - intros a b Equal;apply N2Z.inj;exact Equal.
Qed.
Definition frame_publication:barrier_publication:={|publication_block:=1;publication_occurrence:={|occurrence_site:=3;occurrence_loops:=[];occurrence_generation:=0|};publication_participants:=[]|}.
Definition actual_other_block_store:=traced_memref_store Index64 a100_byte_memory_config{|context_block:=1;context_thread:=0|}
 output_frame_memory half_output_view[Bits Index 1](Bits(Integer W16)15360).
Example other_block_actual_output_preserves_nan_payload:
 match actual_other_block_store with Returned(memory,_)=>floating_slot_value LittleEndian memory output_frame_slot|_=>None end=Some 32001.
Proof. vm_compute;reflexivity. Qed.
Example other_block_uses_generic_disjointness:forall memory event,actual_other_block_store=Returned(memory,event)->
 machine_event_disjoint_floating_slot output_frame_slot(MemoryEvent event).
Proof.
 intros memory event Store;destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Store)as[Valid[Effect Rest]].
 (* the theorem is stated over the owned output profile's slot; the default half profile
    makes it convertible to output_frame_slot *)
 change output_frame_slot with{|output_format:=owned_output_format;output_allocation:=99%nat;
  output_offset:=owned_output_bytes*Z.of_N(context_block{|context_block:=0;context_thread:=0|})|}.
 eapply owned_other_owner_event_avoids_completed_half_slot with(iw:=Index64)(output:=99%nat)(cfg:=a100_byte_memory_config)
 (memory:=output_frame_memory)(inputs:=[])(slot:=fun n=>Z.of_N n)(seen:=[frame_publication])(owner:={|context_block:=0;context_thread:=0|})(allocation:=half_output_allocation);
 try reflexivity.
 - exact Valid.
 - revert Store;vm_compute;intros Store;inversion Store;split;[reflexivity|right;right;repeat split;reflexivity].
 - revert Store;vm_compute;intros Store;inversion Store;intros Same;inversion Same.
 - intros a b Equal;apply N2Z.inj;exact Equal.
Qed.
Example same_owner_store_changes_its_slot:
 match traced_memref_store Index64 a100_byte_memory_config{|context_block:=0;context_thread:=0|}
 output_frame_memory half_output_view[Bits Index 0](Bits(Integer W16)15360)with
 Returned(memory,_)=>floating_slot_value LittleEndian memory output_frame_slot|_=>None end=Some 15360.
Proof. vm_compute;reflexivity. Qed.
