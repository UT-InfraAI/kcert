(** Actual release provenance and exact value framing across another block. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace Progress.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import collective.BlockPhaseConflicts collective.BlockPoolConflicts collective.BlockPoolOrdering collective.SingleBarrierCollective publication.ActualReleasePrefix correspondence.OwnedProtocolReadStability.
From Kcert.Analyses Require Import publication.ActualCompletedBooleanRelease.
From Kcert.Test.ir Require Import CheckedBooleanCollectiveRegression.
Import ListNotations.
Definition released_zero:barrier_publication:={|publication_block:=0;publication_occurrence:={|occurrence_site:=1;occurrence_loops:=[];occurrence_generation:=0|};publication_participants:=[]|}.
Definition stability_allocation domain base byte:byte_allocation:={|allocation_domain:=domain;allocation_base:=base;allocation_size:=4;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>Some byte|}.
Definition stability_memory:byte_memory:=fun id=>if Nat.eqb id 0 then Some(stability_allocation GlobalDomain 4096 17)else if Nat.eqb id 1 then Some(stability_allocation(WorkgroupDomain 0)8192 23)else if Nat.eqb id 2 then Some(stability_allocation(WorkgroupDomain 1)12288 0)else None.
Definition other_view:memref_descriptor:={|view_allocation:=2;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[1];view_strides:=[1]|}.
Definition other_store:=traced_memref_store Index64 a100_byte_memory_config {|context_block:=1;context_thread:=0|}stability_memory other_view[Bits Index 0](Bits(Integer W32)123).
Example actual_other_block_store_completes:match other_store with Returned _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma actual_other_store_protocol:forall next event,other_store=Returned(next,event)->
 owned_block_protocol_trace[0%nat]3(fun n=>Z.of_N n)[{|context_block:=1;context_thread:=0|}][released_zero][MemoryEvent event].
Proof.
 intros next event Store;apply OwnedProtocolMemory;[| |constructor].
 - revert Store;vm_compute;intros Store;inversion Store;left;reflexivity.
 - revert Store;vm_compute;intros Store;inversion Store;right;repeat split;reflexivity.
Qed.
Lemma actual_other_store_reference:forall next event,other_store=Returned(next,event)->reference_trace Index64 a100_byte_memory_config stability_memory[MemoryEvent event]next.
Proof. intros next event Store;destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Store)as[Valid[Effect Rest]];eapply ReferenceMore;[eapply ReferenceWrite;[exact Valid|exact Effect]|constructor]. Qed.
Example actual_other_block_write_preserves_all_input_bytes:forall next event,other_store=Returned(next,event)->next 0%nat=stability_memory 0%nat.
Proof.
 intros next event Store;eapply owned_reference_protocol_preserves_input_allocation with(allocation:=stability_allocation GlobalDomain 4096 17).
 - eapply actual_other_store_protocol;exact Store.
 - eapply actual_other_store_reference;exact Store.
 - reflexivity.
 - reflexivity.
 - left;reflexivity.
 - cbn;intuition discriminate.
Qed.
Example actual_other_block_write_preserves_all_released_scratch_bytes:forall next event,other_store=Returned(next,event)->next 1%nat=stability_memory 1%nat.
Proof.
 intros next event Store;eapply owned_reference_protocol_preserves_released_scratch with(allocation:=stability_allocation(WorkgroupDomain 0)8192 23)(block:=0%N).
 - eapply actual_other_store_protocol;exact Store.
 - eapply actual_other_store_reference;exact Store.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Example actual_same_block_write_is_excluded_after_release:forall next event,
 traced_memref_store Index64 a100_byte_memory_config {|context_block:=0;context_thread:=0|}stability_memory
 {|view_allocation:=1;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[1];view_strides:=[1]|}[Bits Index 0](Bits(Integer W32)123)=Returned(next,event)->
 ~owned_block_publication_event[0%nat]3(fun n=>Z.of_N n)[released_zero]event.
Proof.
 intros next event Store;revert Store;vm_compute;intros Store;inversion Store;intros[Owner[[[Domain Mode]Input]|[[Domain Mode]|[Domain Rest]]]];discriminate.
Qed.
Example actual_eight_lane_complete_trace_has_first_release:forall initial final events,
 eight_initialized=Returned initial->run_trace eight_complete_schedule initial=Returned(final,events)->actual_release_prefix 0 eight_complete_schedule initial.
Proof.
 intros initial final events Init Run;eapply actual_release_prefix_from_changed_block;[exact Run| |].
 - revert Init;vm_compute;intros Eq;inversion Eq;reflexivity.
 - assert(Complete:eight_complete=Returned(final,events))by(unfold eight_complete;rewrite Init;cbn[bind_execution];exact Run).
   revert Complete;vm_compute;intros Eq;inversion Eq;reflexivity.
Qed.
Example actual_eight_lane_release_has_reachable_before_and_after:forall initial final events,
 eight_initialized=Returned initial->run_trace eight_complete_schedule initial=Returned(final,events)->exists before after index publication,
 reachable_collective initial before /\reachable_collective initial after /\traced_action(ReleaseBlock index)before=Returned(after,[PublicationEvent publication]) /\publication_block publication=0%N /\single_barrier_released 0(collective_publications before)=false /\single_barrier_released 0(collective_publications after)=true.
Proof. intros initial final events Init Run;eapply actual_release_prefix_is_reachable;eapply actual_eight_lane_complete_trace_has_first_release;eassumption. Qed.
Example incomplete_eight_lane_release_is_blocked:match bind_execution eight_initialized(run_trace(repeat(AdvanceThread 0)6++[ReleaseBlock 0]))with Blocked _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_release_cannot_finish:match bind_execution eight_initialized(run_trace eight_before_release_schedule)with Returned(state,_)=>collective_finishedb state|_=>true end=false.
Proof. vm_compute;reflexivity. Qed.
