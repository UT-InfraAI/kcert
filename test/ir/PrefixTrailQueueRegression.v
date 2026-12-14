(** Observed nested-prefix trails and participant publication queues. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace Ordering Interleaving
 MemoryEquivalence MemoryTotality AddressBinding.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins readonly.ReadonlyFixedViews execution.IterationControl.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression.
From Kcert.Analyses Require Import scheduling.InferredThreadReplay prefix.InferredPrefixCursor execution.PendingWriteFrame prefix.InferredPrefixTrail scheduling.PendingOwnerQueue.
From Kcert.Test.ir Require Import InferredPrefixCursorRegression PendingWriteFrameRegression.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module W:=PendingWriteFrameRegression.

Example actual_nested_fused_prefix_has_a_faithful_write_trail:exists events,
 observed_thread_path Index64 F.fusion_config F.fusion_context C.cursor_start I.io_owned_memory C.cursor_end C.cursor_finish_memory events/\
 reference_trace Index64 F.fusion_config I.io_owned_memory(map MemoryEvent(write_trail events))C.cursor_finish_memory.
Proof.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ C.cursor_actual_prefix)as[events Path].
 exists events;split;[exact Path|apply reference_trace_write_projection;eapply observed_thread_path_reference;exact Path].
Qed.
Example nested_trail_replays_after_peer_writes:exists events next after observation rest,
 inferred_prefix_trail I.io_parameters I.io_values[1]%nat C.cursor_root C.cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory C.cursor_end events C.cursor_start/\
 step_thread Index64 F.fusion_config F.fusion_context C.cursor_start I.io_owned_after_scratch=Returned(next,after)/\
 thread_access Index64 F.fusion_config F.fusion_context C.cursor_start I.io_owned_after_scratch=Returned observation/\
 events=match observation with Some event=>event::rest|None=>rest end/\
 inferred_prefix_trail I.io_parameters I.io_values[1]%nat C.cursor_root C.cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory C.cursor_end rest next.
Proof.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ C.cursor_actual_prefix)as[events Path].
 assert(Trail:inferred_prefix_trail I.io_parameters I.io_values[1]%nat C.cursor_root C.cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory C.cursor_end events C.cursor_start).
 { eapply inferred_prefix_trail_initial;[exact C.cursor_initial_environment|exact Path]. }
 destruct(inferred_prefix_trail_enabled I.io_parameters I.io_schema I.io_values I.io_entries[1]%nat C.cursor_root C.cursor_origin
 Index64 F.fusion_config F.fusion_context I.io_owned_memory C.cursor_end I.io_contract_valid C.cursor_parameters
 (proj1 C.cursor_finite_checks)(proj1(proj2 C.cursor_finite_checks))(proj2(proj2 C.cursor_finite_checks))I.io_owned_caller_allocations_present
 events C.cursor_start I.io_owned_after_scratch Trail ltac:(discriminate)C.cursor_peer_memory)
 as[next[after[observation[rest[Step[Access[Events[Next Frame]]]]]]]].
 exists events,next,after,observation,rest;repeat split;assumption.
Qed.

Definition second_owner:access_context:={|context_block:=0;context_thread:=1|}.
Definition second_event:=access_event second_owner WriteAccess 1(F.fusion_allocation(WorkgroupDomain 0)1)4 Store32(Bits(Integer W32)31)[31;0;0;0].
Definition owned_pending:=[W.left_event;second_event].
Lemma second_owner_step:reference_event_step Index64 F.fusion_config I.io_owned_memory(MemoryEvent second_event)W.right_memory.
Proof.
 assert(Write:traced_runtime_memref_store Index64 F.fusion_config second_owner I.io_owned_memory
 (MemrefBinding(F.fusion_view 1 WorkgroupSpace))[Bits Index 1](ScalarBinding(Bits(Integer W32)31))=Returned(W.right_memory,second_event))by(vm_compute;reflexivity).
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Write)as[Valid[Effect Rest]];eapply ReferenceWrite;[exact Valid|exact Effect].
Qed.
Lemma second_owner_after_first:reference_event_step Index64 F.fusion_config W.left_memory(MemoryEvent second_event)W.pair_memory.
Proof.
 assert(Write:traced_runtime_memref_store Index64 F.fusion_config second_owner W.left_memory
 (MemrefBinding(F.fusion_view 1 WorkgroupSpace))[Bits Index 1](ScalarBinding(Bits(Integer W32)31))=Returned(W.pair_memory,second_event))by(vm_compute;reflexivity).
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Write)as[Valid[Effect Rest]];eapply ReferenceWrite;[exact Valid|exact Effect].
Qed.
Lemma owners_have_an_actual_pending_frame:pending_write_frame Index64 F.fusion_config owned_pending I.io_owned_memory W.pair_memory.
Proof.
 split;[repeat constructor|exists W.pair_memory;split;[|apply byte_memory_equiv_refl]].
 econstructor;[exact W.actual_left_event|econstructor;[exact second_owner_after_first|constructor]].
Qed.
Example each_participant_has_its_own_ordered_queue:
 pending_owner_queue F.fusion_owner owned_pending=[W.left_event]/\pending_owner_queue second_owner owned_pending=[second_event].
Proof. vm_compute;auto. Qed.
Example a_participant_can_pass_an_independent_peer_publication:exists remaining,
 pending_write_frame Index64 F.fusion_config remaining W.right_memory W.pair_memory/\
 pending_owner_queue second_owner remaining=[]/\
 pending_owner_queue F.fusion_owner remaining=[W.left_event].
Proof.
 destruct(pending_owner_frame_discharge Index64 F.fusion_config owned_pending I.io_owned_memory W.pair_memory second_owner second_event[]W.right_memory
 (proj2 each_participant_has_its_own_ordered_queue)owners_have_an_actual_pending_frame)
 as[remaining[Frame[Empty Others]]].
 - intros earlier Member Different;cbn in Member;destruct Member as[<-|[<-|[]]].
   + apply(proj1(pending_access_independentb_spec[W.left_event]second_event));[vm_compute;reflexivity|left;reflexivity].
   + exfalso;apply Different;reflexivity.
 - exact second_owner_step.
 - exists remaining;split;[exact Frame|];split;[exact Empty|rewrite Others;[exact(proj1 each_participant_has_its_own_ordered_queue)|discriminate]].
Qed.
Example a_participant_keeps_its_own_publication_order:
 pending_owner_queue F.fusion_owner W.pending_pair=[W.left_event;W.right_event].
Proof. vm_compute;reflexivity. Qed.
Example a_ready_participant_still_has_a_peer_in_its_block:
 pending_owner_queue second_owner[W.left_event]=[]/\pending_owner_queue F.fusion_owner[W.left_event]=[W.left_event].
Proof. vm_compute;auto. Qed.
Definition other_block_read:=access_event{|context_block:=1;context_thread:=0|}ReadAccess 3
 (F.fusion_allocation(WorkgroupDomain 1)28)0 Store32(Bits(Integer W32)28)[28;0;0;0].
Example a_released_other_block_can_access_its_own_scratch:pending_access_independentb owned_pending other_block_read=true.
Proof.
 eapply released_block_access_independent with(block:=1%N).
 - repeat constructor.
 - intros earlier Member;cbn in Member;destruct Member as[<-|[<-|[]]];discriminate.
 - intros selected Equal;injection Equal as <-;reflexivity.
Qed.
Example an_empty_release_queue_has_no_pending_owner_in_that_block:forall event,
 In event([]:list byte_access_event)->context_block(event_owner event)<>0%N.
Proof.
 eapply released_block_has_no_pending_publications with(owners:=[F.fusion_owner;second_owner]).
 - constructor.
 - repeat constructor;intros Equal;reflexivity.
Qed.

From Kcert.Analyses Require Import execution.StructuredControlFrame.
From Kcert.Analyses Require Import publication.InferredPublicationStep.
Definition single_publication_root:=RegionDo(StoreInstruction 1 70[2]%nat)(RegionEnd YieldExit[]).
Definition single_publication_start:=ThreadRunning YieldExit[]single_publication_root C.cursor_origin FinishThread.
Definition single_publication_end:=ThreadRunning YieldExit[](RegionEnd YieldExit[])C.cursor_origin FinishThread.
Definition single_publication_event:=access_event F.fusion_owner WriteAccess 1(F.fusion_allocation(WorkgroupDomain 0)1)0 Store32(Bits(Integer W32)0)[0;0;0;0].
Definition single_publication_after:=match step_thread Index64 F.fusion_config F.fusion_context single_publication_start I.io_owned_memory with
 |Returned(_,memory)=>memory|_=>I.io_owned_memory end.
Lemma single_publication_actual_step:
 step_thread Index64 F.fusion_config F.fusion_context single_publication_start I.io_owned_memory=Returned(single_publication_end,single_publication_after)/\
 thread_access Index64 F.fusion_config F.fusion_context single_publication_start I.io_owned_memory=Returned(Some single_publication_event).
Proof. vm_compute;auto. Qed.
Lemma single_publication_actual_trail:
 inferred_prefix_trail I.io_parameters I.io_values[1]%nat single_publication_root C.cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory single_publication_end[single_publication_event]single_publication_start.
Proof.
 eapply inferred_prefix_trail_initial;[exact C.cursor_initial_environment|].
 eapply ObservedThreadStep with(observation:=Some single_publication_event)(events:=[]);
 [exact(proj1 single_publication_actual_step)|exact(proj2 single_publication_actual_step)|constructor].
Qed.
Lemma single_publication_pending_frame:
 pending_write_frame Index64 F.fusion_config[single_publication_event]I.io_owned_memory single_publication_after.
Proof.
 split;[repeat constructor|exists single_publication_after;split;[|apply byte_memory_equiv_refl]].
 econstructor;[|constructor].
 destruct(thread_access_effect _ _ _ _ _ _ _ _(proj1 single_publication_actual_step)(proj2 single_publication_actual_step))as[[Same Read]|Write].
 - destruct Read as[Mode Rest];discriminate.
 - eapply ReferenceWrite;[exact(proj1(thread_access_valid _ _ _ _ _ _(proj2 single_publication_actual_step)))|exact Write].
Qed.
Example one_actual_publication_step_consumes_its_trail_and_owner_queue:exists remaining rest,
 inferred_prefix_trail I.io_parameters I.io_values[1]%nat single_publication_root C.cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory single_publication_end rest single_publication_end/\
 pending_write_frame Index64 F.fusion_config remaining single_publication_after single_publication_after/\
 pending_owner_queue F.fusion_owner remaining=write_trail rest.
Proof.
 destruct(inferred_publication_step I.io_parameters I.io_schema I.io_values I.io_entries[1]%nat single_publication_root C.cursor_origin
 Index64 F.fusion_config F.fusion_context I.io_owned_memory single_publication_end[single_publication_event]single_publication_start I.io_owned_memory
 single_publication_end single_publication_after(Some single_publication_event)[single_publication_event]single_publication_after
 I.io_contract_valid C.cursor_parameters ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)I.io_owned_caller_allocations_present
 single_publication_actual_trail ltac:(discriminate)ltac:(split;[apply memory_initialized_extension_refl|apply fixed_views_memory_agree_refl])
 (proj1 single_publication_actual_step)(proj2 single_publication_actual_step)single_publication_pending_frame ltac:(reflexivity))
 as[remaining[rest[Trail[Memory[Frame[Queue Others]]]]]].
 - intros earlier event[Equal|Empty]Different Observe Mode;[subst earlier;exfalso;apply Different;reflexivity|contradiction].
 - exists remaining,rest;auto.
Qed.
Example the_completed_publication_has_no_remaining_observations:forall events,
 inferred_prefix_trail I.io_parameters I.io_values[1]%nat single_publication_root C.cursor_origin Index64 F.fusion_config F.fusion_context I.io_owned_memory single_publication_end events single_publication_end->events=[].
Proof.
 intros events Trail;assert(Boundary:events=[]/\single_publication_end=single_publication_end).
 { eapply inferred_prefix_trail_at_boundary;[discriminate|exact Trail|reflexivity]. }
 exact(proj1 Boundary).
Qed.
