(** Actual silent schedules, complete publication coverage, and ordered byte
    events for four logical participants on two physical participants. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents Ordering PhaseAdmission.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedActualRelease coarsen.CoarsenedCellState coarsen.CoarsenedWholeCells coarsen.CoarsenedGroupedPool coarsen.CoarsenedInitialCell coarsen.CoarsenedAdvanceSupport coarsen.CoarsenedAdvanceSimulation coarsen.CoarsenedTraceSimulation coarsen.CoarsenedOwnerProjection execution.OwnerProjectedTrace scheduling.WorkgroupEventTransport collective.CollectivePostReplay coalesce.CoalescedPoolCorrespondence.
From Kcert.Test.ir Require Import CoarsenedEntryRegression CoarsenedCellRegression CoarsenedPhaseProgramRegression.
Import ListNotations.
Open Scope Z_scope.
Module E:=CoarsenedEntryRegression.
Module C:=CoarsenedCellRegression.
Module F:=CoarsenedPhaseProgramRegression.
Definition trace_parents:=fun _ :nat=>coarsened_parent_entry 100 F.planned_env.
Definition trace_source_pool:=map C.cell_prepared_member[0;1;2;3].
Definition trace_target_pool:=map(fun tid=>nonwaiting_thread(C.cell_context tid)0
 (initial_thread_control(coarsened_phase_program 2 F.planned_source_shape 100 F.planned_source)F.planned_env))[0;1].
Definition trace_old:=E.finished_state F.planned_source_shape trace_source_pool.
Definition trace_new:=E.finished_state F.planned_target_shape trace_target_pool.

Lemma trace_initial_cells:coarsened_whole_cells 100 a100_launch_limits F.planned_config 2 F.planned_source_shape
 F.planned_source trace_parents C.cell_setups trace_source_pool trace_target_pool.
Proof.
 constructor;[vm_compute;reflexivity|vm_compute;reflexivity|].
 intros index thread Selected;destruct index as[|[|index]];cbn[trace_target_pool map nth_error]in Selected;
 try(destruct index;discriminate);injection Selected as <-.
 all:apply coarsened_initial_cell;[vm_compute;reflexivity|exact E.initial_root_absent|reflexivity|].
 all:intros[|[|member]]Range;try(lia);vm_compute;reflexivity.
Qed.

Example generated_controller_advance_retains_every_source_member:
 exists next,traced_action(AdvanceThread 1)trace_new=Returned(next,[]) /\
 coarsened_whole_cells 100 a100_launch_limits F.planned_config 2 F.planned_source_shape F.planned_source
 trace_parents C.cell_setups(collective_threads trace_old)(collective_threads next).
Proof.
 eexists;eapply coarsened_whole_silent_advance;
 [exact C.cell_checked_launch|reflexivity|exact trace_initial_cells|reflexivity| | |].
 - vm_compute;reflexivity.
 - reflexivity.
 - eapply CoarsenedCellPreController with(cursor:=0%nat)(remaining:=0%nat).
   + split;[reflexivity|];split;[lia|];intros[|[|member]]Range;try(lia);eexists;split;reflexivity.
   + constructor.
Qed.

Example either_physical_thread_can_bind_its_truth_first:
 bind_execution(run_trace[AdvanceThread 1;AdvanceThread 0]trace_new)(fun '(state,events)=>
 Returned(collective_memory state,events))=Returned(F.planned_memory,[]).
Proof. vm_compute;reflexivity. Qed.

Example source_owner_three_projects_to_physical_owner_one:
 coarsened_owner 2{|context_block:=0;context_thread:=3|}={|context_block:=0;context_thread:=1|}.
Proof. reflexivity. Qed.
Example coarsening_keeps_a_different_block_distinct:
 coarsened_owner 2{|context_block:=7;context_thread:=3|}={|context_block:=7;context_thread:=1|}.
Proof. reflexivity. Qed.

Definition trace_publication pool:=coarsened_block_publication F.planned_source pool 0.
Example all_four_logical_publication_owners_are_covered:forall owner,
 In owner(publication_participants(trace_publication C.cell_source_pool)) ->
 In(coarsened_owner 2 owner)(publication_participants(trace_publication C.cell_target_pool)).
Proof.
 intros owner Member;eapply coarsened_publication_owners_covered;
 [exact C.cell_checked_launch|exact(CoarsenedGroupedPool.cgp_source_order _ _ _ _ _ C.cell_all_waiting)|
 exact(CoarsenedGroupedPool.cgp_target_order _ _ _ _ _ C.cell_all_waiting)|exact Member].
Qed.
Example a_publication_cannot_drop_the_second_physical_owner:
 ~owner_projected_publication(coarsened_owner 2)(fun block=>block)(trace_publication C.cell_source_pool)
 {|publication_block:=0;publication_occurrence:=publication_occurrence(trace_publication C.cell_target_pool);
 publication_participants:=[{|context_block:=0;context_thread:=0|}]|}.
Proof.
 intros[Block Cover];specialize(Cover {|context_block:=0;context_thread:=3|} ltac:(vm_compute;auto)).
 vm_compute in Cover;destruct Cover as[Impossible|[]];discriminate.
Qed.

Definition trace_access owner mode:byte_access_event:={|event_owner:={|context_block:=0;context_thread:=owner|};event_mode:=mode;
 event_allocation:=0;event_domain:=WorkgroupDomain 0;event_base:=0;event_offset:=0;event_width:=Store32;
 event_value:=Bits(Integer W32)42;event_bytes:=[42;0;0;0]|}.
Definition trace_before:=trace_access 0 WriteAccess.
Definition trace_after:=trace_access 3 ReadAccess.
Definition source_ordered_trace:=[MemoryEvent trace_before;PublicationEvent(trace_publication C.cell_source_pool);MemoryEvent trace_after].
Definition target_ordered_trace:=[MemoryEvent(event_with_owner(coarsened_owner 2(event_owner trace_before))trace_before);
 PublicationEvent(trace_publication C.cell_target_pool);MemoryEvent(event_with_owner(coarsened_owner 2(event_owner trace_after))trace_after)].
Lemma trace_projection:owner_projected_trace(coarsened_owner 2)(fun block=>block)source_ordered_trace target_ordered_trace.
Proof.
 constructor;[constructor|];constructor;[|constructor;[constructor|constructor]].
 constructor;split;[reflexivity|exact all_four_logical_publication_owners_are_covered].
Qed.
Example publication_transports_a_conflicting_store_load_order:phase_ordered_trace target_ordered_trace.
Proof.
 eapply(owner_projected_phase_order(coarsened_owner 2)(fun block=>block)(coarsened_owner_block 2));[exact trace_projection|].
 apply check_phase_ordered_trace_spec;vm_compute;reflexivity.
Qed.
Example projected_events_keep_exact_bytes_and_addresses:
 event_bytes(event_with_owner(coarsened_owner 2(event_owner trace_after))trace_after)=[42;0;0;0] /\
 event_address(event_with_owner(coarsened_owner 2(event_owner trace_after))trace_after)=0.
Proof. split;reflexivity. Qed.

Example actual_release_has_a_covered_original_publication:
 exists old_after new_after,
 traced_action(ReleaseBlock 0)C.cell_source_state=Returned(old_after,[PublicationEvent(trace_publication C.cell_source_pool)]) /\
 traced_action(ReleaseBlock 0)C.cell_target_state=Returned(new_after,[PublicationEvent(trace_publication C.cell_target_pool)]) /\
 owner_projected_trace(coarsened_owner 2)(fun block=>block)
 [PublicationEvent(trace_publication C.cell_source_pool)][PublicationEvent(trace_publication C.cell_target_pool)].
Proof.
 assert(Old:traced_action(ReleaseBlock 0)C.cell_source_state=Returned
 (with_collective C.cell_source_state(map(release_thread 0)C.cell_source_pool)F.planned_memory[trace_publication C.cell_source_pool],
 [PublicationEvent(trace_publication C.cell_source_pool)]))by(vm_compute;reflexivity).
 assert(New:traced_action(ReleaseBlock 0)C.cell_target_state=Returned
 (with_collective C.cell_target_state(map(release_thread 0)C.cell_target_pool)F.planned_memory[trace_publication C.cell_target_pool],
 [PublicationEvent(trace_publication C.cell_target_pool)]))by(vm_compute;reflexivity).
 do 2 eexists;split;[exact Old|];split;[exact New|].
 eapply coarsened_release_trace_projection with(old:=C.cell_source_state)(new:=C.cell_target_state);[exact C.cell_checked_launch|exact C.cell_all_waiting|exact Old|exact New|reflexivity].
Qed.
