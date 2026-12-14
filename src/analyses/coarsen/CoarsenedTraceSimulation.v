(** Arbitrary candidate actions and finite prefixes retain an actual source
    trace with exact memory and covered publication owners. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants Interleaving Barrier Trace
 Progress CollectiveRank OperationalConfluence OperationalCommutation OperationalFork BlockCommutation.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedCellState coarsen.CoarsenedWholeCells coarsen.CoarsenedGroupedPool coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedActualRelease coarsen.CoarsenedAdvanceSimulation coarsen.CoarsenedAdvanceProjection coarsen.CoarsenedOwnerProjection execution.OwnerProjectedTrace coalesce.CoalescedPoolStepFacts coalesce.CoalescedReachability scheduling.WorkgroupMemoryContext.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_release_trace_projection:forall limits factor original pair old new old_index new_index old_after new_after first second,
 checked_coarsened_launch limits factor original ->
 coarsened_grouped_pools factor original pair(collective_threads old)(collective_threads new) ->
 traced_action(ReleaseBlock old_index)old=Returned(old_after,[PublicationEvent first]) ->
 traced_action(ReleaseBlock new_index)new=Returned(new_after,[PublicationEvent second]) ->
 publication_block first=publication_block second ->
 owner_projected_trace(coarsened_owner factor)(fun block=>block)[PublicationEvent first][PublicationEvent second].
Proof.
 intros limits factor original pair old new old_index new_index old_after new_after first second Checked Groups Old New Block.
 destruct(traced_release_origin _ _ _ _ Old)as[logical[old_wait[Original[OldWaiting[OldGuards[OldReady[OldFinal OldEvents]]]]]]].
 destruct(traced_release_origin _ _ _ _ New)as[physical[new_wait[Selected[NewWaiting[NewGuards[NewReady[NewFinal NewEvents]]]]]]].
 injection OldEvents as First;injection NewEvents as Second.
 constructor;[|constructor];constructor;split;[symmetry;exact Block|].
 intros owner Member;rewrite First in Member;rewrite Second;cbn[release_publication publication_participants]in Member|-*.
 eapply coarsened_publication_owners_covered;[exact Checked|exact(cgp_source_order _ _ _ _ _ Groups)|exact(cgp_target_order _ _ _ _ _ Groups)|].
 assert(Same:block_of_thread logical=block_of_thread physical).
 { rewrite First,Second in Block;exact Block. }
 rewrite<-Same;exact Member.
Qed.

Section Simulation.
Variable bound:nat.
Variable limits:launch_limits.
Variable cfg:byte_memory_config.
Variable factor:Z.
Variable original:launch_shape.
Variable source:coarsened_phase_source.
Variable parameters:list nat.
Variable parents:nat->runtime_environment.
Variable roots setups:nat->nat->runtime_environment.
Variable initial:barrier_state.
Variable certificate:operational_source_certificate initial.
Hypothesis Plan:checked_coarsened_phase_plan limits factor original bound parameters source.
Let cells:=coarsened_whole_cells bound limits cfg factor original source parents setups.
Let old_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}.
Let new_settings:interleaving_settings:={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|}.
Let projected:=owner_projected_trace(coarsened_owner factor)(fun block=>block).
Hypothesis Metadata:forall index,(index<Z.to_nat(launch_participant_count(coarsened_launch factor original)))%nat ->
 coarsened_cell_setup bound limits factor original
 (launch_participant_context(coarsened_launch factor original)(Z.of_nat index))source(parents index)(roots index)(setups index).

Theorem coarsened_actual_action_simulated:forall old new action final events,
 reachable_collective initial old ->collective_settings old=old_settings ->collective_settings new=new_settings ->
 collective_capabilities new=collective_capabilities old ->collective_memory new=collective_memory old ->
 memory_nonprivate_domains(collective_memory old) ->cells(collective_threads old)(collective_threads new) ->
 traced_action action new=Returned(final,events) ->
 exists schedule after source_events,run_trace schedule old=Returned(after,source_events) /\
 projected source_events events /\reachable_collective initial after /\
 cells(collective_threads after)(collective_threads final) /\
 collective_memory final=collective_memory after /\memory_nonprivate_domains(collective_memory after).
Proof.
 intros old new action final events Reach OldSettings NewSettings Caps Memory Domains Groups Step.
 pose proof(proj1(coarsened_phase_plan_facts _ _ _ _ _ _ Plan))as Checked.
 destruct action as[index|index].
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[thread_after[stored[observation[Selected[Execute Rest]]]]]].
   assert(Setups:forall position selected,nth_error(collective_threads new)position=Some selected ->
   coarsened_cell_setup bound limits factor original
   (launch_participant_context(coarsened_launch factor original)(Z.of_nat position))source(parents position)(roots position)(setups position)).
   { intros position selected Found;apply Metadata.
     rewrite<-(coalesced_pool_order_length _ _(cgp_target_order _ _ _ _ _ Groups)).
     apply nth_error_Some;rewrite Found;discriminate. }
   destruct(coarsened_whole_enabled_advance bound limits cfg factor original source parameters parents roots setups initial certificate old new index thread
   Plan Reach OldSettings NewSettings Caps Memory Domains Groups Setups Selected
   (step_collective_nonwaiting _ _ _ _ _ _ Execute)(coalesced_successful_thread_unfinished _ _ _ _ _ _ Execute))
   as[after[target_after[schedule[old_events[new_events[Run[Advance[Fragment[Ready[Cells[Equal Safe]]]]]]]]]]].
   rewrite Step in Advance;injection Advance as <- <-.
   exists schedule,after,old_events;split;[exact Run|];split;[|auto].
   eapply coarsened_advance_trace_projection;[exact Checked|exact Groups|exact Selected|exact Fragment|exact Run].
 - destruct(coarsened_admitted_block_release bound limits cfg factor original source parents setups initial certificate old new index final events
   Checked Reach Groups Step)as[source_index[after[first[second[Old[Events[Block[Occurrence[Cells[OldMemory[NewMemory Ready]]]]]]]]]]].
   exists[ReleaseBlock source_index],after,[PublicationEvent first];split.
   + cbn[run_trace];rewrite Old;reflexivity.
   + split.
     * rewrite Events;eapply coarsened_release_trace_projection;[exact Checked|exact Groups|exact Old|rewrite<-Events;exact Step|exact Block].
     * split;[exact Ready|];split;[exact Cells|];rewrite OldMemory,NewMemory;auto.
Qed.

Theorem coarsened_actual_prefix_simulated:forall schedule old new final events,
 reachable_collective initial old ->collective_settings old=old_settings ->collective_settings new=new_settings ->
 collective_capabilities new=collective_capabilities old ->collective_memory new=collective_memory old ->
 memory_nonprivate_domains(collective_memory old) ->cells(collective_threads old)(collective_threads new) ->
 run_trace schedule new=Returned(final,events) ->
 exists source_schedule after source_events,run_trace source_schedule old=Returned(after,source_events) /\
 projected source_events events /\reachable_collective initial after /\
 cells(collective_threads after)(collective_threads final) /\
 collective_memory final=collective_memory after /\memory_nonprivate_domains(collective_memory after).
Proof.
 induction schedule as[|action remaining IH];intros old new final events Reach OldSettings NewSettings Caps Memory Domains Groups Run.
 - cbn[run_trace]in Run;injection Run as <- <-;exists[],old,[];split;[reflexivity|];split;[constructor|];auto.
 - cbn[run_trace]in Run.
   destruct(traced_action action new)as[[middle emitted]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace remaining middle)as[[last later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate.
   injection Run as <- <-.
   destruct(coarsened_actual_action_simulated old new action middle emitted Reach OldSettings NewSettings Caps Memory Domains Groups Step)
   as[prefix[matched[first[Source[Projected[Ready[Cells[Equal Safe]]]]]]]].
   assert(Static:collective_settings matched=collective_settings old /\collective_capabilities matched=collective_capabilities old).
   { eapply coalesced_reachable_static;eapply run_trace_reachable;[constructor|exact Source]. }
   destruct(IH matched middle last later Ready ltac:(rewrite(proj1 Static);exact OldSettings)
   ltac:(rewrite(traced_action_settings _ _ _ _ Step);exact NewSettings)
   ltac:(rewrite(coalesced_traced_capabilities _ _ _ _ Step),(proj2 Static);exact Caps)Equal Safe Cells Tail)
   as[suffix[after[second[Finish[Aligned Complete]]]]].
   exists(prefix++suffix),after,(first++second);split.
   + rewrite run_trace_append,Source;cbn[bind_execution];rewrite Finish;reflexivity.
   + split;[apply Forall2_app;assumption|exact Complete].
Qed.
End Simulation.
