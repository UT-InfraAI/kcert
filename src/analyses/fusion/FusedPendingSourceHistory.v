(** Later-phase replay gets pending-access independence from actual source history. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace Progress PhaseAdmission Ordering
 OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import scheduling.PendingOwnerQueue admission.PrefixIndependenceAdmission admission.IndependentCollectiveAdmission.
From Kcert.Analyses Require Import collective.CollectivePoolExecution.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import FiniteMemory.
From Kcert.Analyses Require Import execution.PendingWriteFrame.
From Kcert.Analyses Require Import publication.PendingReleaseFrame.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants.
From Kcert.Analyses Require Import collective.CollectiveGenerationFrame collective.SourceAlignedPrefixPool.
Import ListNotations.

Definition pending_source_generation_origin threads pending:=Forall(fun event=>exists thread,
 In thread threads/\event_owner event=physical_access_context(thread_context(collective_thread thread))/\collective_generation thread=0%N)pending.
Theorem pending_source_generations_separate_later_access:forall settings threads pending thread memory event,
 block_generations_uniform threads->Forall zero_generation_barrier threads->
 pending_source_generation_origin threads pending->In thread threads->
 collective_access settings thread memory=Returned(Some event)->
 forall earlier,In earlier pending->context_block(event_owner earlier)<>context_block(event_owner event).
Proof.
 intros settings threads pending thread memory event Uniform Heads Origins Member Access earlier Earlier.
 destruct(proj1(Forall_forall _ _)Origins earlier Earlier)as[original[Original[Owner Zero]]].
 rewrite Owner,(collective_actual_access_owner _ _ _ _ Access).
 eapply later_access_differs_from_initial_generation;[exact Uniform|exact Heads|exact Member|exact Original|exact Zero|exact Access].
Qed.
Theorem admitted_ready_step_pending_independent:forall initial(certificate:phase_source_certificate initial)state prefix cut first_events
 suffix current later pending index thread next after observation,
 reachable_collective initial state->run_trace prefix state=Returned(cut,first_events)->
 run_trace suffix cut=Returned(current,later)->incl(map MemoryEvent pending)first_events->
 block_generations_uniform(collective_threads current)->Forall zero_generation_barrier(collective_threads current)->
 pending_source_generation_origin(collective_threads current)pending->
 nth_error(collective_threads current)index=Some thread->
 step_collective_thread(collective_settings current)(collective_capabilities current)thread(collective_memory current)=Returned(next,after)->
 collective_access(collective_settings current)thread(collective_memory current)=Returned observation->
 forall earlier event,In earlier pending->observation=Some event->~byte_conflict earlier event.
Proof.
 intros initial certificate state prefix cut first_events suffix current later pending index thread next after observation
 Reach Prefix Suffix Included Uniform Heads Origins Selected Step Access earlier event Earlier Observed;subst observation.
 set(finish:=with_collective current(replace_collective index next(collective_threads current))after(collective_publications current)).
 assert(Advance:traced_action(AdvanceThread index)current=Returned(finish,[MemoryEvent event])).
 { unfold finish;apply traced_advance_construct with(thread:=thread)(observation:=Some event);[exact Selected|exact Step|exact Access]. }
 assert(Future:run_trace(suffix++[AdvanceThread index])cut=Returned(finish,later++[MemoryEvent event])).
 { rewrite run_trace_append,Suffix;cbn[run_trace bind_execution];rewrite Advance;cbn[bind_execution];rewrite app_nil_r;reflexivity. }
 eapply admitted_prefix_future_block_independent;
 [exact certificate|exact Reach|exact Prefix|exact Future|exact Included| | |exact Earlier].
 - apply in_or_app;right;left;reflexivity.
 - intros other Member;eapply pending_source_generations_separate_later_access;
   [exact Uniform|exact Heads|exact Origins|eapply nth_error_In;exact Selected|exact Access|exact Member].
Qed.

Theorem pending_source_generation_included:forall threads pending remaining,
 pending_source_generation_origin threads pending->incl remaining pending->pending_source_generation_origin threads remaining.
Proof.
 intros threads pending remaining Origins Included;apply Forall_forall;intros event Member;apply(proj1(Forall_forall _ _)Origins);apply Included;exact Member.
Qed.
Theorem pending_source_generation_ready_advance:forall threads pending index old next,
 pending_source_generation_origin threads pending->nth_error threads index=Some old->
 pending_owner_queue(physical_access_context(thread_context(collective_thread old)))pending=[]->
 pending_source_generation_origin(replace_collective index next threads)pending.
Proof.
 intros threads pending index old next Origins Selected Empty;apply Forall_forall;intros event Member.
 destruct(proj1(Forall_forall _ _)Origins event Member)as[original[Present[Owner Zero]]].
 apply In_nth_error in Present as[position At].
 assert(Different:position<>index).
 { intro Same;subst position;assert(original=old)by congruence;subst original.
   assert(Inside:In event(pending_owner_queue(physical_access_context(thread_context(collective_thread old)))pending)).
   { apply pending_owner_queue_member;split;[exact Member|exact Owner]. }
   rewrite Empty in Inside;contradiction. }
 exists original;split;[|split;assumption].
 eapply nth_error_In;rewrite replace_collective_frame;[exact At|exact Different].
Qed.
Theorem pending_source_generation_release:forall threads pending block,
 pending_source_generation_origin threads pending->
 (forall event,In event pending->context_block(event_owner event)<>block)->
 pending_source_generation_origin(map(release_thread block)threads)pending.
Proof.
 intros threads pending block Origins Other;apply Forall_forall;intros event Member.
 destruct(proj1(Forall_forall _ _)Origins event Member)as[original[Present[Owner Zero]]].
 exists(release_thread block original);split;[apply in_map;exact Present|].
 assert(Different:block_of_thread original<>block)by(unfold block_of_thread;rewrite<-Owner;apply Other;exact Member).
 rewrite(release_thread_other_block _ _ Different);split;assumption.
Qed.
Theorem fused_released_block_has_no_pending_owner:forall parameters values owned root origin settings initial_memory pending source candidate block token,
 fused_launch_pool parameters values owned root origin settings initial_memory pending source candidate->
 pending_source_generation_origin source pending->forallb(waiting_matches token)(block_participants block candidate)=true->
 forall event,In event pending->context_block(event_owner event)<>block.
Proof.
 intros parameters values owned root origin settings initial_memory pending source candidate block token Pool Origins Ready.
 pose proof(pending_release_pool_owners _ _(fused_pool_pending_pairs _ _ _ _ _ _ _ _ _ _ Pool))as Owners.
 eapply released_block_has_no_pending_publications with(owners:=collective_owners candidate).
 - apply Forall_forall;intros event Member.
   destruct(proj1(Forall_forall _ _)Origins event Member)as[thread[Present[Owner Zero]]].
   rewrite<-Owners,Owner;unfold collective_owners,pool_owners;rewrite !map_map;apply in_map_iff;exists thread;split;[reflexivity|exact Present].
 - apply Forall_forall;intros owner Member Block.
   unfold collective_owners,pool_owners in Member;apply in_map_iff in Member as[physical[Own Member]].
   apply in_map_iff in Member as[thread[Equal Member]];subst physical.
   assert(Match:waiting_matches token thread=true).
   { apply(proj1(forallb_forall _ _)Ready);apply filter_In;split;[exact Member|].
     apply N.eqb_eq;unfold block_of_thread;rewrite Own;exact Block. }
   destruct(waiting_matches_sound _ _ Match)as[wait[Waiting Rest]].
   apply In_nth_error in Member as[index At].
   destruct(fused_pool_lookup _ _ _ _ _ _ _ _ _ _ _ _ Pool At)as[original[Original Pair]].
   assert(Empty:pending_owner_queue(physical_access_context(thread_context(collective_thread thread)))pending=[]).
   { destruct Pair;[exact H|discriminate]. }
   rewrite<-Own;exact Empty.
Qed.

Theorem admitted_fused_ready_advance:forall parameters values owned root origin initial_memory
 initial(certificate:phase_source_certificate initial)state prefix cut first_events suffix current later candidate pending
 memory index thread next ahead_after observation,
 reachable_collective initial state->run_trace prefix state=Returned(cut,first_events)->
 run_trace suffix cut=Returned(current,later)->incl(map MemoryEvent pending)first_events->
 block_generations_uniform(collective_threads cut)->Forall zero_generation_barrier(collective_threads cut)->
 pending_source_generation_origin(collective_threads current)pending->
 fused_launch_pool parameters values owned root origin(collective_settings current)initial_memory pending(collective_threads current)candidate->
 nth_error(collective_threads current)index=Some thread->nth_error candidate index=Some thread->
 pending_owner_queue(physical_access_context(thread_context(collective_thread thread)))pending=[]->
 pending_write_frame(launch_index_width(settings_limits(collective_settings current)))(settings_memory(collective_settings current))
  pending memory(collective_memory current)->
 step_collective_thread(collective_settings current)(collective_capabilities current)thread(collective_memory current)=Returned(next,ahead_after)->
 collective_access(collective_settings current)thread(collective_memory current)=Returned observation->
 exists after,step_collective_thread(collective_settings current)(collective_capabilities current)thread memory=Returned(next,after)/\
 collective_access(collective_settings current)thread memory=Returned observation/\
 pending_write_frame(launch_index_width(settings_limits(collective_settings current)))(settings_memory(collective_settings current))pending after ahead_after/\
 fused_launch_pool parameters values owned root origin(collective_settings current)initial_memory pending
  (replace_collective index next(collective_threads current))(replace_collective index next candidate).
Proof.
 intros parameters values owned root origin initial_memory initial certificate state prefix cut first_events suffix current later candidate pending
 memory index thread next ahead_after observation Reach Prefix Suffix Included CutUniform CutHeads Origins Pool Selected Candidate Queue Frame Step Access.
 assert(Future:reachable_collective cut current)by(eapply run_trace_reachable;[constructor|exact Suffix]).
 eapply fused_pool_ready_advance;
 [exact Pool|exact Selected|exact Candidate|exact Queue|exact Frame|exact Step|exact Access|].
 eapply admitted_ready_step_pending_independent;
 [exact certificate|exact Reach|exact Prefix|exact Suffix|exact Included| | |exact Origins|exact Selected|exact Step|exact Access].
 - eapply reachable_generation_uniform;[exact CutUniform|exact Future].
 - eapply reachable_zero_generation_barrier;[exact CutHeads|exact Future].
Qed.
