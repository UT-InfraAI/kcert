(** Ready candidate accesses are actual source accesses with source-derived separation. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Progress
 OperationalConfluence OperationalCommutation PhaseAdmission.
From Kcert.Analyses Require Import scheduling.PendingOwnerQueue execution.PendingWriteFrame.
From Kcert.Analyses Require Import fusion.FusedExecutionRelation fusion.FusedLaunchParticipants fusion.FusedPendingOrigin fusion.FusedSourceHistoryFrame fusion.FusedPendingSourceHistory collective.CollectiveGenerationFrame.
Import ListNotations.
Section Ready.
Variable parameters:list(nat*runtime_type).
Variable values:list runtime_binding.
Variable owned:list nat.
Variable root:structured_region.
Variable origin:runtime_environment.
Variable settings:interleaving_settings.
Variable initial_memory:byte_memory.
Variable cut:barrier_state.
Variable source_events:list byte_access_event.
Let relation:=fused_execution_relation parameters values owned root origin settings initial_memory cut source_events.
Variable initial:barrier_state.
Variable certificate:phase_source_certificate initial.
Variable before:barrier_state.
Variable prefix:list barrier_action.
Hypothesis Before:reachable_collective initial before.
Hypothesis Prefix:run_trace prefix before=Returned(cut,map MemoryEvent source_events).
Hypothesis Uniform:block_generations_uniform(collective_threads cut).
Hypothesis Heads:Forall zero_generation_barrier(collective_threads cut).
Theorem fused_relation_pending_origins:forall source pending candidate,
 relation source pending candidate->pending_source_generation_origin(collective_threads source)pending.
Proof.
 intros source pending candidate Relation;destruct(fused_relation_history _ _ _ _ _ _ _ _ _ _ _ _ Relation)as[schedule[events Run]].
 eapply fused_pool_pending_generation_origins;[exact(fused_relation_pool _ _ _ _ _ _ _ _ _ _ _ _ Relation)|].
 eapply source_history_pending_owner_coverage;[exact Prefix|exact Run|].
 intros observed Member;apply in_map_iff in Member as[event[<- Member]];apply in_map;
 apply(fused_relation_events _ _ _ _ _ _ _ _ _ _ _ _ Relation);exact Member.
Qed.
Theorem fused_relation_ready_access:forall source pending candidate index thread next memory event,
 relation source pending candidate->nth_error(collective_threads source)index=Some thread->
 nth_error(collective_threads candidate)index=Some thread->pending_owner_queue(participant_owner thread)pending=[]->
 step_collective_thread(collective_settings candidate)(collective_capabilities candidate)thread(collective_memory candidate)=Returned(next,memory)->
 collective_access(collective_settings candidate)thread(collective_memory candidate)=Returned(Some event)->
 exists after written,step_collective_thread(collective_settings source)(collective_capabilities source)thread(collective_memory source)=Returned(after,written)/\
 collective_access(collective_settings source)thread(collective_memory source)=Returned(Some event).
Proof.
 intros source pending candidate index thread next memory event Relation SourceAt CandidateAt Empty CandidateStep CandidateAccess.
 pose proof Relation as Whole.
 destruct Relation as[[schedule[events Run]]Pool Memory Included[SourceSettings CandidateSettings]Capabilities Publications].
 destruct(fused_successful_step_runnable _ _ _ _ _ _ CandidateStep)as[Waiting Live].
 assert(Reach:reachable_collective initial source).
 { eapply fused_relation_source_reachable;[exact Before|exact Prefix|exact Whole]. }
 destruct(source_local_safety _ (phase_operational _ certificate)source Reach index thread SourceAt Waiting Live)as[after[written SourceStep]].
 destruct(collective_access_exists _ _ _ _ _ _ SourceStep)as[observation Access].
 destruct(fused_ready_advance_from_history parameters values owned root origin initial_memory initial certificate before prefix cut
  (map MemoryEvent source_events)schedule source events(collective_threads candidate)pending(collective_memory candidate)index thread
  after written observation Before Prefix Run
  ltac:(intros observed Member;apply in_map_iff in Member as[selected[<- Member]];apply in_map;apply Included;exact Member)
  Uniform Heads ltac:(rewrite SourceSettings;exact Pool)SourceAt CandidateAt Empty ltac:(rewrite SourceSettings;exact Memory)SourceStep Access)
  as[predicted[Step[Recorded Rest]]].
 assert(Settings:collective_settings source=collective_settings candidate)by congruence.
 rewrite Settings in Recorded;rewrite CandidateAccess in Recorded;injection Recorded as Same;subst observation.
 exists after,written;split;assumption.
Qed.
Theorem fused_relation_ready_pending_independent:forall source pending candidate index thread next memory event,
 relation source pending candidate->nth_error(collective_threads source)index=Some thread->
 nth_error(collective_threads candidate)index=Some thread->pending_owner_queue(participant_owner thread)pending=[]->
 step_collective_thread(collective_settings candidate)(collective_capabilities candidate)thread(collective_memory candidate)=Returned(next,memory)->
 collective_access(collective_settings candidate)thread(collective_memory candidate)=Returned(Some event)->
 forall earlier,In earlier pending->~Ordering.byte_conflict earlier event.
Proof.
 intros source pending candidate index thread next memory event Relation SourceAt CandidateAt Empty Step Access earlier Member.
 destruct(fused_relation_ready_access _ _ _ _ _ _ _ _ Relation SourceAt CandidateAt Empty Step Access)as[after[written[SourceStep SourceAccess]]].
 destruct(fused_relation_history _ _ _ _ _ _ _ _ _ _ _ _ Relation)as[schedule[events Run]].
 assert(CurrentReach:reachable_collective cut source)by(eapply run_trace_reachable;[constructor|exact Run]).
 eapply admitted_ready_step_pending_independent;
 [exact certificate|exact Before|exact Prefix|exact Run| | | |apply(fused_relation_pending_origins _ _ _ Relation)|
 exact SourceAt|exact SourceStep|exact SourceAccess|exact Member|reflexivity].
 - intros observed Present;apply in_map_iff in Present as[selected[<- Present]];apply in_map;
   apply(fused_relation_events _ _ _ _ _ _ _ _ _ _ _ _ Relation);exact Present.
 - eapply reachable_generation_uniform;[exact Uniform|exact CurrentReach].
 - eapply reachable_zero_generation_barrier;[exact Heads|exact CurrentReach].
Qed.
End Ready.
