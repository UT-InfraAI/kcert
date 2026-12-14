(** Exact local trace fragments embed in the actual collective scheduler. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace OperationalCommutation.
From Kcert.Analyses Require Import base.EnvironmentAgreement readonly.ReadonlyScheduling memory.LoadScheduling prefix.PurePrefix scheduling.ScheduledControl scheduling.ScheduledThread scheduling.ScheduledAccess collective.CollectiveThreadExecution collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
Import ListNotations.
Inductive scheduled_local_trace iw cfg context:thread_control->byte_memory->list machine_event->thread_control->byte_memory->Prop:=
 |ScheduledTraceEmpty:forall control memory,scheduled_local_trace iw cfg context control memory[]control memory
 |ScheduledTraceStep:forall control memory next stored observation after final events,
 step_thread iw cfg context control memory=Returned(next,stored)->
 thread_access iw cfg context control memory=Returned observation->
 scheduled_local_trace iw cfg context next stored events after final->
 scheduled_local_trace iw cfg context control memory(observation_events observation++events)after final.
Lemma scheduled_trace_one:forall iw cfg context control memory next stored observation,
 step_thread iw cfg context control memory=Returned(next,stored)->thread_access iw cfg context control memory=Returned observation->
 scheduled_local_trace iw cfg context control memory(observation_events observation)next stored.
Proof. intros;rewrite <-(app_nil_r(observation_events observation));econstructor;[exact H|exact H0|constructor]. Qed.
Lemma scheduled_trace_two:forall iw cfg context control memory middle stored after final observation,
 step_thread iw cfg context control memory=Returned(middle,stored)->thread_access iw cfg context control memory=Returned None->
 step_thread iw cfg context middle stored=Returned(after,final)->thread_access iw cfg context middle stored=Returned observation->
 scheduled_local_trace iw cfg context control memory(observation_events observation)after final.
Proof. intros;change(scheduled_local_trace iw cfg context control memory(observation_events None++observation_events observation)after final).
 econstructor;[exact H|exact H0|apply scheduled_trace_one;assumption]. Qed.
Theorem scheduled_trace_collective_embed:forall settings capabilities context generation control memory events final final_memory,
 scheduled_local_trace(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 control memory events final final_memory->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->forall state index,
 collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 exists schedule,run_trace schedule state=Returned(nonwaiting_update state index context generation final final_memory,events).
Proof.
 intros settings capabilities context generation control memory events final final_memory Run;induction Run;
 intros Bound state index Settings Capabilities Memory Selected.
 - exists[];cbn[run_trace];unfold nonwaiting_update;rewrite(replace_collective_same _ _ _ Selected),<-Memory,with_collective_same;reflexivity.
 - assert(Advance:traced_action(AdvanceThread index)state=Returned(nonwaiting_update state index context generation next stored,observation_events observation)).
   { apply traced_advance_construct with(thread:=nonwaiting_thread context generation control);[exact Selected| |].
     - rewrite Settings,Capabilities,Memory;apply successful_nonwaiting_collective_step;assumption.
     - unfold collective_access;rewrite Settings,Memory;exact H0. }
   destruct(IHRun Bound(nonwaiting_update state index context generation next stored)index)
    as[schedule Later];try assumption;try reflexivity.
   + eapply replace_collective_lookup;exact Selected.
   + exists(AdvanceThread index::schedule);cbn[run_trace];rewrite Advance;cbn[bind_execution];rewrite Later;cbn[bind_execution].
     unfold nonwaiting_update;cbn[with_collective collective_threads collective_publications];rewrite replace_collective_overwrite;reflexivity.
Qed.
Theorem scheduled_ready_trace_advance:forall iw cfg context source target memory,
 scheduled_ready source target->target<>ThreadFinished->
 (source<>ThreadFinished->exists after final,step_thread iw cfg context source memory=Returned(after,final))->
 scheduled_window_enabled iw cfg context source memory->
 exists after changed final observation,
 step_thread iw cfg context target memory=Returned(changed,final)/\thread_access iw cfg context target memory=Returned observation/\
 scheduled_local_trace iw cfg context source memory(observation_events observation)after final/\scheduled_controls iw context after changed.
Proof.
 intros iw cfg context source target memory Ready Runnable Available Window.
 assert(SourceRunning:source<>ThreadFinished)by(intro Finished;inversion Ready;subst;congruence).
 destruct(Available SourceRunning)as[after[final Step]].
 inversion Ready as[|expected types body changed env other rest later Regions Agree Rest];subst;[contradiction|].
 inversion Regions;subst.
 - destruct(scheduled_end_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agree Rest Step)as[actual[Actual Next]].
   exists after,actual,final,None;split;[exact Actual|];split;[reflexivity|];split;[apply scheduled_trace_one;[exact Step|reflexivity]|constructor;exact Next].
 - destruct(scheduled_regular_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 Agree Rest Step)as[actual[Actual Next]].
   destruct(step_thread_access_exists _ _ _ _ _ _ _ Step)as[observation Observed].
   exists after,actual,final,observation;split;[exact Actual|];split.
   + rewrite <-(scheduled_ordinary_access iw cfg context first second following next expected types env other rest later memory H Agree);exact Observed.
   + split;[apply scheduled_trace_one;assumption|constructor;exact Next].
 - destruct(Window H)as[middle[local[First Second]]].
   destruct(scheduled_pair_commutes iw cfg context first second following next expected types env other rest later memory middle local memory H H0 Agree Rest First Second)
    as[Memory[loaded[completed[Load[PureRun Next]]]]].
   assert(Context:check_execution_context iw context=Returned tt).
   { unfold eval_instruction_in_context in First;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Check;try discriminate;reflexivity. }
   pose proof(proj1(andb_true_iff _ _)H)as[Pure Independent].
   destruct(readonly_independence_primitives _ _ Independent)as[FirstPrimitive SecondPrimitive].
   assert(SourceFirst:step_thread iw cfg context(ThreadRunning expected types(RegionDo first(RegionDo second following))env rest)memory=
    Returned(ThreadRunning expected types(RegionDo second following)middle rest,memory)).
   { rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner FirstPrimitive Context),First;reflexivity. }
   assert(SourceSecond:step_thread iw cfg context(ThreadRunning expected types(RegionDo second following)middle rest)memory=
    Returned(ThreadRunning expected types following local rest,memory)).
   { rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner SecondPrimitive Context),Second;reflexivity. }
   assert(TargetStep:step_thread iw cfg context(ThreadRunning expected types(RegionDo second(RegionDo first next))other later)memory=
    Returned(ThreadRunning expected types(RegionDo first next)loaded later,memory)).
   { rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner SecondPrimitive Context),Load;reflexivity. }
   destruct(step_thread_access_exists _ _ _ _ _ _ _ TargetStep)as[observation Observed].
   exists(ThreadRunning expected types following local rest),(ThreadRunning expected types(RegionDo first next)loaded later),memory,observation.
   split;[exact TargetStep|];split;[exact Observed|];split.
   + apply scheduled_trace_two with(middle:=ThreadRunning expected types(RegionDo second following)middle rest)(stored:=memory);try assumption.
     * destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity.
     * rewrite(scheduled_crossing_access iw cfg context first second env other memory middle memory expected types following(RegionDo first next)rest later Independent Agree First);exact Observed.
   + eapply ScheduledPending;[exact Pure|exact PureRun|exact Next].
Qed.
Theorem scheduled_pending_trace_advance:forall iw cfg context source expected types first following env local rest memory,
 pure_prefix_instruction first=true->eval_pure_instruction iw context first env=Returned local->
 scheduled_ready source(ThreadRunning expected types following local rest)->
 exists changed,step_thread iw cfg context(ThreadRunning expected types(RegionDo first following)env rest)memory=Returned(changed,memory)/\
 thread_access iw cfg context(ThreadRunning expected types(RegionDo first following)env rest)memory=Returned None/\
 scheduled_local_trace iw cfg context source memory[]source memory/\scheduled_controls iw context source changed.
Proof.
 intros iw cfg context source expected types first following env local rest memory Pure Run Ready.
 assert(Primitive:primitive_instruction first=true)by(destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity).
 assert(Context:check_execution_context iw context=Returned tt).
 { unfold eval_pure_instruction in Run;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Check;try discriminate;reflexivity. }
 exists(ThreadRunning expected types following local rest);split.
 - rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context).
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure),Run;reflexivity.
 - split;[destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity|];split;[constructor|constructor;exact Ready].
Qed.
Theorem scheduled_frontier_prefix:forall iw cfg context source target memory event,
 scheduled_controls iw context source target->scheduled_window_enabled iw cfg context source memory->
 thread_access iw cfg context target memory=Returned(Some event)->exists prepared,
 scheduled_local_trace iw cfg context source memory[]prepared memory/\thread_access iw cfg context prepared memory=Returned(Some event).
Proof.
 intros iw cfg context source target memory event Coupled Window Access.
 destruct Coupled as[source target Ready|source expected types first following env local rest Pure PureRun Ready].
 - inversion Ready as[|expected types body changed env other rest later Regions Agree Rest];subst;[discriminate|].
   inversion Regions;subst;[discriminate| |].
   + exists(ThreadRunning expected types(RegionDo first following)env rest);split;[constructor|].
     rewrite(scheduled_ordinary_access iw cfg context first second following next expected types env other rest later memory H Agree);exact Access.
   + destruct(Window H)as[middle[local[First Second]]].
     pose proof(proj1(andb_true_iff _ _)H)as[Pure Independent].
     destruct(readonly_independence_primitives _ _ Independent)as[FirstPrimitive SecondPrimitive].
     assert(Context:check_execution_context iw context=Returned tt).
     { unfold eval_instruction_in_context in First;destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:Check;try discriminate;reflexivity. }
     exists(ThreadRunning expected types(RegionDo second following)middle rest);split.
     * change(scheduled_local_trace iw cfg context(ThreadRunning expected types(RegionDo first(RegionDo second following))env rest)memory
        (observation_events None)(ThreadRunning expected types(RegionDo second following)middle rest)memory).
       apply scheduled_trace_one.
       -- rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner FirstPrimitive Context),First;reflexivity.
       -- destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity.
     * rewrite(scheduled_crossing_access iw cfg context first second env other memory middle memory expected types following(RegionDo first next)rest later Independent Agree First);exact Access.
 - destruct first;cbn[pure_prefix_instruction]in Pure;try discriminate;discriminate.
Qed.
