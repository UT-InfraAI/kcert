(** Every scheduled candidate advance has an exact reachable source fragment. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress CollectiveRank
 OperationalFork OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import scheduling.ScheduledControl scheduling.ScheduledThread scheduling.ScheduledPool scheduling.ScheduledBarrier scheduling.ScheduledSourceProgress scheduling.ScheduledLocalTrace collective.CollectiveThreadExecution collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
Import ListNotations.
Lemma scheduled_updated_states:forall source target index first second memory,
 scheduled_state source target->scheduled_thread(collective_settings source)first second->
 scheduled_state(with_collective source(replace_collective index first(collective_threads source))memory(collective_publications source))
 (with_collective target(replace_collective index second(collective_threads target))memory(collective_publications target)).
Proof.
 intros source target index first second memory Related Threads;constructor;cbn[collective_settings collective_capabilities collective_memory collective_publications collective_threads with_collective].
 - exact(scheduled_settings _ _ Related).
 - exact(scheduled_capabilities _ _ Related).
 - reflexivity.
 - exact(scheduled_publications _ _ Related).
 - apply scheduled_pool_replace;[exact(scheduled_threads _ _ Related)|exact Threads].
Qed.
Lemma scheduled_nonwaiting_updates:forall source target index context generation first second memory,
 scheduled_state source target->scheduled_controls(launch_index_width(settings_limits(collective_settings source)))
 (PhysicalContext(settings_limits(collective_settings source))context)first second->
 scheduled_state(nonwaiting_update source index context generation first memory)(nonwaiting_update target index context generation second memory).
Proof. intros;apply scheduled_updated_states;[exact H|constructor;cbn;try reflexivity;exact H0]. Qed.
Lemma scheduled_barrier_access_none:forall iw cfg context control memory,
 ordinary_control_headb control=false->thread_access iw cfg context control memory=Returned None.
Proof. intros iw cfg context[expected types[kind ids|instruction following]env rest|]memory Head;try discriminate;
 destruct instruction;try discriminate;reflexivity. Qed.
Theorem scheduled_local_advance_construct:forall source target index context generation control candidate after changed final observation,
 scheduled_state source target->
 nth_error(collective_threads source)index=Some(nonwaiting_thread context generation control)->
 nth_error(collective_threads target)index=Some(nonwaiting_thread context generation candidate)->
 check_bound_launch_context(settings_limits(collective_settings source))(settings_shape(collective_settings source))context=Returned tt->
 scheduled_local_trace(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))context)control(collective_memory source)(observation_events observation)after final->
 step_thread(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))context)candidate(collective_memory source)=Returned(changed,final)->
 thread_access(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))context)candidate(collective_memory source)=Returned observation->
 scheduled_controls(launch_index_width(settings_limits(collective_settings source)))(PhysicalContext(settings_limits(collective_settings source))context)after changed->
 exists schedule first second,run_trace schedule source=Returned(first,observation_events observation)/\
 traced_action(AdvanceThread index)target=Returned(second,observation_events observation)/\scheduled_state first second.
Proof.
 intros source target index context generation control candidate after changed final observation Related Selected TargetSelected Bound Run Step Access Coupled.
 destruct(scheduled_trace_collective_embed(collective_settings source)(collective_capabilities source)context generation control(collective_memory source)
 (observation_events observation)after final Run Bound source index eq_refl eq_refl eq_refl Selected)as[schedule Source].
 exists schedule,(nonwaiting_update source index context generation after final),(nonwaiting_update target index context generation changed final).
 split;[exact Source|];split.
 - apply traced_advance_construct with(thread:=nonwaiting_thread context generation candidate);[exact TargetSelected| |].
   + rewrite <-(scheduled_settings _ _ Related),<-(scheduled_capabilities _ _ Related),<-(scheduled_memory _ _ Related).
     apply successful_nonwaiting_collective_step;assumption.
   + unfold collective_access;rewrite <-(scheduled_settings _ _ Related),<-(scheduled_memory _ _ Related);exact Access.
 - apply scheduled_nonwaiting_updates;assumption.
Qed.
Theorem scheduled_admitted_advance:forall initial(certificate:operational_source_certificate initial)source target index thread,
 reachable_collective initial source->scheduled_state source target->nth_error(collective_threads target)index=Some thread->
 collective_wait thread=None->thread_state(collective_thread thread)<>ThreadFinished->
 exists schedule first second events,run_trace schedule source=Returned(first,events)/\
 traced_action(AdvanceThread index)target=Returned(second,events)/\scheduled_state first second.
Proof.
 intros initial certificate source target index thread Reach Related TargetSelected Wait Runnable.
 destruct(scheduled_pool_nth_right _ _ _ _ _(scheduled_threads _ _ Related)TargetSelected)as[original[Selected Threads]].
 assert(FirstWait:collective_wait original=None)by(apply(scheduled_thread_nonwaiting _ _ _ Threads);exact Wait).
 assert(FirstRunning:thread_state(collective_thread original)<>ThreadFinished).
 { intro Finished;apply Runnable;apply(proj1(scheduled_controls_finished _ _ _ _(scheduled_active _ _ _ Threads)));exact Finished. }
 destruct(source_local_safety _ certificate _ Reach _ _ Selected FirstWait FirstRunning)as[after[final SourceStep]].
 pose proof(scheduled_collective_bound _ _ _ _ _ _ SourceStep)as Bound.
 pose proof(scheduled_admitted_window_enabled _ certificate _ _ _ Reach Selected FirstWait)as Window.
 destruct original as[[context control]generation first_wait],thread as[[other candidate]next_generation next_wait].
 cbn[collective_wait]in FirstWait,Wait;subst first_wait next_wait.
 destruct Threads as[Context Generation Controls Waits];cbn[collective_thread thread_context collective_generation thread_state]in Context,Generation,Controls;subst other next_generation.
 cbn[collective_thread thread_state]in Runnable.
 cbn[collective_thread thread_context]in Bound.
 destruct Controls as[control candidate Ready|control expected types pure following env local rest Pure PureRun Ready].
 - destruct(ordinary_control_headb control)eqn:Ordinary.
   + destruct(scheduled_ordinary_origin(collective_settings source)(collective_capabilities source)(nonwaiting_thread context generation control)
      (collective_memory source)after final eq_refl Ordinary SourceStep)as[active[Active _]].
     cbn[nonwaiting_thread collective_thread thread_context thread_state]in Active.
     destruct(scheduled_ready_trace_advance _ _ _ _ _ _ Ready Runnable ltac:(intros;exists active,final;exact Active)Window)
      as[first_control[second_control[memory[observation[Step[Access[Trace Coupled]]]]]]].
     destruct(scheduled_local_advance_construct _ _ _ _ _ _ _ _ _ _ _ Related Selected TargetSelected Bound Trace Step Access Coupled)
      as[schedule[first[second[Source[Target Next]]]]];exists schedule,first,second,(observation_events observation);auto.
   + assert(TargetOrdinary:ordinary_control_headb candidate=false)by(rewrite <-(scheduled_ready_ordinary _ _ Ready);exact Ordinary).
     assert(Paired:scheduled_thread(collective_settings source)(nonwaiting_thread context generation control)(nonwaiting_thread context generation candidate)).
     { constructor;cbn;try reflexivity;constructor;exact Ready. }
     destruct(scheduled_barrier_thread_advance _ _ _ _ _ _ _ Paired Ready eq_refl Ordinary SourceStep)as[changed[Changed Pair]].
     set(first:=with_collective source(replace_collective index after(collective_threads source))final(collective_publications source)).
     set(second:=with_collective target(replace_collective index changed(collective_threads target))final(collective_publications target)).
     assert(Source:traced_action(AdvanceThread index)source=Returned(first,[])).
     { apply traced_advance_construct with(thread:=nonwaiting_thread context generation control)(observation:=None);[exact Selected|exact SourceStep|].
       unfold collective_access;apply scheduled_barrier_access_none;exact Ordinary. }
     assert(Target:traced_action(AdvanceThread index)target=Returned(second,[])).
     { apply traced_advance_construct with(thread:=nonwaiting_thread context generation candidate)(observation:=None);[exact TargetSelected| |].
       - rewrite <-(scheduled_settings _ _ Related),<-(scheduled_capabilities _ _ Related),<-(scheduled_memory _ _ Related);exact Changed.
       - unfold collective_access;apply scheduled_barrier_access_none;exact TargetOrdinary. }
     exists[AdvanceThread index],first,second,[];split;[cbn[run_trace];rewrite Source;reflexivity|];split;[exact Target|apply scheduled_updated_states;assumption].
 - destruct(scheduled_pending_trace_advance(launch_index_width(settings_limits(collective_settings source)))
    (settings_memory(collective_settings source))(PhysicalContext(settings_limits(collective_settings source))context)
    control expected types pure following env local rest(collective_memory source)Pure PureRun Ready)
    as[changed[Step[Access[Trace Coupled]]]].
   destruct(scheduled_local_advance_construct source target index context generation control
    (ThreadRunning expected types(RegionDo pure following)env rest)control changed(collective_memory source)None
    Related Selected TargetSelected Bound Trace Step Access Coupled)
    as[schedule[first[second[Source[Target Next]]]]];exists schedule,first,second,[];auto.
Qed.
