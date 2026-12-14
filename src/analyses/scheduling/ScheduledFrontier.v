(** Silent preparation exposes both source frontiers before a conflict check. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
 OperationalFork OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import scheduling.ScheduledControl scheduling.ScheduledThread scheduling.ScheduledPool scheduling.ScheduledSourceProgress scheduling.ScheduledLocalTrace collective.CollectiveThreadExecution collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
Import ListNotations.
Theorem scheduled_frontier_thread_plan:forall initial(certificate:operational_source_certificate initial)source target index thread event,
 reachable_collective initial source->scheduled_state source target->nth_error(collective_threads target)index=Some thread->
 collective_wait thread=None->collective_access(collective_settings target)thread(collective_memory target)=Returned(Some event)->
 exists original prepared,nth_error(collective_threads source)index=Some original/\collective_wait original=None/\
 check_bound_launch_context(settings_limits(collective_settings source))(settings_shape(collective_settings source))(thread_context(collective_thread original))=Returned tt/\
 scheduled_local_trace(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))(thread_context(collective_thread original)))
 (thread_state(collective_thread original))(collective_memory source)[]prepared(collective_memory source)/\
 thread_access(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))(thread_context(collective_thread original)))prepared(collective_memory source)=Returned(Some event).
Proof.
 intros initial certificate source target index thread event Reach Related TargetSelected Wait Access.
 destruct(scheduled_pool_nth_right _ _ _ _ _(scheduled_threads _ _ Related)TargetSelected)as[original[Selected Thread]].
 assert(OldWait:collective_wait original=None)by(apply(scheduled_thread_nonwaiting _ _ _ Thread);exact Wait).
 assert(TargetRunning:thread_state(collective_thread thread)<>ThreadFinished).
 { intro Finished;unfold collective_access in Access;rewrite Finished in Access;discriminate. }
 assert(SourceRunning:thread_state(collective_thread original)<>ThreadFinished).
 { intro Finished;apply TargetRunning;apply(proj1(scheduled_controls_finished _ _ _ _(scheduled_active _ _ _ Thread)));exact Finished. }
 destruct(source_local_safety _ certificate _ Reach _ _ Selected OldWait SourceRunning)as[after[final Step]].
 pose proof(scheduled_collective_bound _ _ _ _ _ _ Step)as Bound.
 unfold collective_access in Access;rewrite <-(scheduled_settings _ _ Related),<-(scheduled_memory _ _ Related),<-(scheduled_context _ _ _ Thread)in Access.
 destruct(scheduled_frontier_prefix _ _ _ _ _ _(event)(scheduled_active _ _ _ Thread)
  (scheduled_admitted_window_enabled _ certificate _ _ _ Reach Selected OldWait)Access)as[prepared[Prefix Front]].
 exists original,prepared;repeat split;assumption.
Qed.
Theorem scheduled_prepared_frontiers_nonconflicting:forall initial(certificate:operational_source_certificate initial)source first second a b,
 reachable_collective initial source->first<>second->
 (exists thread prepared,nth_error(collective_threads source)first=Some thread/\collective_wait thread=None/\
 check_bound_launch_context(settings_limits(collective_settings source))(settings_shape(collective_settings source))(thread_context(collective_thread thread))=Returned tt/\
 scheduled_local_trace(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))(thread_context(collective_thread thread)))
 (thread_state(collective_thread thread))(collective_memory source)[]prepared(collective_memory source)/\
 thread_access(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))(thread_context(collective_thread thread)))prepared(collective_memory source)=Returned(Some a))->
 (exists thread prepared,nth_error(collective_threads source)second=Some thread/\collective_wait thread=None/\
 check_bound_launch_context(settings_limits(collective_settings source))(settings_shape(collective_settings source))(thread_context(collective_thread thread))=Returned tt/\
 scheduled_local_trace(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))(thread_context(collective_thread thread)))
 (thread_state(collective_thread thread))(collective_memory source)[]prepared(collective_memory source)/\
 thread_access(launch_index_width(settings_limits(collective_settings source)))(settings_memory(collective_settings source))
 (PhysicalContext(settings_limits(collective_settings source))(thread_context(collective_thread thread)))prepared(collective_memory source)=Returned(Some b))->
 ~byte_conflict a b.
Proof.
 intros initial certificate source first second a b Reach Different
  [left[prepared_left[Left[LeftWait[LeftBound[LeftPrefix LeftAccess]]]]]]
  [right[prepared_right[Right[RightWait[RightBound[RightPrefix RightAccess]]]]]].
 pose proof Left as OriginalLeft;pose proof Right as OriginalRight.
 rewrite(scheduled_nonwaiting_eta _ LeftWait)in Left;rewrite(scheduled_nonwaiting_eta _ RightWait)in Right.
 destruct(scheduled_trace_collective_embed(collective_settings source)(collective_capabilities source)
  (thread_context(collective_thread left))(collective_generation left)(thread_state(collective_thread left))(collective_memory source)
  []prepared_left(collective_memory source)LeftPrefix LeftBound source first eq_refl eq_refl eq_refl Left)as[left_schedule LeftRun].
 set(middle:=nonwaiting_update source first(thread_context(collective_thread left))(collective_generation left)prepared_left(collective_memory source))in *.
 assert(MiddleReach:reachable_collective initial middle)by(eapply run_trace_reachable;[exact Reach|exact LeftRun]).
 assert(RightInMiddle:nth_error(collective_threads middle)second=Some(nonwaiting_thread(thread_context(collective_thread right))(collective_generation right)(thread_state(collective_thread right)))).
 { unfold middle,nonwaiting_update;cbn[collective_threads with_collective];rewrite replace_collective_frame by congruence;exact Right. }
 destruct(scheduled_trace_collective_embed(collective_settings source)(collective_capabilities source)
  (thread_context(collective_thread right))(collective_generation right)(thread_state(collective_thread right))(collective_memory source)
  []prepared_right(collective_memory source)RightPrefix RightBound middle second eq_refl eq_refl eq_refl RightInMiddle)as[right_schedule RightRun].
 set(complete:=nonwaiting_update middle second(thread_context(collective_thread right))(collective_generation right)prepared_right(collective_memory source))in *.
 assert(CompleteReach:reachable_collective initial complete)by(eapply run_trace_reachable;[exact MiddleReach|exact RightRun]).
 assert(LeftComplete:nth_error(collective_threads complete)first=Some(nonwaiting_thread(thread_context(collective_thread left))(collective_generation left)prepared_left)).
 { unfold complete,middle,nonwaiting_update;cbn[collective_threads with_collective].
   rewrite replace_collective_frame by exact Different;eapply replace_collective_lookup;exact Left. }
 assert(RightComplete:nth_error(collective_threads complete)second=Some(nonwaiting_thread(thread_context(collective_thread right))(collective_generation right)prepared_right)).
 { unfold complete,nonwaiting_update;cbn[collective_threads with_collective];eapply replace_collective_lookup;exact RightInMiddle. }
 assert(LeftRunning:prepared_left<>ThreadFinished)by(intro Finished;rewrite Finished in LeftAccess;discriminate).
 assert(RightRunning:prepared_right<>ThreadFinished)by(intro Finished;rewrite Finished in RightAccess;discriminate).
 destruct(source_local_safety _ certificate _ CompleteReach _ _ LeftComplete eq_refl LeftRunning)as[left_after[left_memory LeftStep]].
 destruct(source_local_safety _ certificate _ CompleteReach _ _ RightComplete eq_refl RightRunning)as[right_after[right_memory RightStep]].
 pose proof(traced_advance_construct first complete _ _ _ (Some a)LeftComplete LeftStep LeftAccess)as LeftTrace.
 pose proof(traced_advance_construct second complete _ _ _ (Some b)RightComplete RightStep RightAccess)as RightTrace.
 eapply(source_independent_frontier _ certificate _ CompleteReach first second _ _ _ _ Different LeftTrace RightTrace);cbn;auto.
Qed.
Theorem scheduled_frontier_nonconflicting:forall initial(certificate:operational_source_certificate initial)source target,
 reachable_collective initial source->scheduled_state source target->frontier_nonconflicting target.
Proof.
 intros initial certificate source target Reach Related first second left right first_events second_events Different First Second a b LeftMember RightMember.
 destruct(traced_advance_origin _ _ _ _ First)as[left_thread[left_after[left_memory[left_observation[Left[LeftStep[LeftAccess[LeftState LeftEvents]]]]]]]].
 destruct(traced_advance_origin _ _ _ _ Second)as[right_thread[right_after[right_memory[right_observation[Right[RightStep[RightAccess[RightState RightEvents]]]]]]]].
 subst first_events second_events;destruct left_observation as[left_event|],right_observation as[right_event|];cbn in LeftMember,RightMember;try contradiction.
 destruct LeftMember as[Equal|False];[inversion Equal;subst left_event|contradiction].
 destruct RightMember as[RightEqual|RightFalse];[inversion RightEqual;subst right_event|contradiction].
 eapply(scheduled_prepared_frontiers_nonconflicting initial certificate source first second a b);[exact Reach|exact Different| |].
 - eapply(scheduled_frontier_thread_plan initial certificate);[exact Reach|exact Related|exact Left|eapply step_collective_nonwaiting;exact LeftStep|exact LeftAccess].
 - eapply(scheduled_frontier_thread_plan initial certificate);[exact Reach|exact Related|exact Right|eapply step_collective_nonwaiting;exact RightStep|exact RightAccess].
Qed.
