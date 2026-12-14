(** Adjacent scheduling transports every complete collective admission field. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep LaunchContext Interleaving Barrier Trace Progress CollectiveRank PhaseAdmission
 OperationalFork OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import scheduling.ScheduledPool scheduling.ScheduledAdvance scheduling.ScheduledRelease scheduling.ScheduledFrontier.
Import ListNotations.
Lemma scheduled_collective_unfinished:forall settings capabilities thread memory next final,
 step_collective_thread settings capabilities thread memory=Returned(next,final)->thread_state(collective_thread thread)<>ThreadFinished.
Proof.
 intros settings capabilities thread memory next final Step Finished;unfold step_collective_thread in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|r| |r|r];cbn[bind_execution]in Step;try discriminate.
 destruct(collective_wait thread);[discriminate|];rewrite Finished in Step;unfold step_thread in Step.
 destruct(check_execution_context _ _)as[[]|r| |r|r];discriminate.
Qed.
Theorem scheduled_action_simulation:forall initial(certificate:operational_source_certificate initial)source target action next events,
 reachable_collective initial source->scheduled_state source target->traced_action action target=Returned(next,events)->
 exists schedule after,run_trace schedule source=Returned(after,events)/\scheduled_state after next.
Proof.
 intros initial certificate source target[index|index]next events Reach Related Step.
 - destruct(traced_advance_origin _ _ _ _ Step)as[thread[thread_after[memory[observation[Selected[Advance[Access[Next Events]]]]]]]].
   destruct(scheduled_admitted_advance _ certificate _ _ _ _ Reach Related Selected
    (step_collective_nonwaiting _ _ _ _ _ _ Advance)(scheduled_collective_unfinished _ _ _ _ _ _ Advance))
    as[schedule[first[second[recorded[Source[Target Coupled]]]]]].
   rewrite Step in Target;inversion Target;subst;exists schedule,first;auto.
 - destruct(scheduled_release_action _ _ _ _ _ Related Step)as[after[Source Coupled]].
   exists[ReleaseBlock index],after;split;[cbn[run_trace];rewrite Source;cbn[bind_execution];rewrite app_nil_r;reflexivity|exact Coupled].
Qed.
Theorem scheduled_reachable:forall initial target_initial(certificate:operational_source_certificate initial),
 scheduled_state initial target_initial->forall target,reachable_collective target_initial target->
 exists source,reachable_collective initial source/\scheduled_state source target.
Proof.
 intros initial target_initial certificate Initial target Reach;induction Reach as[|target final action events Reach IH Step].
 - exists initial;split;[constructor|exact Initial].
 - destruct IH as[source[SourceReach Related]].
   destruct(scheduled_action_simulation _ certificate _ _ _ _ _ SourceReach Related Step)as[schedule[after[Run Next]]].
   exists after;split;[eapply run_trace_reachable;eassumption|exact Next].
Qed.
Theorem scheduled_trace_original:forall initial(certificate:operational_source_certificate initial)schedule source target final events,
 reachable_collective initial source->scheduled_state source target->run_trace schedule target=Returned(final,events)->
 exists source_schedule original,run_trace source_schedule source=Returned(original,events)/\scheduled_state original final.
Proof.
 intros initial certificate schedule;induction schedule as[|action rest IH];intros source target final events Reach Related Run.
 - cbn[run_trace]in Run;inversion Run;subst;exists[],source;auto.
 - cbn[run_trace]in Run;destruct(traced_action action target)as[[middle first]|r| |r|r]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[last later]|r| |r|r]eqn:Tail;cbn[bind_execution]in Run;try discriminate;inversion Run;subst.
   destruct(scheduled_action_simulation _ certificate _ _ _ _ _ Reach Related Step)as[prefix[after[Prefix Next]]].
   assert(AfterReach:reachable_collective initial after)by(eapply run_trace_reachable;eassumption).
   destruct(IH _ _ _ _ AfterReach Next Tail)as[suffix[original[Suffix Final]]].
   exists(prefix++suffix),original;split;[rewrite run_trace_append,Prefix;cbn[bind_execution];rewrite Suffix;reflexivity|exact Final].
Qed.
Theorem scheduled_local_safety:forall initial(certificate:operational_source_certificate initial)source target,
 reachable_collective initial source->scheduled_state source target->collective_local_safety target.
Proof.
 intros initial certificate source target Reach Related index thread Selected Wait Runnable.
 destruct(scheduled_admitted_advance _ certificate _ _ _ _ Reach Related Selected Wait Runnable)as[schedule[first[second[events[Source[Target Coupled]]]]]].
 destruct(traced_advance_origin _ _ _ _ Target)as[active[after[memory[observation[Member[Step Rest]]]]]].
 rewrite Selected in Member;inversion Member;subst active;exists after,memory;exact Step.
Qed.
Definition scheduled_operational_certificate initial target_initial(certificate:operational_source_certificate initial)
 (Initial:scheduled_state initial target_initial):operational_source_certificate target_initial.
Proof.
 refine{|source_positive:=scheduled_collective_positive _ _ Initial(source_positive _ certificate);
 source_valid:=scheduled_collective_valid _ _ Initial(source_valid _ certificate);
 source_local_safety:=_;source_uniform:=_;source_independent_frontier:=_|}.
 - intros target Reach;destruct(scheduled_reachable _ _ certificate Initial _ Reach)as[source[Old Related]].
   exact(scheduled_local_safety _ certificate _ _ Old Related).
 - intros target Reach;destruct(scheduled_reachable _ _ certificate Initial _ Reach)as[source[Old Related]].
   apply(scheduled_collective_uniform _ _ Related);exact(source_uniform _ certificate _ Old).
 - intros target Reach;destruct(scheduled_reachable _ _ certificate Initial _ Reach)as[source[Old Related]].
   exact(scheduled_frontier_nonconflicting _ certificate _ _ Old Related).
Defined.
Definition scheduled_phase_certificate initial target_initial(certificate:phase_source_certificate initial)
 (Initial:scheduled_state initial target_initial):phase_source_certificate target_initial.
Proof.
 refine{|phase_operational:=scheduled_operational_certificate _ _(phase_operational _ certificate)Initial;
 phase_source_layouts:=_;phase_source_order:=_|}.
 - intros target Reach;destruct(scheduled_reachable _ _(phase_operational _ certificate)Initial _ Reach)as[source[Old Related]].
   apply(scheduled_state_layouts _ _ Related);exact(phase_source_layouts _ certificate _ Old).
 - intros schedule final events Run.
   destruct(scheduled_trace_original _(phase_operational _ certificate)_ _ _ _ _(ReachInitial _)Initial Run)as[source_schedule[original[Source Related]]].
   exact(phase_source_order _ certificate _ _ _ Source).
Defined.
