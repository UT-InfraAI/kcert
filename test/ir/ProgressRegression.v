(** * Actual completion certificates, maximal runs, and fair scheduler pauses *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace LaunchCoverage KernelArguments Progress.
From Kcert.Spec.profiles.a100_v0 Require Import Barrier.
From Kcert.Test.ir Require Import BarrierRegression InvocationRegression LaunchCoverageRegression.
Import ListNotations BarrierRegression.
Open Scope string_scope.
Definition context := participant_context (grid_participant InvocationRegression.single (xyz 0 0 0) (xyz 0 0 0)).
Definition returns := RegionEnd ReturnExit [].
Definition seed := {|seed_context:=context;seed_body:=returns;seed_environment:=argument_environment []|}.
Definition before : barrier_state := {|collective_settings:=grid_settings InvocationRegression.single;
  collective_capabilities:=a100_barrier_capabilities;collective_threads:=[start_collective (start_thread seed)];
  collective_memory:=fun _ => None;collective_publications:=[]|}.
Definition done_thread : barrier_thread := {|collective_thread:={|thread_context:=context;thread_state:=ThreadFinished|};
  collective_generation:=0;collective_wait:=None|}.
Definition after := with_collective before [done_thread] (collective_memory before) [].
Lemma initialized_before : initialize_full_launch (grid_settings InvocationRegression.single) a100_barrier_capabilities returns
  [{|participant_context:=context;participant_environment:=argument_environment []|}] (fun _ => None)=Returned before.
Proof. vm_compute. reflexivity. Qed.
Lemma real_return_step : traced_action (AdvanceThread 0) before=Returned (after,[]).
Proof. vm_compute. reflexivity. Qed.
Lemma before_unfinished : ~collective_finished before.
Proof. intros H. apply collective_finishedb_spec in H. vm_compute in H. discriminate. Qed.
Lemma after_finished : collective_finished after.
Proof. apply collective_finishedb_spec. reflexivity. Qed.
Lemma before_only_return_step : forall action next events,
  traced_action action before=Returned (next,events) -> next=after /\ events=[].
Proof.
  intros [index|index] next events H;destruct index as [|index];[vm_compute in H| |vm_compute in H| ];try discriminate.
  - inversion H;subst;auto.
  - unfold traced_action,collective_action,advance_collective in H. cbn in H. rewrite nth_error_nil in H. discriminate.
  - unfold traced_action,collective_action,release_block in H. cbn in H. rewrite nth_error_nil in H. discriminate.
Qed.
Lemma reachable_before_or_after : forall s, reachable_collective before s -> s=before \/ s=after.
Proof.
  intros s H. induction H;[left;reflexivity|]. destruct IHreachable_collective as [E|E];subst s.
  - destruct (before_only_return_step _ _ _ H0) as [En _]. right. exact En.
  - exfalso. apply (collective_finished_no_action after after_finished). exists action,next,events. exact H0.
Qed.
Definition certificate : progress_certificate before.
Proof.
  refine {|progress_variant:=fun s => if collective_finishedb s then 0%nat else 1%nat|}.
  - intros s Hr Hu. destruct (reachable_before_or_after _ Hr) as [E|E];subst s.
    + exists (AdvanceThread 0),after,[]. exact real_return_step.
    + contradiction Hu. exact after_finished.
  - intros s action next events Hr Hstep. destruct (reachable_before_or_after _ Hr) as [E|E];subst s.
    + destruct (before_only_return_step _ _ _ Hstep) as [En _]. subst next. vm_compute. lia.
    + exfalso. apply (collective_finished_no_action after after_finished). exists action,next,events. exact Hstep.
Defined.
Example the_initial_grid_is_complete : launch_pool_complete before.
Proof. eapply initialize_full_launch_sound;exact initialized_before. Qed.
Example a_real_return_reaches_the_completed_state : run_trace [AdvanceThread 0] before=Returned (after,[]).
Proof. vm_compute. reflexivity. Qed.
Example zero_transitions_leave_a_runnable_kernel : run_trace [] before=Returned (before,[]) /\ enabled_action before.
Proof. split;[reflexivity|exists (AdvanceThread 0),after,[];exact real_return_step]. Qed.
Example an_unfinished_prefix_is_not_maximal : ~maximal_finite_execution before [] before [].
Proof. intros [_ Hmax]. apply Hmax. exists (AdvanceThread 0),after,[]. exact real_return_step. Qed.
Example the_finished_return_is_maximal : maximal_finite_execution before [AdvanceThread 0] after [].
Proof. apply finished_execution_maximal;[vm_compute;reflexivity|exact after_finished]. Qed.
Example every_maximal_run_of_this_kernel_finishes : forall schedule next events,
  maximal_finite_execution before schedule next events -> collective_finished next.
Proof. exact (maximal_execution_finished before certificate). Qed.
Example this_certificate_bounds_the_number_of_actual_transitions : forall schedule next events,
  run_trace schedule before=Returned (next,events) -> (length schedule<=1)%nat.
Proof.
  intros. pose proof (run_trace_variant_bound before certificate schedule before next events (ReachInitial before) H) as Hb.
  change (length schedule+progress_variant before certificate next<=1)%nat in Hb. lia.
Qed.
Example successful_source_completion_does_not_admit_a_constant_variant : forall cert : progress_certificate before,
  progress_variant before cert before<>progress_variant before cert after.
Proof.
  intros cert E. pose proof (progress_decreases before cert before (AdvanceThread 0) after [] (ReachInitial before) real_return_step). lia.
Qed.
Definition paused_states n := if (n<=?3)%nat then before else after.
Definition paused_choices n := if (n=?3)%nat then Some (AdvanceThread 0) else None.
Definition no_events (_ : nat) : list machine_event := [].
Lemma pauses_are_actual_stutters : stuttering_execution before paused_states paused_choices no_events.
Proof.
  split;[reflexivity|]. intros [|[|[|[|n]]]];cbn;try (split;reflexivity);try reflexivity.
Qed.
Lemma paused_stream_is_fair : transition_fair paused_states paused_choices.
Proof.
  intros n Hu. unfold paused_states in Hu. destruct (n<=?3)%nat eqn:E.
  - exists 3%nat. split;[apply Nat.leb_le;exact E|discriminate].
  - contradiction Hu. exact after_finished.
Qed.
Example finite_scheduler_pauses_do_not_prevent_completion : exists k,
  collective_finished (paused_states k) /\ launch_pool_complete (paused_states k).
Proof.
  destruct (fair_stuttering_execution_complete_grid before certificate paused_states paused_choices no_events
    the_initial_grid_is_complete pauses_are_actual_stutters paused_stream_is_fair) as [k [Hg Hf]].
  exists k. auto.
Qed.
Example this_paused_execution_finishes_after_four_clock_steps : collective_finished (paused_states 4).
Proof. exact after_finished. Qed.
Example fair_completion_holds_from_every_later_clock_step : forall n, exists k,
  (n<=k)%nat /\ collective_finished (paused_states k).
Proof. exact (fair_stuttering_execution_finishes before certificate paused_states paused_choices no_events pauses_are_actual_stutters paused_stream_is_fair). Qed.
Example a_permanently_paused_unfinished_kernel_is_not_fair : ~transition_fair (fun _ => before) (fun _ => None).
Proof.
  intros H. destruct (H 0%nat before_unfinished) as [k [_ Hchosen]]. contradiction.
Qed.
Example an_already_completed_kernel_can_pause_forever : transition_fair (fun _ => after) (fun _ => None).
Proof. intros n H. contradiction H. exact after_finished. Qed.
Example no_infinite_sequence_of_successful_actions_has_this_certificate : forall states actions events,
  ~infinite_execution before states actions events.
Proof. exact (progress_no_infinite_execution before certificate). Qed.
Example complete_runs_preserve_the_full_grid : forall schedule next events,
  maximal_finite_execution before schedule next events -> launch_pool_complete next /\ collective_finished next.
Proof. intros. eapply (maximal_execution_preserves_full_grid before certificate);[exact the_initial_grid_is_complete|exact H]. Qed.
