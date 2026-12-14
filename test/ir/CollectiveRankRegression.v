(** * Derived progress for an actual two-thread block barrier *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadRank Interleaving Barrier Trace Progress CollectiveRank.
From Kcert.Spec.profiles.a100_v0 Require Import Barrier.
From Kcert.Test.ir Require Import BarrierRegression.
Import ListNotations BarrierRegression.
Open Scope Z_scope.
Definition returns := RegionEnd ReturnExit [].
Definition seed tid := {|seed_context:=context tid;seed_body:=program;seed_environment:=env (42+tid)|}.
Definition initial_thread tid := start_collective (start_thread (seed tid)).
Definition token : barrier_occurrence := {|occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0|}.
Definition waiting_thread tid : barrier_thread := {|collective_thread:=collective_thread (initial_thread tid);
  collective_generation:=0;collective_wait:=Some {|wait_occurrence:=token;wait_resume:=initial_thread_control returns (env (42+tid))|}|}.
Definition released_thread tid : barrier_thread := {|collective_thread:={|thread_context:=context tid;thread_state:=initial_thread_control returns (env (42+tid))|};
  collective_generation:=1;collective_wait:=None|}.
Definition finished_thread tid : barrier_thread := {|collective_thread:={|thread_context:=context tid;thread_state:=ThreadFinished|};
  collective_generation:=1;collective_wait:=None|}.
Definition before : barrier_state := {|collective_settings:=settings;collective_capabilities:=a100_barrier_capabilities;
  collective_threads:=[initial_thread 0;initial_thread 1];collective_memory:=memory;collective_publications:=[]|}.
Definition left_wait := with_collective before [waiting_thread 0;initial_thread 1] memory [].
Definition right_wait := with_collective before [initial_thread 0;waiting_thread 1] memory [].
Definition both_wait := with_collective before [waiting_thread 0;waiting_thread 1] memory [].
Definition publication : barrier_publication := {|publication_block:=0;publication_occurrence:=token;
  publication_participants:=[{|context_block:=0;context_thread:=0|};{|context_block:=0;context_thread:=1|}]|}.
Definition released := with_collective before [released_thread 0;released_thread 1] memory [publication].
Definition left_done := with_collective released [finished_thread 0;released_thread 1] memory [publication].
Definition right_done := with_collective released [released_thread 0;finished_thread 1] memory [publication].
Definition both_done := with_collective released [finished_thread 0;finished_thread 1] memory [publication].
Definition checkpoints := [before;left_wait;right_wait;both_wait;released;left_done;right_done;both_done].
Lemma initial_state_checked : initialize_barriers settings a100_barrier_capabilities program participants memory=Returned before.
Proof. vm_compute. reflexivity. Qed.
Lemma checkpoint_next : forall s action next events,
  In s checkpoints -> traced_action action s=Returned (next,events) -> In next checkpoints.
Proof.
  intros s [index|index] next events Hin H.
  all: destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]];subst s;destruct index as [|[|index]].
  all: try (unfold traced_action,collective_action,advance_collective,release_block in H;cbn in H;rewrite nth_error_nil in H;discriminate).
  all: vm_compute in H;try discriminate;inversion H;subst next events;clear H;unfold checkpoints;cbn [In];tauto.
Qed.
Lemma reachable_checkpoint : forall s,reachable_collective before s -> In s checkpoints.
Proof. intros s H. induction H;[left;reflexivity|eapply checkpoint_next;eassumption]. Qed.
Lemma checkpoint_safety : forall s,In s checkpoints -> collective_local_safety s.
Proof.
  intros s Hin. destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]];subst s.
  all: intros [|[|index]] thread E Hw Hf;cbn in E;try (rewrite nth_error_nil in E;discriminate).
  all: inversion E;subst thread;clear E;vm_compute in Hw,Hf|-*;try discriminate;try (exfalso;apply Hf;reflexivity).
  all: eexists _,_;reflexivity.
Qed.
Lemma checkpoint_uniform : forall s,In s checkpoints -> collective_uniform s.
Proof.
  intros s Hin. destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]];subst s.
  all: intros thread wait Hthread Hw peer Hpeer;cbn in Hthread;destruct Hthread as [E|[E|[]]];subst thread;cbn in Hw;try discriminate;inversion Hw;subst wait;clear Hw.
  all: cbn in Hpeer;destruct Hpeer as [E|[E|[]]];subst peer.
  all: first [left;vm_compute;reflexivity|right;split;[reflexivity|discriminate]].
Qed.
Definition certificate : progress_certificate before := initialized_structural_progress_certificate settings a100_barrier_capabilities
  program participants memory before initial_state_checked
  (fun s Hr=>checkpoint_safety s (reachable_checkpoint s Hr))
  (fun s Hr=>checkpoint_uniform s (reachable_checkpoint s Hr)).
Example the_initial_pool_reserves_six_units : collective_weight before=6.
Proof. vm_compute. reflexivity. Qed.
Example one_arrival_consumes_one_unit : collective_weight left_wait=5.
Proof. vm_compute. reflexivity. Qed.
Example two_arrivals_leave_four_units : collective_weight both_wait=4.
Proof. vm_compute. reflexivity. Qed.
Example full_release_consumes_both_wait_credits : collective_weight released=2.
Proof. vm_compute. reflexivity. Qed.
Example all_threads_finished_has_zero_weight : collective_weight both_done=0.
Proof. vm_compute. reflexivity. Qed.
Example the_actual_schedule_completes : run_trace [AdvanceThread 0;AdvanceThread 1;ReleaseBlock 0;AdvanceThread 0;AdvanceThread 1]
  before=Returned (both_done,[PublicationEvent publication]).
Proof. vm_compute. reflexivity. Qed.
Example partial_arrival_has_an_enabled_peer : enabled_action left_wait.
Proof.
  apply collective_conditions_enabled.
  - eapply (collective_action_valid (AdvanceThread 0) before left_wait);[eapply initialize_barriers_valid;exact initial_state_checked|vm_compute;reflexivity].
  - apply checkpoint_safety. unfold checkpoints;cbn [In];tauto.
  - apply checkpoint_uniform. unfold checkpoints;cbn [In];tauto.
  - intros H. apply collective_finishedb_spec in H. vm_compute in H. discriminate.
Qed.
Example all_arrivals_enable_release : enabled_action both_wait.
Proof.
  apply collective_pending_enabled.
  - eapply (run_barrier_schedule_valid [AdvanceThread 0;AdvanceThread 1] before both_wait);[eapply initialize_barriers_valid;exact initial_state_checked|vm_compute;reflexivity].
  - apply checkpoint_uniform. unfold checkpoints;cbn [In];tauto.
  - reflexivity.
  - reflexivity.
Qed.
Example every_maximal_schedule_finishes : forall schedule next events,
  maximal_finite_execution before schedule next events -> collective_finished next.
Proof. exact (maximal_execution_finished before certificate). Qed.
Example the_structural_certificate_bounds_all_successful_schedules : forall schedule next events,
  run_trace schedule before=Returned (next,events) -> (List.length schedule<=6)%nat.
Proof. intros. pose proof (run_trace_variant_bound before certificate schedule before next events (ReachInitial before) H) as Hb.
  change (List.length schedule+collective_variant next<=6)%nat in Hb. lia. Qed.
Example an_infinite_successful_schedule_is_impossible : forall states actions events,~infinite_execution before states actions events.
Proof. exact (progress_no_infinite_execution before certificate). Qed.
Example fair_scheduler_pauses_preserve_eventual_completion : forall states choices events,
  stuttering_execution before states choices events -> transition_fair states choices -> forall n,exists k,(n<=k)%nat /\ collective_finished (states k).
Proof. exact (fair_stuttering_execution_finishes before certificate). Qed.
Example a_complete_schedule_exists_from_every_prefix : forall s,reachable_collective before s -> exists schedule next events,
  run_trace schedule s=Returned (next,events) /\ collective_finished next /\ (List.length schedule<=collective_variant s)%nat.
Proof. exact (progress_complete_run_exists before certificate). Qed.
Definition mismatched_thread : barrier_thread := {|collective_thread:=collective_thread (waiting_thread 1);collective_generation:=0;
  collective_wait:=Some {|wait_occurrence:={|occurrence_site:=8;occurrence_loops:=[];occurrence_generation:=0|};
    wait_resume:=initial_thread_control returns (env 43)|}|}.
Definition divergent := with_collective before [waiting_thread 0;mismatched_thread] memory [].
Example different_dynamic_tokens_fail_the_uniform_condition : ~collective_uniform divergent.
Proof.
  intros H. specialize (H (waiting_thread 0) {|wait_occurrence:=token;wait_resume:=initial_thread_control returns (env 42)|}
    ltac:(left;reflexivity) eq_refl mismatched_thread ltac:(cbn;auto)).
  destruct H as [H|[H _]];vm_compute in H;discriminate.
Qed.
Definition early_finished := with_collective before [waiting_thread 0;finished_thread 1] memory [].
Example a_finished_peer_cannot_satisfy_a_pending_barrier : ~collective_uniform early_finished.
Proof.
  intros H. specialize (H (waiting_thread 0) {|wait_occurrence:=token;wait_resume:=initial_thread_control returns (env 42)|}
    ltac:(left;reflexivity) eq_refl (finished_thread 1) ltac:(cbn;auto)).
  destruct H as [H|[_ H]];[vm_compute in H;discriminate|apply H;reflexivity].
Qed.
Example divergent_waits_cannot_release : release_block 0 divergent=Blocked "barrier participants not ready".
Proof. vm_compute. reflexivity. Qed.
Example positive_rank_alone_does_not_enable_divergent_waits : collective_positive divergent /\
  existsb runnable_threadb (collective_threads divergent)=false /\ release_block 0 divergent=Blocked "barrier participants not ready".
Proof. split;[repeat constructor|split;reflexivity]. Qed.
Example divergent_waits_still_have_no_infinite_successful_path : forall states actions events,~infinite_execution divergent states actions events.
Proof. intros. apply collective_positive_no_infinite_execution. repeat constructor. Qed.
Definition unsafe_thread tid : barrier_thread := {|collective_thread:={|thread_context:=context tid;
  thread_state:=initial_thread_control (RegionDo (LoadInstruction 20 5 [7]%nat) returns) (env (42+tid))|};collective_generation:=0;collective_wait:=None|}.
Definition unsafe := with_collective before [unsafe_thread 0;unsafe_thread 1] (fun _=>None) [].
Example unknown_storage_fails_the_local_safety_condition : ~collective_local_safety unsafe.
Proof.
  intros H. destruct (H 0%nat (unsafe_thread 0) eq_refl eq_refl ltac:(discriminate)) as [next [memory E]].
  vm_compute in E. discriminate.
Qed.
Example the_unsafe_pool_still_has_a_positive_structural_measure : collective_weight unsafe=4.
Proof. vm_compute. reflexivity. Qed.
Example a_structural_bound_does_not_require_a_source_safety_claim : forall schedule next events,
  run_trace schedule unsafe=Returned (next,events) -> (List.length schedule+collective_variant next<=collective_variant unsafe)%nat.
Proof. intros. eapply (run_trace_structural_bound schedule unsafe next events);[repeat constructor|exact H]. Qed.
