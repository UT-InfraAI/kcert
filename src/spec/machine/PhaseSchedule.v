(** * A deterministic scheduler executes one unfinished block and one phase at a time *)
From Stdlib Require Import Lists.List Arith.Arith Arith.Wf_nat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress CollectiveRank
  OperationalFork OperationalConfluence BlockCommutation.
Import ListNotations.
Fixpoint first_index {A:Type} (predicate:A->bool) (values:list A) : option nat := match values with
  | []=>None | value::rest=>if predicate value then Some 0%nat else option_map S (first_index predicate rest) end.
Lemma first_index_some : forall (A:Type) predicate (values:list A) index,
  first_index predicate values=Some index -> exists value,nth_error values index=Some value /\ predicate value=true.
Proof.
  intros A predicate values. induction values as [|value rest IH];intros index E;cbn in E;[discriminate|].
  destruct (predicate value) eqn:Ep.
  - inversion E;subst index. exists value. auto.
  - destruct (first_index predicate rest) as [other|] eqn:Er;cbn in E;[|discriminate]. inversion E;subst index.
    destruct (IH other eq_refl) as [next [En Epn]]. exists next. auto.
Qed.
Lemma first_index_none : forall (A:Type) predicate (values:list A),
  first_index predicate values=None -> forall value,In value values -> predicate value=false.
Proof.
  intros A predicate values. induction values as [|head rest IH];intros E value Hin;[contradiction|]. cbn in E.
  destruct (predicate head) eqn:Eh;[discriminate|]. destruct (first_index predicate rest) as [index|] eqn:Er;[discriminate|].
  destruct Hin as [He|Hin];[subst value;exact Eh|apply IH;[reflexivity|exact Hin]].
Qed.
Lemma first_index_minimal : forall (A:Type) predicate (values:list A) index,
  first_index predicate values=Some index -> forall before value,(before<index)%nat -> nth_error values before=Some value -> predicate value=false.
Proof.
  intros A predicate values. induction values as [|head rest IH];intros index E before value Hlt En;cbn in E;[discriminate|].
  destruct (predicate head) eqn:Eh.
  - inversion E;subst index. lia.
  - destruct (first_index predicate rest) as [other|] eqn:Er;cbn in E;[|discriminate]. inversion E;subst index.
    destruct before as [|before];cbn in En.
    + inversion En;subst value. exact Eh.
    + exact (IH other eq_refl before value ltac:(lia) En).
Qed.
Definition unfinished_threadb thread := negb (thread_finishedb (collective_thread thread) &&
  match collective_wait thread with None=>true | Some _=>false end).
Lemma unfinished_threadb_spec : forall thread,unfinished_threadb thread=true <->
  thread_state (collective_thread thread)<>ThreadFinished \/ collective_wait thread<>None.
Proof.
  intros thread. unfold unfinished_threadb,thread_finishedb.
  destruct (thread_state (collective_thread thread));destruct (collective_wait thread);cbn;split;intros H;try discriminate;try tauto;
    try (left;discriminate);try (right;discriminate).
Qed.
Definition runnable_blockb block thread := N.eqb (block_of_thread thread) block && runnable_threadb thread.
Definition phase_choice state := match first_index unfinished_threadb (collective_threads state) with
  | None=>None
  | Some index=>match nth_error (collective_threads state) index with
    | None=>None
    | Some thread=>match first_index (runnable_blockb (block_of_thread thread)) (collective_threads state) with
      | Some active=>Some (AdvanceThread active) | None=>Some (ReleaseBlock index) end end end.
Lemma phase_choice_none_finished : forall state,phase_choice state=None -> collective_finished state.
Proof.
  intros state E. unfold phase_choice in E. destruct (first_index unfinished_threadb (collective_threads state)) as [index|] eqn:Ei.
  - destruct (first_index_some _ _ _ _ Ei) as [thread [Et Eu]]. rewrite Et in E.
    destruct (first_index (runnable_blockb (block_of_thread thread)) (collective_threads state));discriminate.
  - unfold collective_finished. apply Forall_forall. intros thread Hin.
    pose proof (first_index_none _ _ _ Ei thread Hin) as Eu. unfold unfinished_threadb,thread_finishedb in Eu.
    destruct (thread_state (collective_thread thread));destruct (collective_wait thread);cbn in Eu;try discriminate;auto.
Qed.
Theorem phase_choice_enabled : forall state action,
  collective_valid state -> collective_local_safety state -> collective_uniform state -> phase_choice state=Some action ->
  exists next events,traced_action action state=Returned (next,events).
Proof.
  intros state action Hv Hsafe Hu E. unfold phase_choice in E.
  destruct (first_index unfinished_threadb (collective_threads state)) as [index|] eqn:Ei;[|discriminate].
  destruct (first_index_some _ _ _ _ Ei) as [selected [Et Eu]]. rewrite Et in E.
  destruct (first_index (runnable_blockb (block_of_thread selected)) (collective_threads state)) as [active|] eqn:Ea.
  - inversion E;subst action. destruct (first_index_some _ _ _ _ Ea) as [thread [Ethread Er]].
    unfold runnable_blockb in Er. apply Bool.andb_true_iff in Er as [Eb Er]. apply runnable_threadb_spec in Er as [Hw Hf].
    destruct (Hsafe active thread Ethread Hw Hf) as [after [memory Estep]].
    assert (Eaction:collective_action (AdvanceThread active) state=Returned
      (with_collective state (replace_collective active after (collective_threads state)) memory (collective_publications state))).
    { cbn. unfold advance_collective. rewrite Ethread,Estep. reflexivity. }
    destruct (collective_success_has_trace _ _ _ Eaction) as [events Ee]. eexists _,events. exact Ee.
  - inversion E;subst action. assert (Hin:In selected (collective_threads state)) by (eapply nth_error_In;exact Et).
    assert (Hnot_runnable:runnable_threadb selected=false).
    { pose proof (first_index_none _ _ _ Ea selected Hin) as En. unfold runnable_blockb in En. rewrite N.eqb_refl in En. exact En. }
    assert (Hwait:exists wait,collective_wait selected=Some wait).
    { destruct (collective_wait selected) as [wait|] eqn:Ew;[exists wait;reflexivity|].
      unfold unfinished_threadb,runnable_threadb in Eu,Hnot_runnable. rewrite Ew in Eu,Hnot_runnable.
      destruct (thread_finishedb (collective_thread selected));discriminate. }
    destruct Hwait as [wait Ew].
    assert (Hready:forallb (waiting_matches (wait_occurrence wait)) (block_participants (block_of_thread selected) (collective_threads state))=true).
    { apply forallb_forall. intros peer Hp. destruct (Hu selected wait Hin Ew peer Hp) as [Hmatch|Hrun];[exact Hmatch|].
      apply filter_In in Hp as [Hpeer Hb]. pose proof (first_index_none _ _ _ Ea peer Hpeer) as En.
      unfold runnable_blockb in En. rewrite Hb in En. apply runnable_threadb_spec in Hrun. rewrite Hrun in En. discriminate. }
    destruct (release_enabled_when_uniform index state selected wait Et Ew (proj2 (proj2 Hv))
      (collective_valid_block_complete state selected Hv Hin) Hready) as [next En].
    destruct (collective_success_has_trace (ReleaseBlock index) state next En) as [events Ee]. exists next,events. exact Ee.
Qed.
Theorem phase_choice_block : forall state index anchor action,
  first_index unfinished_threadb (collective_threads state)=Some index -> nth_error (collective_threads state) index=Some anchor -> phase_choice state=Some action ->
  exists thread,match action with AdvanceThread selected | ReleaseBlock selected=>nth_error (collective_threads state) selected=Some thread end /\
    block_of_thread thread=block_of_thread anchor.
Proof.
  intros state index anchor action Ei Et E. unfold phase_choice in E. rewrite Ei,Et in E.
  destruct (first_index (runnable_blockb (block_of_thread anchor)) (collective_threads state)) as [active|] eqn:Ea.
  - inversion E;subst action. destruct (first_index_some _ _ _ _ Ea) as [thread [Ethread Er]].
    unfold runnable_blockb in Er. apply Bool.andb_true_iff in Er as [Eb Er]. apply N.eqb_eq in Eb. exists thread. auto.
  - inversion E;subst action. exists anchor. auto.
Qed.
Fixpoint run_phase_schedule (fuel:nat) state : execution_outcome (list barrier_action*(barrier_state*list machine_event)) :=
  match phase_choice state with
  | None=>Returned ([],(state,[]))
  | Some action=>match fuel with 0%nat=>Exhausted | S rest=>
      bind_execution (traced_action action state) (fun '(middle,first)=>
        bind_execution (run_phase_schedule rest middle) (fun '(schedule,(final,later))=>Returned (action::schedule,(final,first++later)))) end end.
Theorem run_phase_schedule_erasure : forall fuel state schedule final events,
  run_phase_schedule fuel state=Returned (schedule,(final,events)) -> run_trace schedule state=Returned (final,events).
Proof.
  intros fuel. induction fuel as [|fuel IH];intros state schedule final events H;cbn [run_phase_schedule] in H.
  - destruct (phase_choice state);[discriminate|]. inversion H;subst. reflexivity.
  - destruct (phase_choice state) as [action|] eqn:Ec;[|inversion H;subst;reflexivity].
    destruct (traced_action action state) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (run_phase_schedule fuel middle) as [[rest [last later]]|r| |r|r] eqn:Er;cbn in H;try discriminate.
    inversion H;subst schedule final events. cbn. rewrite E;cbn. rewrite (IH middle rest last later Er). reflexivity.
Qed.
Theorem run_phase_schedule_complete : forall initial (certificate:operational_source_certificate initial) fuel state,
  reachable_collective initial state -> (collective_variant state<=fuel)%nat ->
  exists schedule final events,run_phase_schedule fuel state=Returned (schedule,(final,events)) /\ collective_finished final.
Proof.
  intros initial certificate fuel. induction fuel as [|fuel IH];intros state Hr Hbound.
  all: pose proof (source_valid initial certificate) as Hv;
    pose proof (reachable_collective_valid initial state Hv Hr) as Hvalid;
    pose proof (source_local_safety initial certificate state Hr) as Hsafe;
    pose proof (source_uniform initial certificate state Hr) as Hu.
  - cbn [run_phase_schedule]. destruct (phase_choice state) as [action|] eqn:Ec.
    + destruct (phase_choice_enabled state action Hvalid Hsafe Hu Ec) as [next [events E]].
      pose proof (progress_decreases initial (operational_progress_certificate initial certificate) state action next events Hr E) as Hdrop.
      change (collective_variant next<collective_variant state)%nat in Hdrop. lia.
    + exists [],state,[]. split;[reflexivity|apply phase_choice_none_finished;exact Ec].
  - cbn [run_phase_schedule]. destruct (phase_choice state) as [action|] eqn:Ec.
    + destruct (phase_choice_enabled state action Hvalid Hsafe Hu Ec) as [next [events E]].
      pose proof (progress_decreases initial (operational_progress_certificate initial certificate) state action next events Hr E) as Hdrop.
      change (collective_variant next<collective_variant state)%nat in Hdrop.
      assert (Hnext:reachable_collective initial next) by (exact (ReachAction initial state next action events Hr E)).
      destruct (IH next Hnext ltac:(lia)) as [schedule [final [later [Erun Hfinished]]]].
      rewrite E;cbn. rewrite Erun. exists (action::schedule),final,(events++later). auto.
    + exists [],state,[]. split;[reflexivity|apply phase_choice_none_finished;exact Ec].
Qed.
Theorem bounded_phase_reference : forall initial (certificate:operational_source_certificate initial),
  exists schedule final events,
  run_phase_schedule (collective_variant initial) initial=Returned (schedule,(final,events)) /\
  run_trace schedule initial=Returned (final,events) /\ collective_finished final /\ (List.length schedule<=collective_variant initial)%nat /\
  forall other_schedule other other_events,maximal_finite_execution initial other_schedule other other_events -> block_state_equiv final other.
Proof.
  intros initial certificate.
  destruct (run_phase_schedule_complete initial certificate (collective_variant initial) initial (ReachInitial initial) (Nat.le_refl _))
    as [schedule [final [events [E Hfinished]]]].
  pose proof (run_phase_schedule_erasure _ _ _ _ _ E) as Erun.
  exists schedule,final,events. split;[exact E|]. split;[exact Erun|]. split;[exact Hfinished|]. split.
  - pose proof (run_trace_structural_bound schedule initial final events (source_positive initial certificate) Erun). lia.
  - intros other_schedule other other_events Hother. exact (admitted_maximal_runs_equivalent initial certificate schedule other_schedule final other events other_events
      (finished_execution_maximal initial schedule final events Erun Hfinished) Hother).
Qed.
