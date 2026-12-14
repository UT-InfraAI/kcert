(** * Complete modeled schedules agree under explicit source certificates *)
From Stdlib Require Import Lists.List Arith.Arith Arith.Wf_nat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank
  MemoryEquivalence OperationalMemory OperationalReplay OperationalCommutation BlockCommutation OperationalFork.
Import ListNotations.
Theorem complete_runs_join : forall initial (certificate:progress_certificate initial),
  (forall state,reachable_collective initial state -> collective_action_diamond state) ->
  forall state,reachable_collective initial state -> forall left_schedule right_schedule left right left_events right_events,
  run_trace left_schedule state=Returned (left,left_events) -> collective_finished left ->
  run_trace right_schedule state=Returned (right,right_events) -> collective_finished right -> block_state_equiv left right.
Proof.
  intros initial certificate Hdiamond.
  assert (Hbounded:forall bound state,(progress_variant initial certificate state<=bound)%nat ->
    reachable_collective initial state -> forall left_schedule right_schedule left right left_events right_events,
    run_trace left_schedule state=Returned (left,left_events) -> collective_finished left ->
    run_trace right_schedule state=Returned (right,right_events) -> collective_finished right -> block_state_equiv left right).
  { intros bound. induction bound as [bound IH] using lt_wf_ind.
    intros state Hbound Hr left_schedule right_schedule left right left_events right_events El Hleft Er Hright.
    destruct left_schedule as [|left_action left_rest],right_schedule as [|right_action right_rest];cbn in El,Er.
    - inversion El;inversion Er;subst. apply block_state_equiv_refl.
    - inversion El;subst left left_events.
      destruct (traced_action right_action state) as [[middle first]|r| |r|r] eqn:E;cbn in Er;try discriminate.
      exfalso. apply (collective_finished_no_action state Hleft). exists right_action,middle,first. exact E.
    - inversion Er;subst right right_events.
      destruct (traced_action left_action state) as [[middle first]|r| |r|r] eqn:E;cbn in El;try discriminate.
      exfalso. apply (collective_finished_no_action state Hright). exists left_action,middle,first. exact E.
    - destruct (traced_action left_action state) as [[left_middle left_first]|r| |r|r] eqn:Eleft;cbn in El;try discriminate.
      destruct (traced_action right_action state) as [[right_middle right_first]|r| |r|r] eqn:Eright;cbn in Er;try discriminate.
      destruct (run_trace left_rest left_middle) as [[left_final left_later]|r| |r|r] eqn:Eleft_rest;cbn in El;try discriminate.
      destruct (run_trace right_rest right_middle) as [[right_final right_later]|r| |r|r] eqn:Eright_rest;cbn in Er;try discriminate.
      inversion El;subst left left_events. inversion Er;subst right right_events.
      assert (Hleft_middle:reachable_collective initial left_middle) by (exact (ReachAction initial state left_middle left_action left_first Hr Eleft)).
      assert (Hright_middle:reachable_collective initial right_middle) by (exact (ReachAction initial state right_middle right_action right_first Hr Eright)).
      destruct (Hdiamond state Hr left_action right_action left_middle right_middle left_first right_first Eleft Eright)
        as [left_join [right_join [left_joined [right_joined [left_join_events [right_join_events [Eleft_join [Eright_join He]]]]]]]].
      assert (Hleft_joined:reachable_collective initial left_joined) by (exact (run_trace_reachable initial left_join left_middle left_joined left_join_events Hleft_middle Eleft_join)).
      destruct (progress_complete_run_exists initial certificate left_joined Hleft_joined) as [completion [completed [completion_events [Ecomplete [Hcomplete Hsize]]]]].
      destruct (run_trace_block_equiv completion left_joined completed completion_events right_joined Ecomplete He)
        as [other_complete [Eother_complete Hcomplete_equiv]].
      assert (Hother_finished:collective_finished other_complete) by (apply (proj1 (block_finished_equiv completed other_complete Hcomplete_equiv));exact Hcomplete).
      assert (Eleft_complete:run_trace (left_join++completion) left_middle=Returned (completed,left_join_events++completion_events)).
      { rewrite run_trace_append,Eleft_join;cbn. rewrite Ecomplete. reflexivity. }
      assert (Eright_complete:run_trace (right_join++completion) right_middle=Returned (other_complete,right_join_events++completion_events)).
      { rewrite run_trace_append,Eright_join;cbn. rewrite Eother_complete. reflexivity. }
      assert (Hleft_drop:(progress_variant initial certificate left_middle<bound)%nat).
      { pose proof (progress_decreases initial certificate state left_action left_middle left_first Hr Eleft). lia. }
      assert (Hright_drop:(progress_variant initial certificate right_middle<bound)%nat).
      { pose proof (progress_decreases initial certificate state right_action right_middle right_first Hr Eright). lia. }
      pose proof (IH _ Hleft_drop left_middle (Nat.le_refl _) Hleft_middle left_rest (left_join++completion)
        left_final completed left_later (left_join_events++completion_events) Eleft_rest Hleft Eleft_complete Hcomplete) as Hleft_final.
      pose proof (IH _ Hright_drop right_middle (Nat.le_refl _) Hright_middle right_rest (right_join++completion)
        right_final other_complete right_later (right_join_events++completion_events) Eright_rest Hright Eright_complete Hother_finished) as Hright_final.
      eapply block_state_equiv_trans;[exact Hleft_final|]. eapply block_state_equiv_trans;[exact Hcomplete_equiv|].
      apply block_state_equiv_sym. exact Hright_final. }
  intros state Hr. apply (Hbounded (progress_variant initial certificate state) state (Nat.le_refl _) Hr).
Qed.
Theorem maximal_runs_join : forall initial (certificate:progress_certificate initial),
  (forall state,reachable_collective initial state -> collective_action_diamond state) ->
  forall left_schedule right_schedule left right left_events right_events,
  maximal_finite_execution initial left_schedule left left_events -> maximal_finite_execution initial right_schedule right right_events ->
  block_state_equiv left right.
Proof.
  intros initial certificate Hdiamond left_schedule right_schedule left right left_events right_events Hleft Hright.
  eapply (complete_runs_join initial certificate Hdiamond initial (ReachInitial initial));
    [exact (proj1 Hleft)|exact (maximal_execution_finished initial certificate left_schedule left left_events Hleft)|exact (proj1 Hright)|exact (maximal_execution_finished initial certificate right_schedule right right_events Hright)].
Qed.
Theorem independent_frontiers_maximal_runs_join : forall initial (certificate:progress_certificate initial),
  (forall state,reachable_collective initial state -> frontier_nonconflicting state) ->
  forall left_schedule right_schedule left right left_events right_events,
  maximal_finite_execution initial left_schedule left left_events -> maximal_finite_execution initial right_schedule right right_events ->
  block_state_equiv left right.
Proof. intros initial certificate Hfront. apply (maximal_runs_join initial certificate). intros state Hr. apply frontier_actions_join. apply Hfront. exact Hr. Qed.
Theorem structural_maximal_runs_join : forall initial,
  collective_positive initial -> collective_valid initial ->
  (forall state,reachable_collective initial state -> collective_local_safety state) ->
  (forall state,reachable_collective initial state -> collective_uniform state) ->
  (forall state,reachable_collective initial state -> frontier_nonconflicting state) ->
  forall left_schedule right_schedule left right left_events right_events,
  maximal_finite_execution initial left_schedule left left_events -> maximal_finite_execution initial right_schedule right right_events ->
  block_state_equiv left right.
Proof. intros initial Hp Hv Hsafe Hu Hfront. apply (independent_frontiers_maximal_runs_join initial (structural_progress_certificate initial Hp Hv Hsafe Hu) Hfront). Qed.
Theorem independent_complete_reference_exists : forall initial (certificate:progress_certificate initial),
  (forall state,reachable_collective initial state -> frontier_nonconflicting state) ->
  exists schedule final events,run_trace schedule initial=Returned (final,events) /\ collective_finished final /\
  (List.length schedule<=progress_variant initial certificate initial)%nat /\
  forall other_schedule other other_events,maximal_finite_execution initial other_schedule other other_events -> block_state_equiv final other.
Proof.
  intros initial certificate Hfront. destruct (progress_complete_run_exists initial certificate initial (ReachInitial initial))
    as [schedule [final [events [E [Hfinished Hbound]]]]].
  exists schedule,final,events. split;[exact E|]. split;[exact Hfinished|]. split;[exact Hbound|].
  intros other_schedule other other_events Hother. eapply (independent_frontiers_maximal_runs_join initial certificate Hfront);
    [exact (finished_execution_maximal initial schedule final events E Hfinished)|exact Hother].
Qed.
Record operational_source_certificate (initial:barrier_state) := {
  source_positive:collective_positive initial;
  source_valid:collective_valid initial;
  source_local_safety:forall state,reachable_collective initial state -> collective_local_safety state;
  source_uniform:forall state,reachable_collective initial state -> collective_uniform state;
  source_independent_frontier:forall state,reachable_collective initial state -> frontier_nonconflicting state;
}.
Definition operational_progress_certificate initial (certificate:operational_source_certificate initial) : progress_certificate initial :=
  structural_progress_certificate initial (source_positive initial certificate) (source_valid initial certificate)
    (source_local_safety initial certificate) (source_uniform initial certificate).
Theorem admitted_maximal_run_finished : forall initial (certificate:operational_source_certificate initial) schedule final events,
  maximal_finite_execution initial schedule final events -> collective_finished final.
Proof. intros initial certificate. apply (maximal_execution_finished initial (operational_progress_certificate initial certificate)). Qed.
Theorem admitted_maximal_runs_equivalent : forall initial (certificate:operational_source_certificate initial)
  left_schedule right_schedule left right left_events right_events,
  maximal_finite_execution initial left_schedule left left_events -> maximal_finite_execution initial right_schedule right right_events -> block_state_equiv left right.
Proof. intros initial certificate. apply (independent_frontiers_maximal_runs_join initial (operational_progress_certificate initial certificate)
  (source_independent_frontier initial certificate)). Qed.
Theorem admitted_complete_reference_exists : forall initial (certificate:operational_source_certificate initial),
  exists schedule final events,run_trace schedule initial=Returned (final,events) /\ collective_finished final /\
  (List.length schedule<=collective_variant initial)%nat /\
  forall other_schedule other other_events,maximal_finite_execution initial other_schedule other other_events -> block_state_equiv final other.
Proof. intros initial certificate. exact (independent_complete_reference_exists initial (operational_progress_certificate initial certificate)
  (source_independent_frontier initial certificate)). Qed.
Theorem reachable_collective_has_trace : forall initial state,reachable_collective initial state ->
  exists schedule events,run_trace schedule initial=Returned (state,events).
Proof.
  intros initial state H. induction H as [|state next action events Hr IH Eaction].
  - exists [],[]. reflexivity.
  - destruct IH as [schedule [recorded E]]. exists (schedule++[action]),(recorded++events).
    rewrite run_trace_append,E;cbn. rewrite Eaction;cbn. rewrite app_nil_r. reflexivity.
Qed.
Theorem admitted_finished_prefixes_equivalent : forall initial (certificate:operational_source_certificate initial) left right,
  reachable_collective initial left -> collective_finished left -> reachable_collective initial right -> collective_finished right -> block_state_equiv left right.
Proof.
  intros initial certificate left right Hl Hlf Hr Hrf.
  destruct (reachable_collective_has_trace _ _ Hl) as [left_schedule [left_events El]].
  destruct (reachable_collective_has_trace _ _ Hr) as [right_schedule [right_events Er]].
  exact (admitted_maximal_runs_equivalent initial certificate left_schedule right_schedule left right left_events right_events
    (finished_execution_maximal initial left_schedule left left_events El Hlf)
    (finished_execution_maximal initial right_schedule right right_events Er Hrf)).
Qed.
Theorem admitted_fair_stuttering_observations : forall initial (certificate:operational_source_certificate initial)
  left_states left_choices left_events right_states right_choices right_events,
  stuttering_execution initial left_states left_choices left_events -> transition_fair left_states left_choices ->
  stuttering_execution initial right_states right_choices right_events -> transition_fair right_states right_choices ->
  forall left_start right_start,exists left_end right_end,(left_start<=left_end)%nat /\ (right_start<=right_end)%nat /\
    collective_finished (left_states left_end) /\ collective_finished (right_states right_end) /\
    block_state_equiv (left_states left_end) (right_states right_end).
Proof.
  intros initial certificate left_states left_choices left_events right_states right_choices right_events Hl Hlf Hr Hrf left_start right_start.
  destruct (fair_stuttering_execution_finishes initial (operational_progress_certificate initial certificate) _ _ _ Hl Hlf left_start) as [left_end [Hle Hleft]].
  destruct (fair_stuttering_execution_finishes initial (operational_progress_certificate initial certificate) _ _ _ Hr Hrf right_start) as [right_end [Hre Hright]].
  exists left_end,right_end. split;[exact Hle|]. split;[exact Hre|]. split;[exact Hleft|]. split;[exact Hright|].
  eapply (admitted_finished_prefixes_equivalent initial certificate);
    [exact (stuttering_execution_reachable initial _ _ _ Hl left_end)|exact Hleft|
     exact (stuttering_execution_reachable initial _ _ _ Hr right_end)|exact Hright].
Qed.
