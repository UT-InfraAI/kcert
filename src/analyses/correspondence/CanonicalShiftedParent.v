(** * Actual resumed loop entries initialize a shifted canonical frontier.
    Each thread retains its exact saved parent and checked parent predicate.
    Loop entry preserves memory and the shared memory predicate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext execution.IterationControl execution.IterationFrontier correspondence.SerialIterationContinuation correspondence.CanonicalIterationSchedule correspondence.CanonicalIterationParent execution.ShiftedIterationFrontier collective.CollectivePoolExecution admission.MappedCollectiveAdmission mapping.MappedLoopContinuationBoundary.
Import ListNotations.
Open Scope Z_scope.

Theorem canonical_parent_resumed_shifted_entry : forall bound settings P Q R first lower upper step induction body following rest
    physical_owner owners base limit stride state,
  0<=base -> 0<=limit<scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  limit+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  canonical_parent_resumed bound settings P Q R first
    (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) rest physical_owner owners stride state ->
  (forall context parent,
    In (single_thread context (ThreadRunning ReturnExit []
      (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) parent rest)) (collective_threads state) ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=physical_owner context<stride -> environments_agree_below bound first parent -> Q context parent ->
    parent lower=Some (ScalarBinding (Bits Index (base+physical_owner context))) /\
    parent upper=Some (ScalarBinding (Bits Index limit)) /\ parent step=Some (ScalarBinding (Bits Index stride)) /\
    parent induction=None /\ 0<=base+physical_owner context<scalar_half (launch_index_width (settings_limits settings)) Index) ->
  exists schedule events next,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=collective_memory state /\
    canonical_parent_frontier bound settings P Q R first following rest induction body
      (fun context=>shifted_iteration_owner base stride (physical_owner context))
      (map (shifted_iteration_owner base stride) owners) limit stride base next.
Proof.
  intros bound settings P Q R first lower upper step induction body following rest physical_owner owners base limit stride state
    Hbase Hlimit Hstride Hlast [Es [Hglobal [HR [Eowners Hthreads]]]] Hsetup.
  set (tail_region:=RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following).
  set (owner:=fun context=>shifted_iteration_owner base stride (physical_owner context)).
  assert (Hchoices:forall old,In old (collective_threads state) -> exists next,
    memory_preserving_participant settings (collective_memory state) P old next /\
    canonical_parent_participant bound settings P Q first following rest induction body owner limit stride base next /\
    participant_iteration_owner owner old=participant_iteration_owner owner next).
  { intros old Hin.
    destruct (proj1 (Forall_forall _ _) Hthreads old Hin)
      as [context [parent [Ethread [Hcontext [Hphysical_owner [Hparent [HQ Hviews]]]]]]].
    subst old.
    destruct (Hsetup context parent Hin Hcontext Hphysical_owner Hparent HQ) as [Blower [Bupper [Bstep [Hnone Hlower]]]].
    pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
    destruct (continuation_enter_loop_total (launch_index_width (settings_limits settings)) parent following rest induction body
      (base+physical_owner context) limit stride Hnone ltac:(intros Hactive;unfold signed_index_range;nia)) as [active Eenter].
    assert (Hrun:thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) (ThreadRunning ReturnExit [] tail_region parent rest)
      (collective_memory state) active (collective_memory state)).
    { apply thread_execution_once;unfold tail_region.
      rewrite (void_loop_continuation_step_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hphysical Blower Bupper Bstep Hlower Hlimit Hstride),Eenter;reflexivity. }
    exists (single_thread context active);split.
    - exists context,(ThreadRunning ReturnExit [] tail_region parent rest),active;
        split;[reflexivity|];split;[reflexivity|];split;[exact Hcontext|];split;[exact Hviews|exact Hrun].
    - split;[|reflexivity].
      exists context,parent,active;split;[reflexivity|];split;[exact Hcontext|];split.
      + unfold owner;apply shifted_iteration_owner_bounds;lia.
      + split;[exact Hparent|];split;[exact HQ|];split.
        * eapply thread_execution_views;[exact Hrun|exact Hviews].
        * unfold owner;rewrite shifted_iteration_frontier_initial by (try lia;exact Hphysical_owner);exact Eenter. }
  destruct (finite_participant_choices Z (participant_iteration_owner owner)
    (memory_preserving_participant settings (collective_memory state) P)
    (canonical_parent_participant bound settings P Q first following rest induction body owner limit stride base)
    (collective_threads state) Hchoices) as [threads [Hpairs [Hfrontier Howners]]].
  destruct (collective_pool_memory_preserving settings (collective_memory state) P _ _ Hpairs state [] [] Es eq_refl
    ltac:(cbn;rewrite app_nil_r;reflexivity)) as [schedule [events Erun]].
  rewrite app_nil_r in Erun;cbn [app] in Erun.
  exists schedule,events,(with_collective state threads (collective_memory state) (collective_publications state)).
  split;[exact Erun|];split;[reflexivity|].
  unfold canonical_parent_frontier;cbn [with_collective collective_settings collective_memory collective_threads].
  split;[exact Es|];split;[exact Hglobal|];split;[exact HR|];split;[|exact Hfrontier].
  rewrite <-Howners,<-Eowners;unfold owner,participant_iteration_owner;rewrite map_map;reflexivity.
Qed.
