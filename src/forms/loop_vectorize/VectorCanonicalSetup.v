(** * Actual pure prefixes establish the first grouped-loop frontier.
    Every participant enters its checked loop with its saved parent.
    Prefix scheduling retains memory and all other participant controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread.
From Kcert.Analyses Require Import base.BoundedEnvironment prefix.PurePrefix prefix.PurePrefixCorrespondence memory.RankOneAccess memory.GlobalMemoryContext execution.IterationControl execution.IterationFrontier correspondence.SerialIterationContinuation correspondence.CanonicalIterationSchedule correspondence.CanonicalIterationParent collective.CollectivePoolExecution admission.MappedCollectiveAdmission mapping.MappedLoopContinuationBoundary base.LaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_canonical_prefix_setup : forall dependency_bound settings capabilities P Q R first prefix initial following
    lower upper step induction body owner groups stride contexts memory,
  memory_global_domains memory -> R memory -> 0<=groups<scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  groups+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  forallb pure_prefix_instruction prefix=true ->
  (forall context,In context contexts ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\
    control_views P (initial_thread_control
      (fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) prefix) initial) /\
    exists parent,eval_pure_prefix (launch_index_width (settings_limits settings))
      (PhysicalContext (settings_limits settings) context) prefix initial=Returned parent /\
      environments_agree_below dependency_bound first parent /\ Q context parent /\ parent induction=None /\
      parent lower=Some (ScalarBinding (Bits Index (owner context))) /\
      parent upper=Some (ScalarBinding (Bits Index groups)) /\
      parent step=Some (ScalarBinding (Bits Index stride))) ->
  exists schedule events state,
    run_trace schedule (initial_launch_state settings capabilities contexts
      (fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) prefix) initial memory)=
        Returned (state,events) /\
    collective_memory state=memory /\
    canonical_parent_frontier dependency_bound settings P Q R first following FinishThread induction body owner (map owner contexts)
      groups stride 0 state.
Proof.
  intros dependency_bound settings capabilities P Q R first prefix initial following lower upper step induction body owner groups stride contexts memory
    Hglobal HR Hgroups Hstride Hlast Hpure Hsetup.
  set (whole:=fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) following) prefix).
  assert (Hchoices:forall old,In old (initial_launch_threads contexts whole initial) -> exists next,
    memory_preserving_participant settings memory P old next /\
    canonical_parent_participant dependency_bound settings P Q first following FinishThread induction body owner groups stride 0 next /\
    participant_iteration_owner owner old=participant_iteration_owner owner next).
  { intros old Hin;unfold initial_launch_threads in Hin;apply in_map_iff in Hin as [context [<- Hin]].
    destruct (Hsetup context Hin) as [Hcontext [Howner [Hviews [parent Hparent]]]].
    destruct Hparent as [Eparent [Hagree [HQ [Hnone [Blower [Bupper Bstep]]]]]].
    pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
    destruct (continuation_enter_loop_total (launch_index_width (settings_limits settings)) parent following FinishThread induction body
      (owner context) groups stride Hnone ltac:(intros Hactive;unfold signed_index_range;nia)) as [active Eenter].
    assert (Hrun:thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) (initial_thread_control whole initial) memory active memory).
    { unfold initial_thread_control,whole;eapply thread_execution_trans.
      - eapply pure_prefix_thread_execution;[exact Hphysical|exact Hpure|exact Eparent].
      - apply thread_execution_once;rewrite (void_loop_continuation_step_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          Hphysical Blower Bupper Bstep ltac:(lia) Hgroups Hstride),Eenter;reflexivity. }
    exists (single_thread context active);split.
    - exists context,(initial_thread_control whole initial),active;
        split;[reflexivity|];split;[reflexivity|];split;[exact Hcontext|];split;[exact Hviews|exact Hrun].
    - split;[|reflexivity].
      exists context,parent,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];split;[exact Hagree|];
        split;[exact HQ|];split;[eapply thread_execution_views;[exact Hrun|exact Hviews]|].
      rewrite (iteration_frontier_initial _ _ (proj1 Hstride) Howner);exact Eenter. }
  destruct (finite_participant_choices Z (participant_iteration_owner owner) (memory_preserving_participant settings memory P)
    (canonical_parent_participant dependency_bound settings P Q first following FinishThread induction body owner groups stride 0)
    (initial_launch_threads contexts whole initial) Hchoices) as [threads [Hpairs [Hfrontier Howners]]].
  destruct (collective_pool_memory_preserving settings memory P _ _ Hpairs
    (initial_launch_state settings capabilities contexts whole initial memory) [] [] eq_refl eq_refl
    ltac:(cbn [initial_launch_state collective_threads];rewrite app_nil_r;reflexivity)) as [schedule [events Erun]].
  rewrite app_nil_r in Erun;cbn [app] in Erun.
  exists schedule,events,(with_collective (initial_launch_state settings capabilities contexts whole initial memory) threads memory []).
  split;[exact Erun|];split;[reflexivity|].
  unfold canonical_parent_frontier;cbn [with_collective initial_launch_state collective_settings collective_memory collective_threads].
  split;[reflexivity|];split;[exact Hglobal|];split;[exact HR|];split;[|exact Hfrontier].
  rewrite <-Howners;unfold initial_launch_threads;rewrite map_map;reflexivity.
Qed.
