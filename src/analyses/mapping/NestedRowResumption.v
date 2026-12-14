(** * Resume each saved outer frame after a complete inner row.
    The row terminator discards local setup bindings and enters the next outer
    iteration. All participants keep their contexts and complete memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess base.BoundedEnvironment memory.GlobalMemoryContext execution.IterationControl execution.ParametricIterationContinuation correspondence.CanonicalIterationSchedule correspondence.CanonicalParametricIteration correspondence.CanonicalReadonlyLoopExecution collective.CollectivePoolExecution admission.MappedCollectiveAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition nested_row_rest (parents:launch_context->runtime_environment) induction body index upper stride context :=
  ResumeLoop (empty_iteration_frame ReturnExit (parents context) (RegionEnd ReturnExit []) induction body index upper stride) FinishThread.
Definition outer_row_entered settings (P:memref_descriptor->Prop) parents induction body index upper stride thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\ control_views P control /\
    enter_loop (launch_index_width (settings_limits settings)) (iteration_parent (parents context)) induction [] [] body
      index upper stride [] FinishThread=Returned control.
Theorem resumed_row_participant : forall bound settings P local parents induction body index upper stride owner owners column_stride state,
  0<=index -> 0<stride -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt -> parents context induction=None) ->
  canonical_parametric_resumed bound settings P YieldExit local row_loop_following (nested_row_rest parents induction body index upper stride)
    owner owners column_stride state ->
  forall thread,In thread (collective_threads state) ->
  exists next,memory_preserving_participant settings (collective_memory state) P thread next /\
    outer_row_entered settings P parents induction body (index+stride) upper stride next /\
    thread_context (collective_thread thread)=thread_context (collective_thread next).
Proof.
  intros bound settings P local parents induction body index upper stride owner owners column_stride state
    Hindex Hstride Hlast Hfresh [Es [Hglobal [Howners Hthreads]]] thread Hin.
  destruct ((proj1 (Forall_forall _ _) Hthreads) thread Hin)
    as [context [env [Ethread [Hcontext [Howner [Hagree Hviews]]]]]].
  destruct (parametric_enter_loop_total (launch_index_width (settings_limits settings)) ReturnExit (parents context) (RegionEnd ReturnExit [])
    FinishThread induction body (index+stride) upper stride (Hfresh context Hcontext)
    ltac:(intros Hactive;unfold signed_index_range;pose proof (index_half_modulus (launch_index_width (settings_limits settings)));lia))
    as [active Eactive].
  assert (Eresume:resume_continuation (launch_index_width (settings_limits settings))
    (nested_row_rest parents induction body index upper stride context) []=Returned active).
  { cbn [resume_continuation nested_row_rest empty_iteration_frame loop_parent loop_induction loop_arguments loop_types
      loop_region loop_next_index loop_upper loop_step];exact Eactive. }
  assert (Estep:step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context)
    (ThreadRunning YieldExit [] (row_loop_following context) env (nested_row_rest parents induction body index upper stride context))
    (collective_memory state)=Returned (active,collective_memory state)).
  { unfold step_thread;rewrite (bound_context_execution _ _ _ Hcontext);cbn [row_loop_following exit_eqb lookup_bindings runtime_arguments_check bind_execution];
      rewrite Eresume;reflexivity. }
  pose proof (thread_execution_once _ _ _ _ _ _ _ Estep) as Hrun.
  exists (single_thread context active);split.
  - exists context,(ThreadRunning YieldExit [] (row_loop_following context) env (nested_row_rest parents induction body index upper stride context)),active;auto.
  - split;[|rewrite Ethread;reflexivity].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|];split.
    + eapply thread_execution_views;[exact Hrun|exact Hviews].
    + exact Eactive.
Qed.
Theorem collective_row_resumption : forall bound settings P local parents induction body index upper stride owner owners column_stride state,
  0<=index -> 0<stride -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt -> parents context induction=None) ->
  canonical_parametric_resumed bound settings P YieldExit local row_loop_following (nested_row_rest parents induction body index upper stride)
    owner owners column_stride state ->
  exists schedule events threads,
    run_trace schedule state=Returned (with_collective state threads (collective_memory state) (collective_publications state),events) /\
    Forall (outer_row_entered settings P parents induction body (index+stride) upper stride) threads /\
    map (fun thread=>thread_context (collective_thread thread)) threads=
      map (fun thread=>thread_context (collective_thread thread)) (collective_threads state).
Proof.
  intros bound settings P local parents induction body index upper stride owner owners column_stride state Hindex Hstride Hlast Hfresh Hresumed.
  destruct (finite_participant_choices launch_context (fun thread=>thread_context (collective_thread thread))
    (memory_preserving_participant settings (collective_memory state) P)
    (outer_row_entered settings P parents induction body (index+stride) upper stride) (collective_threads state))
    as [threads [Hrun [Hthreads Hcontexts]]].
  - intros thread Hin;eapply resumed_row_participant;
      [exact Hindex|exact Hstride|exact Hlast|exact Hfresh|exact Hresumed|exact Hin].
  - destruct Hresumed as [Es Hrest].
    destruct (collective_pool_memory_preserving settings (collective_memory state) P (collective_threads state) threads Hrun state [] [] Es (eq_refl _)
      ltac:(cbn;rewrite app_nil_r;reflexivity)) as [schedule [events Erun]].
    cbn [app] in Erun;rewrite app_nil_r in Erun.
    exists schedule,events,threads;split;[exact Erun|];split;[exact Hthreads|symmetry;exact Hcontexts].
Qed.
