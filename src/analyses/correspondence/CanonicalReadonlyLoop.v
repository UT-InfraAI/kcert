(** * Compose readonly setup with actual mapped-loop entry.
    Existing owner, bound, and stride bindings survive setup. Source operands
    keep their correspondence below the checked identity bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext readonly.ReadonlySetup collective.CollectivePoolExecution admission.MappedCollectiveAdmission correspondence.CanonicalIterationSchedule correspondence.CanonicalParametricEntry.
Import ListNotations.
Open Scope Z_scope.
Definition canonical_readonly_loop_ready bound settings (P:memref_descriptor->Prop) expected first instructions following rest lower upper_id step induction body owner upper stride thread :=
  exists context env,
    thread=single_thread context (ThreadRunning expected []
      (fold_right RegionDo (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) instructions) env (rest context)) /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    0<=owner context<stride /\ environments_agree_below bound first env /\
    control_views P (ThreadRunning expected []
      (fold_right RegionDo (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) instructions) env (rest context)) /\
    env lower=Some (ScalarBinding (Bits Index (owner context))) /\
    env upper_id=Some (ScalarBinding (Bits Index upper)) /\ env step=Some (ScalarBinding (Bits Index stride)).
Theorem canonical_readonly_loop_setup : forall bound settings P expected first instructions following rest lower upper_id step induction body owner upper stride
    serial_context memory local,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  memory_global_domains memory -> forallb readonly_setup_instructionb instructions=true ->
  forallb (bounded_elementwise_instructionb bound) instructions=true ->
  eval_readonly_setup (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context instructions first memory=Returned (local,memory) ->
  forall thread,canonical_readonly_loop_ready bound settings P expected first instructions following rest lower upper_id step induction body owner upper stride thread ->
  exists next,memory_preserving_participant settings memory P thread next /\
    canonical_parametric_entry bound settings P expected local following rest lower upper_id step induction body owner upper stride next /\
    participant_iteration_owner owner thread=participant_iteration_owner owner next.
Proof.
  intros bound settings P expected first instructions following rest lower upper_id step induction body owner upper stride serial_context memory local
    Hserial Hglobal Hread Hbounded Esource thread [context [env [Ethread [Hcontext [Howner [Hagree [Hviews [Hlower [Hupper Hstep]]]]]]]]].
  pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
  destruct (bounded_readonly_setup_correspondence instructions bound _ _ serial_context
    (PhysicalContext (settings_limits settings) context) first env memory local Hserial Hphysical Hglobal Hagree Hread Hbounded Esource)
    as [mapped [Emapped Hmapped]].
  pose proof (readonly_setup_preserves_existing instructions _ _ _ env memory mapped memory Hread Emapped) as Hbindings.
  pose proof (readonly_setup_thread_execution instructions _ _ _ expected []
    (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) (rest context) env memory mapped
    Hphysical Hread Emapped) as Hrun.
  exists (single_thread context (ThreadRunning expected []
    (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) mapped (rest context)));split.
  - exists context,(ThreadRunning expected []
      (fold_right RegionDo (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) instructions) env (rest context)),
      (ThreadRunning expected [] (RegionDo (ForInstruction lower upper_id step induction [] [] [] [] body) (following context)) mapped (rest context));auto.
  - split;[|rewrite Ethread;reflexivity].
    exists context,mapped;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];split;[exact Hmapped|];split.
    + eapply thread_execution_views;[exact Hrun|exact Hviews].
    + split;[exact (Hbindings _ _ Hlower)|];split;[exact (Hbindings _ _ Hupper)|exact (Hbindings _ _ Hstep)].
Qed.
Theorem canonical_readonly_loop_setup_pool : forall bound settings P expected first instructions following rest lower upper_id step induction body owner owners upper stride
    serial_context memory local threads state,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  memory_global_domains memory -> forallb readonly_setup_instructionb instructions=true ->
  forallb (bounded_elementwise_instructionb bound) instructions=true ->
  eval_readonly_setup (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context instructions first memory=Returned (local,memory) ->
  map (participant_iteration_owner owner) threads=owners ->
  Forall (canonical_readonly_loop_ready bound settings P expected first instructions following rest lower upper_id step induction body owner upper stride) threads ->
  collective_settings state=settings -> collective_memory state=memory -> collective_threads state=threads ->
  exists schedule events mapped,
    run_trace schedule state=Returned (with_collective state mapped memory (collective_publications state),events) /\
    map (participant_iteration_owner owner) mapped=owners /\
    Forall (canonical_parametric_entry bound settings P expected local following rest lower upper_id step induction body owner upper stride) mapped.
Proof.
  intros bound settings P expected first instructions following rest lower upper_id step induction body owner owners upper stride serial_context memory local threads state
    Hserial Hglobal Hread Hbounded Esource Howners Hthreads Es Em Et.
  destruct (finite_participant_choices Z (participant_iteration_owner owner) (memory_preserving_participant settings memory P)
    (canonical_parametric_entry bound settings P expected local following rest lower upper_id step induction body owner upper stride) threads)
    as [mapped [Hrun [Hmapped Howner_map]]].
  - intros thread Hin;eapply canonical_readonly_loop_setup;
      [exact Hserial|exact Hglobal|exact Hread|exact Hbounded|exact Esource|].
    apply (proj1 (Forall_forall _ _) Hthreads);exact Hin.
  - destruct (collective_pool_memory_preserving settings memory P threads mapped Hrun state [] [] Es Em ltac:(cbn;rewrite app_nil_r;exact Et))
      as [schedule [events Erun]].
    cbn [app] in Erun;rewrite app_nil_r in Erun.
    exists schedule,events,mapped;split;[exact Erun|];split;[rewrite <-Howner_map;exact Howners|exact Hmapped].
Qed.
