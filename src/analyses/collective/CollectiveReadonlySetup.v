(** * Repeat source setup in a finite participant group.
    The setup evidence comes from the source evaluator. Each participant keeps
    its context and continuation. The complete shared memory is unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence readonly.ReadonlySetup collective.CollectivePoolExecution admission.MappedCollectiveAdmission.
Import ListNotations.
Definition readonly_setup_participant bound settings (P:memref_descriptor->Prop) expected types first instructions following rest thread :=
  exists context env,
    thread=single_thread context (ThreadRunning expected types (fold_right RegionDo (following context) instructions) env (rest context)) /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    environments_agree_below bound first env /\
    control_views P (ThreadRunning expected types (fold_right RegionDo (following context) instructions) env (rest context)).
Definition participant_setup_context thread := thread_context (collective_thread thread).
Theorem readonly_setup_participant_execute : forall bound settings P expected types first instructions following rest serial_context memory local,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  memory_global_domains memory -> forallb readonly_setup_instructionb instructions=true ->
  forallb (bounded_elementwise_instructionb bound) instructions=true ->
  eval_readonly_setup (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context instructions first memory=Returned (local,memory) ->
  forall thread,readonly_setup_participant bound settings P expected types first instructions following rest thread ->
  exists next,memory_preserving_participant settings memory P thread next /\
    readonly_setup_participant bound settings P expected types local [] following rest next /\
    participant_setup_context thread=participant_setup_context next.
Proof.
  intros bound settings P expected types first instructions following rest serial_context memory local
    Hserial Hglobal Hread Hbounded Esource thread [context [env [Ethread [Hcontext [Hagree Hviews]]]]].
  pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
  destruct (bounded_readonly_setup_correspondence instructions bound _ _ serial_context
    (PhysicalContext (settings_limits settings) context) first env memory local Hserial Hphysical Hglobal Hagree Hread Hbounded Esource)
    as [mapped [Emapped Hagree_mapped]].
  pose proof (readonly_setup_thread_execution instructions _ _ _ expected types (following context) (rest context) env memory mapped
    Hphysical Hread Emapped) as Hrun.
  exists (single_thread context (ThreadRunning expected types (following context) mapped (rest context)));split.
  - exists context,(ThreadRunning expected types (fold_right RegionDo (following context) instructions) env (rest context)),
      (ThreadRunning expected types (following context) mapped (rest context));auto.
  - split.
    + exists context,mapped;split;[reflexivity|];split;[exact Hcontext|];split;[exact Hagree_mapped|].
      eapply thread_execution_views;[exact Hrun|exact Hviews].
    + rewrite Ethread;reflexivity.
Qed.
Theorem collective_readonly_setup : forall bound settings P expected types first instructions following rest serial_context memory local threads,
  check_execution_context (launch_index_width (settings_limits settings)) serial_context=Returned tt ->
  memory_global_domains memory -> forallb readonly_setup_instructionb instructions=true ->
  forallb (bounded_elementwise_instructionb bound) instructions=true ->
  eval_readonly_setup (launch_index_width (settings_limits settings)) (settings_memory settings) serial_context instructions first memory=Returned (local,memory) ->
  Forall (readonly_setup_participant bound settings P expected types first instructions following rest) threads ->
  forall state prefix suffix,collective_settings state=settings -> collective_memory state=memory ->
    collective_threads state=prefix++threads++suffix ->
  exists schedule events mapped,
    run_trace schedule state=Returned (with_collective state (prefix++mapped++suffix) memory (collective_publications state),events) /\
    Forall (readonly_setup_participant bound settings P expected types local [] following rest) mapped /\
    map participant_setup_context threads=map participant_setup_context mapped.
Proof.
  intros bound settings P expected types first instructions following rest serial_context memory local threads
    Hserial Hglobal Hread Hbounded Esource Hthreads state prefix suffix Es Em Et.
  destruct (finite_participant_choices launch_context participant_setup_context
    (memory_preserving_participant settings memory P)
    (readonly_setup_participant bound settings P expected types local [] following rest) threads)
    as [mapped [Hrun [Hmapped Hcontexts]]].
  - intros thread Hin;eapply readonly_setup_participant_execute;
      [exact Hserial|exact Hglobal|exact Hread|exact Hbounded|exact Esource|].
    apply (proj1 (Forall_forall _ _) Hthreads);exact Hin.
  - destruct (collective_pool_memory_preserving settings memory P threads mapped Hrun state prefix suffix Es Em Et)
      as [schedule [events Erun]].
    exists schedule,events,mapped;auto.
Qed.
