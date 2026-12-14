(** * Independent logical lane steps can share one physical context.
    The existing collective diamond retains computed control and SSA values.
    It requires no inequality between physical memory owners. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  FixedViews SingleThread MemoryEquivalence OperationalCommutation Trace.
Import ListNotations.

Theorem vector_same_context_memory_diamond : forall settings (capabilities:barrier_capabilities) P context first second memory middle final
    after_first after_second first_observation second_observation,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  control_views P first -> control_views P second ->
  step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) first memory=Returned (after_first,middle) ->
  step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) second middle=Returned (after_second,final) ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) first memory=Returned first_observation ->
  thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) second middle=Returned second_observation ->
  observations_nonconflicting first_observation second_observation ->
  exists swapped last,
    step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) second memory=Returned (after_second,swapped) /\
    thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) second memory=Returned second_observation /\
    step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) first swapped=Returned (after_first,last) /\
    thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) first swapped=Returned first_observation /\
    byte_memory_equiv final last.
Proof.
  intros settings capabilities P context first second memory middle final after_first after_second first_observation second_observation
    Hcontext Hfirst_views Hsecond_views Efirst Esecond Ofirst Osecond Hconflict.
  assert (Cfirst:step_collective_thread settings capabilities (single_thread context first) memory=
      Returned (single_thread context after_first,middle)).
  { rewrite (fixed_views_collective_step P _ _ _ _ _ Hcontext Hfirst_views),Efirst;reflexivity. }
  assert (Csecond:step_collective_thread settings capabilities (single_thread context second) middle=
      Returned (single_thread context after_second,final)).
  { rewrite (fixed_views_collective_step P _ _ _ _ _ Hcontext Hsecond_views),Esecond;reflexivity. }
  destruct (collective_thread_memory_diamond settings capabilities (single_thread context first) (single_thread context second)
    memory middle final (single_thread context after_first) (single_thread context after_second)
    first_observation second_observation Cfirst Csecond Ofirst Osecond Hconflict)
    as [swapped [last [Ssecond [Osecond_new [Sfirst [Ofirst_new Hequiv]]]]]].
  rewrite (fixed_views_collective_step P _ _ _ _ _ Hcontext Hsecond_views) in Ssecond.
  rewrite (fixed_views_collective_step P _ _ _ _ _ Hcontext Hfirst_views) in Sfirst.
  destruct (step_thread _ _ _ second memory) as [[second_control second_memory]|r| |r|r] eqn:Esecond_new;
    cbn [bind_execution] in Ssecond;try discriminate.
  assert (Esecond_control:second_control=after_second).
  { change (thread_state (collective_thread (single_thread context second_control))=
      thread_state (collective_thread (single_thread context after_second)));congruence. }
  assert (Esecond_memory:second_memory=swapped) by congruence;subst second_control second_memory.
  destruct (step_thread _ _ _ first swapped) as [[first_control first_memory]|r| |r|r] eqn:Efirst_new;
    cbn [bind_execution] in Sfirst;try discriminate.
  assert (Efirst_control:first_control=after_first).
  { change (thread_state (collective_thread (single_thread context first_control))=
      thread_state (collective_thread (single_thread context after_first)));congruence. }
  assert (Efirst_memory:first_memory=last) by congruence;subst first_control first_memory.
  exists swapped,last;repeat split;assumption.
Qed.
