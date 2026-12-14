(** * Source-derived readonly local phase and actual thread-prefix completion.
    This adapter retains the checked readonly region and checked scalar result
    binding. Its total execution premise comes from source admission. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace.
From Kcert.Analyses Require Import contextual.ContextualAdmission readonly.ReadonlyValueRegion admission.ValueRegionAdmission collective.BlockPhaseExecution.
Import ListNotations.
Definition phase_local_types:=[FloatingType Binary32;ScalarType(Integer W32)].
Record checked_phase_local_region iw scope facts ids region := {
  phase_local_readonly:checked_readonly_value_region iw scope YieldExit facts phase_local_types region;
  phase_local_next:admission_facts;
  phase_local_binding:admission_bind_typed facts ids phase_local_types=Some phase_local_next;
}.
Definition certify_phase_local_region iw scope
  (instruction_checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
  facts ids region:option(checked_phase_local_region iw scope facts ids region).
Proof.
  destruct(certify_readonly_value_region iw scope instruction_checker YieldExit facts phase_local_types region)as [checked|];[|exact None].
  destruct(admission_bind_typed facts ids phase_local_types)as [next|]eqn:E;[|exact None].
  exact(Some{|phase_local_readonly:=checked;phase_local_next:=next;phase_local_binding:=E|}).
Defined.
Definition phase_local_parent ids following env:region_resume:={|resume_exit:=ReturnExit;resume_types:=[];
  resume_results:=ids;resume_region:=following;resume_environment:=env|}.
Definition phase_local_control ids region following env:=ThreadRunning YieldExit phase_local_types region env
  (ResumeBranch(phase_local_parent ids following env)FinishThread).
Theorem checked_phase_local_thread_execution : forall iw scope facts ids region
  (checked:checked_phase_local_region iw scope facts ids region) cfg context base env memory fuel following,
  scope context ->check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg(execution_access_context context)base facts env ->
  memory_initialized_extension base memory ->
  (N.to_nat(readonly_value_budget _ _ _ _ _ _(phase_local_readonly _ _ _ _ _ checked))<=fuel)%nat ->
  exists values local,Forall2(defined_runtime_value iw)phase_local_types values /\
    bind_runtime_values env ids values=Returned local /\
    admission_environment_models iw cfg(execution_access_context context)base(phase_local_next _ _ _ _ _ checked)local /\
    thread_execution iw cfg context(phase_local_control ids region following env)memory
      (ThreadRunning ReturnExit []following local FinishThread)memory.
Proof.
  intros iw scope facts ids region checked cfg context base env memory fuel following Scope Context Models Extension Fuel.
  destruct(readonly_value_region_total _ _ _ _ _ _(phase_local_readonly _ _ _ _ _ checked)
    cfg context base env memory fuel Scope Context Models Extension Fuel)as [values[Evaluated Defined]].
  destruct(admission_bind_typed_sound ids phase_local_types facts(phase_local_next _ _ _ _ _ checked)
    iw cfg(execution_access_context context)base env values(phase_local_binding _ _ _ _ _ checked)Defined Models)
    as [local[Binding Local]].
  exists values,local;split;[exact Defined|];split;[exact Binding|];split;[exact Local|].
  unfold phase_local_control;eapply eval_region_thread_execution;[exact Evaluated|].
  cbn [resume_continuation resume_parent phase_local_parent resume_environment resume_results resume_exit resume_types resume_region];
    change(bind_execution(bind_runtime_values env ids values)(fun local=>Returned(ThreadRunning ReturnExit []following local FinishThread))=Returned(ThreadRunning ReturnExit []following local FinishThread)).
  rewrite Binding;reflexivity.
Qed.
Theorem checked_phase_local_collective_prefix : forall settings capabilities scope facts ids region
  (checked:checked_phase_local_region(launch_index_width(settings_limits settings))scope facts ids region)
  context base env memory fuel following generation state index,
  scope(PhysicalContext(settings_limits settings)context) ->
  check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
  admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)
    (physical_access_context context)base facts env ->memory_initialized_extension base memory ->
  (N.to_nat(readonly_value_budget _ _ _ _ _ _(phase_local_readonly _ _ _ _ _ checked))<=fuel)%nat ->
  collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
  nth_error(collective_threads state)index=Some(phase_thread context(phase_local_control ids region following env)generation) ->
  exists values local schedule events,Forall2(defined_runtime_value(launch_index_width(settings_limits settings)))phase_local_types values /\
    bind_runtime_values env ids values=Returned local /\
    admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)
      (physical_access_context context)base(phase_local_next _ _ _ _ _ checked)local /\
    run_trace schedule state=Returned(with_collective state(replace_collective index
      (phase_thread context(ThreadRunning ReturnExit []following local FinishThread)generation)(collective_threads state))
      memory(collective_publications state),events).
Proof.
  intros settings capabilities scope facts ids region checked context base env memory fuel following generation state index
    Scope Bound Models Extension Fuel Settings Capabilities Memory Thread.
  assert(Context:check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)=Returned tt).
  { unfold check_bound_launch_context in Bound;unfold check_execution_context.
    destruct(launch_shape_eqb _ _)eqn:E;[|discriminate].
    destruct(launch_index_width(settings_limits settings));exact Bound.  }
  destruct(checked_phase_local_thread_execution _ _ _ _ _ checked(settings_memory settings)
    (PhysicalContext(settings_limits settings)context)base env memory fuel following Scope Context Models Extension Fuel)
    as [values[local[Defined[Binding[Local Execution]]]]].
  destruct(phase_thread_execution_embed _ _ _ _ _ _ _ _ Execution Bound state index Settings Capabilities Memory Thread)
    as [schedule[events Traced]].
  exists values,local,schedule,events;auto.
Qed.

Theorem phase_local_results_have_actual_store_words : forall iw values,
  Forall2(defined_runtime_value iw)phase_local_types values ->exists partial valid,
  values=[FloatingBinding(FloatBits Binary32 partial);ScalarBinding(Bits(Integer W32)valid)] /\
  floating_raw_valid Binary32 partial /\value_well_formed iw(Bits(Integer W32)partial) /\
  value_well_formed iw(Bits(Integer W32)valid).
Proof.
  intros iw values Defined;unfold phase_local_types in Defined;inversion Defined as [|ty first types rest First Rest];subst;
    inversion Rest as [|ty second types tail Second Tail];subst;inversion Tail;subst.
  destruct first as [scalar|view|[format raw|format]|format view];cbn [defined_runtime_value]in First;try contradiction.
  destruct second as [[actual flag|actual]|other_view|floating|other_format other_view];cbn [defined_runtime_value]in Second;try contradiction.
  destruct First as [Efirst Raw],Second as [Esecond Flag];subst format actual.
  exists raw,flag;split;[reflexivity|];split;[exact Raw|];split;[|exact Flag].
  unfold floating_raw_valid in Raw;unfold value_well_formed,scalar_modulus.
  exact Raw.
Qed.
