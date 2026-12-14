(** * Compiler-derived readonly local progress and framing up to publication. *)
From Stdlib Require Import Lists.List Arith.Wf_nat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence ThreadRank
  AccessEvents Trace.
From Kcert.Analyses Require Import admission.AdmissionCertificate contextual.ContextualAdmission contextual.ContextualValueAdmissionTree readonly.ReadonlyValueRegion admission.ValueRegionAdmission admission.ValueSuffixControlAdmission readonly.ReadonlyValueSuffix readonly.ReadonlySuffixEffects execution.StructuredControlFrame mapping.OutputFoldAccess.
Import ListNotations.
Record admitted_readonly_suffix_control iw scope cfg context base
    (sink:checked_value_suffix iw cfg context base)control:Prop:={
  readonly_suffix_typed:suffix_value_control_admitted iw scope cfg context base sink control;
  readonly_suffix_shape:readonly_suffix_control(suffix_ids _ _ _ _ sink)(suffix_region _ _ _ _ sink)
    (suffix_environment _ _ _ _ sink)control;
}.
Theorem admitted_readonly_suffix_step : forall iw scope cfg context base sink control memory,
  scope context ->check_execution_context iw context=Returned tt ->
  admitted_readonly_suffix_control iw scope cfg context base sink control ->memory_initialized_extension base memory ->
  (forall local,control<>ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread) ->
  exists active,step_thread iw cfg context control memory=Returned(active,memory) /\
    admitted_readonly_suffix_control iw scope cfg context base sink active.
Proof.
  intros iw scope cfg context base sink control memory Scope Context [Typed Shape]Initialized NotReady.
  destruct(suffix_value_control_step _ _ _ _ _ _ _ _ Scope Context Typed Initialized NotReady)
    as [active[final[Step[Next NextMemory]]]].
  destruct(readonly_suffix_step_effects _ _ _ _ _ _ _ _ _ _ Shape NotReady Step)as [NextShape Memory].
  subst final;exists active;split;[exact Step|constructor;assumption].
Qed.
Theorem admitted_readonly_suffix_step_preserves : forall iw scope cfg context base sink control memory active final,
  scope context ->check_execution_context iw context=Returned tt ->
  admitted_readonly_suffix_control iw scope cfg context base sink control ->memory_initialized_extension base memory ->
  (forall local,control<>ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread) ->
  step_thread iw cfg context control memory=Returned(active,final) ->
  final=memory /\admitted_readonly_suffix_control iw scope cfg context base sink active.
Proof.
  intros iw scope cfg context base sink control memory active final Scope Context Checked Initialized NotReady Step.
  destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Checked Initialized NotReady)
    as [next[Actual Next]].
  rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem admitted_readonly_suffix_total : forall iw scope cfg context base sink control memory,
  scope context ->check_execution_context iw context=Returned tt ->
  admitted_readonly_suffix_control iw scope cfg context base sink control ->memory_initialized_extension base memory ->
  exists local,thread_execution iw cfg context control memory
    (ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread)memory /\
    admission_environment_models iw cfg(execution_access_context context)base(suffix_result_facts _ _ _ _ sink)local.
Proof.
  intros iw scope cfg context base sink control memory Scope Context Checked Initialized.
  assert(Total:forall bound control,thread_variant iw control=bound ->
    admitted_readonly_suffix_control iw scope cfg context base sink control ->
    exists local,thread_execution iw cfg context control memory
      (ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread)memory /\
      admission_environment_models iw cfg(execution_access_context context)base(suffix_result_facts _ _ _ _ sink)local).
  { intro bound;induction bound using lt_wf_ind;intros current Rank [Typed Shape].
    destruct Typed as [local Models|expected facts types region env rest Tree Models Rest|
      expected types facts env operands results branch_types following resultfacts rest OperandTypes Copy Following Models Rest].
    - exists local;split;[constructor|exact Models].
    - assert(NotReady:forall local,ThreadRunning expected types region env rest<>
        ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread).
      { intros local E;inversion E;subst;exfalso;eapply suffix_value_continuation_not_finish;[exact Rest|reflexivity]. }
      assert(Active:admitted_readonly_suffix_control iw scope cfg context base sink
        (ThreadRunning expected types region env rest)).
      { constructor;[econstructor;eassumption|exact Shape]. }
      destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Active Initialized NotReady)
        as [next[Step Next]].
      pose proof(step_thread_variant_decreases _ _ _ _ _ _ _
        (suffix_value_control_positive _ _ _ _ _ _ _(readonly_suffix_typed _ _ _ _ _ _ _ Active))Step)as Drop.
      rewrite Rank in Drop;destruct(H(thread_variant iw next)Drop next eq_refl Next)as [local[Execution FinalModels]].
      exists local;split;[econstructor;eassumption|exact FinalModels].
    - assert(Active:admitted_readonly_suffix_control iw scope cfg context base sink
       (ThreadRunning YieldExit branch_types(RegionEnd YieldExit operands)env
        (ResumeBranch(suffix_value_parent expected types results following env)rest))).
      { constructor;[eapply SuffixValueControlAlias;eassumption|exact Shape]. }
      destruct(admitted_readonly_suffix_step _ _ _ _ _ _ _ _ Scope Context Active Initialized
       ltac:(intros local Equal;discriminate))as[next[Step Next]].
      pose proof(step_thread_variant_decreases _ _ _ _ _ _ _
       (suffix_value_control_positive _ _ _ _ _ _ _(readonly_suffix_typed _ _ _ _ _ _ _ Active))Step)as Drop.
      rewrite Rank in Drop;destruct(H(thread_variant iw next)Drop next eq_refl Next)as[local[Execution FinalModels]].
      exists local;split;[econstructor;eassumption|exact FinalModels]. }
  eapply Total;[reflexivity|exact Checked].
Qed.
Theorem admitted_readonly_suffix_access_read : forall iw scope cfg context base sink control memory event,
  admitted_readonly_suffix_control iw scope cfg context base sink control ->
  (forall local,control<>ThreadRunning ReturnExit [] (suffix_region _ _ _ _ sink)local FinishThread) ->
  thread_access iw cfg context control memory=Returned(Some event) ->event_mode event=ReadAccess.
Proof.
  intros iw scope cfg context base sink control memory event [_ Shape]NotReady Access.
  destruct Shape as [local|expected types region env rest Read Rest].
  { exfalso;apply(NotReady local);reflexivity. }
  eapply readonly_control_access_mode with(root:=region)
    (control:=ThreadRunning expected types region env FinishThread);[exact Read| |exact Access].
  split;[constructor|];split;exact I.
Qed.
Theorem checked_readonly_suffix_initial : forall iw scope cfg context base types ids following facts next region env
    (checked:checked_readonly_value_region iw scope YieldExit facts types region)
    (Binding:admission_bind_typed facts ids types=Some next)
    (Models:admission_environment_models iw cfg(execution_access_context context)base facts env),
  admitted_readonly_suffix_control iw scope cfg context base
    (readonly_value_suffix iw cfg context base types ids following facts next env Binding Models)
    (ThreadRunning YieldExit types region env(ResumeBranch
      {|resume_exit:=ReturnExit;resume_types:=[];resume_results:=ids;resume_region:=following;resume_environment:=env|}FinishThread)).
Proof.
  intros;constructor;[eapply checked_readonly_value_suffix_admitted;exact checked|].
  apply readonly_suffix_initial;exact(readonly_value_effect _ _ _ _ _ _ checked).
Qed.
