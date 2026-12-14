(** * Source-checked typed readonly regions begin a checked suffix phase.
    These constructors bind the actual result identifiers and environments.
    No successful execution or preinitialized scratch certificate is supplied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality StaticTypes.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import admission.ValueRegionAdmission contextual.ContextualAdmission contextual.ContextualValueAdmissionTree readonly.ReadonlyValueRegion admission.ValueSuffixControlAdmission admission.OwnedBlockLocalAdmission.
Import ListNotations.
Definition readonly_value_suffix iw cfg context base types ids following facts next env
    (Binding:admission_bind_typed facts ids types=Some next)
    (Models:admission_environment_models iw cfg(execution_access_context context)base facts env)
    :checked_value_suffix iw cfg context base:={|
  suffix_types:=types;suffix_ids:=ids;suffix_region:=following;suffix_environment:=env;
  suffix_facts:=facts;suffix_result_facts:=next;suffix_binding:=Binding;suffix_models:=Models|}.
Theorem checked_readonly_value_suffix_admitted : forall iw scope cfg context base types ids following facts next region env
    (checked:checked_readonly_value_region iw scope YieldExit facts types region)
    (Binding:admission_bind_typed facts ids types=Some next)
    (Models:admission_environment_models iw cfg(execution_access_context context)base facts env),
  suffix_value_control_admitted iw scope cfg context base
    (readonly_value_suffix iw cfg context base types ids following facts next env Binding Models)
    (ThreadRunning YieldExit types region env(ResumeBranch
      {|resume_exit:=ReturnExit;resume_types:=[];resume_results:=ids;resume_region:=following;resume_environment:=env|}FinishThread)).
Proof.
  intros;eapply SuffixValueControlRunning.
  - exact(readonly_value_tree _ _ _ _ _ _ checked).
  - exact Models.
  - apply SuffixValueContinuationTerminal.
Qed.
Theorem checked_phase_local_residual_suffix_admitted : forall iw scope facts ids region
    (checked:checked_phase_local_region iw scope facts ids region)cfg context base env following
    (Models:admission_environment_models iw cfg(execution_access_context context)base facts env),
  suffix_value_control_admitted iw scope cfg context base
    (readonly_value_suffix iw cfg context base phase_local_types ids following facts
      (phase_local_next _ _ _ _ _ checked)env(phase_local_binding _ _ _ _ _ checked)Models)
    (phase_local_control ids region following env).
Proof.
  intros;unfold phase_local_control,phase_local_parent;eapply checked_readonly_value_suffix_admitted;
    exact(phase_local_readonly _ _ _ _ _ checked).
Qed.
Lemma admission_bind_typed_keeps_known_fact : forall ids types facts next id fact,
  admission_bind_typed facts ids types=Some next ->admission_lookup facts id=Some fact ->
  admission_lookup next id=Some fact.
Proof.
  induction ids as [|fresh ids IH];intros [|ty types]facts next id fact Binding Lookup;
    cbn [admission_bind_typed]in Binding;try discriminate.
  - inversion Binding;subst;exact Lookup.
  - destruct(admission_type_fact ty)as [newfact|]eqn:TypeFact;[|discriminate].
    destruct(admission_bind facts fresh newfact)as [local|]eqn:Bind;[|discriminate].
    eapply IH;[exact Binding|].
    unfold admission_bind in Bind;destruct(admission_lookup facts fresh)eqn:Absent;[discriminate|].
    inversion Bind;subst local;cbn [admission_lookup];destruct(Nat.eqb id fresh)eqn:Different;[|exact Lookup].
    apply Nat.eqb_eq in Different;subst id;rewrite Absent in Lookup;discriminate.
Qed.
Theorem admission_bind_typed_checks_result_operands : forall ids types facts next,
  admission_bind_typed facts ids types=Some next ->admission_runtime_operands_check next ids types=true.
Proof.
  induction ids as [|id ids IH];intros [|ty types]facts next Binding;cbn [admission_bind_typed]in Binding;try discriminate.
  - reflexivity.
  - destruct(admission_type_fact ty)as [fact|]eqn:TypeFact;[|discriminate].
    destruct(admission_bind facts id fact)as [local|]eqn:Bind;[|discriminate].
    assert(Lookup:admission_lookup local id=Some fact).
    { unfold admission_bind in Bind;destruct(admission_lookup facts id);[discriminate|].
      inversion Bind;subst local;cbn [admission_lookup];rewrite Nat.eqb_refl;reflexivity. }
    pose proof(admission_bind_typed_keeps_known_fact _ _ _ _ _ _ Binding Lookup)as Result.
    cbn [admission_runtime_operands_check];rewrite Result.
    assert(RuntimeType:admission_runtime_type fact=Some ty).
    { destruct ty;cbn [admission_type_fact ]in TypeFact;try discriminate;inversion TypeFact;reflexivity. }
    rewrite RuntimeType,(proj2(runtime_type_eqb_spec ty ty)eq_refl),(IH types local next Binding);reflexivity.
Qed.
Theorem checked_value_suffix_ready_values : forall iw cfg context base (sink:checked_value_suffix iw cfg context base)local,
  admission_environment_models iw cfg(execution_access_context context)base(suffix_result_facts _ _ _ _ sink)local ->
  exists values,lookup_bindings local(suffix_ids _ _ _ _ sink)=Returned values /\
    Forall2(defined_runtime_value iw)(suffix_types _ _ _ _ sink)values.
Proof.
  intros;eapply admission_runtime_operands_sound;[|exact H].
  eapply admission_bind_typed_checks_result_operands;exact(suffix_binding _ _ _ _ sink).
Qed.
Theorem checked_phase_local_ready_store_words : forall iw scope facts ids region
  (checked:checked_phase_local_region iw scope facts ids region)cfg context base local,
  admission_environment_models iw cfg(execution_access_context context)base(phase_local_next _ _ _ _ _ checked)local ->
  exists partial valid,lookup_bindings local ids=Returned
    [FloatingBinding(FloatBits Binary32 partial);ScalarBinding(Bits(Integer W32)valid)] /\
    floating_raw_valid Binary32 partial /\value_well_formed iw(Bits(Integer W32)partial) /\
    value_well_formed iw(Bits(Integer W32)valid).
Proof.
  intros iw scope facts ids region checked cfg context base local Models.
  destruct(admission_runtime_operands_sound ids phase_local_types iw cfg(execution_access_context context)base
    (phase_local_next _ _ _ _ _ checked)local
    (admission_bind_typed_checks_result_operands _ _ _ _(phase_local_binding _ _ _ _ _ checked))Models)
    as [values[Lookup Defined]].
  destruct(phase_local_results_have_actual_store_words _ _ Defined)as [partial[valid[Values[Raw[Partial Valid]]]]].
  subst values;exists partial,valid;auto.
Qed.
