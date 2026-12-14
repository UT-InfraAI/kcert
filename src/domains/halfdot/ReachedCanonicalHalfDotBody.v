(** Canonical body evidence needs admission only at actual reached indices. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AddressBinding.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Domains.halfdot Require Import GuardedHalfDotDistinctFuel.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Domains.halfdot Require Import ReachedHalfDotLoopCoupling.
Import ListNotations.
Open Scope Z_scope.

Theorem canonical_half_dot_observed_reached_body_pair : forall body carry_id form ids source_fuel candidate_fuel iw cfg context
    source_parent candidate_parent induction source_memory candidate_memory upper,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  (forall index,0<=index<upper->forall source_seed half_seed valid original candidate,
    bind_runtime_values source_parent [induction;carry_id]
      [ScalarBinding (make_bits iw Index index);source_seed]=Returned original ->
    bind_runtime_values candidate_parent
      [induction;half_dot_carry (half_dot_suffix form);guarded_dot_valid_carry ids]
      [ScalarBinding (make_bits iw Index index);
       FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]=Returned candidate ->
    canonical_half_dot_memory_local_facts source_fuel iw cfg context form ids original candidate source_memory candidate_memory) ->
  observed_half_dot_memory_on_range iw (half_dot_suffix form)
    (half_dot_source_loop_body source_fuel iw cfg context source_parent induction carry_id body)
    (guarded_half_dot_loop_body candidate_fuel iw cfg context candidate_parent induction form ids)
    (observe_half_dot_source_loop_body form source_fuel iw cfg context source_parent induction carry_id)
    source_memory candidate_memory upper.
Proof.
  intros body carry_id form ids source_fuel candidate_fuel iw cfg context source_parent candidate_parent induction source_memory candidate_memory upper
    Described Checked Locals index Range source_seed half_seed valid source_result
    source_final candidate_values candidate_final Source Candidate.
  unfold half_dot_source_loop_body in Source.
  destruct (bind_runtime_values source_parent [induction;carry_id]
    [ScalarBinding (make_bits iw Index index);source_seed])
    as [original|reason| |reason|reason] eqn:SourceBind;cbn [bind_execution] in Source;try discriminate.
  unfold guarded_half_dot_loop_body in Candidate.
  destruct (bind_runtime_values candidate_parent
    [induction;half_dot_carry (half_dot_suffix form);guarded_dot_valid_carry ids]
    [ScalarBinding (make_bits iw Index index);
     FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid])
    as [candidate|reason| |reason|reason] eqn:CandidateBind;
    cbn [bind_execution] in Candidate;try discriminate.
  destruct (Locals index Range source_seed half_seed valid original candidate SourceBind CandidateBind) as
    [[Agree [Fresh [Raw [Negative Positive]]]] [Headers Reads]].
  pose proof (half_dot_source_bound_seed _ _ _ _ _ _ _ SourceBind) as SourceSeed.
  destruct (guarded_half_dot_bound_seeds _ _ _ _ _ _ _ _ _ CandidateBind) as [HalfSeed Valid].
  destruct (original_guarded_half_dot_distinct_fuel_body_coupling body carry_id form ids source_fuel candidate_fuel iw cfg context
    original candidate source_memory candidate_memory source_seed half_seed valid [source_result] source_final
    candidate_values candidate_final Described Checked Agree Fresh Headers Reads Raw SourceSeed
    HalfSeed Valid Negative Positive Source Candidate) as
    (left&right&source_next&half_result&next_valid&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Observation).
  inversion SourceValues;subst source_next.
  exists left,right,half_result,next_valid;repeat split;try assumption.
  unfold observe_half_dot_source_loop_body;rewrite SourceBind;cbn [bind_execution];exact Observation.
Qed.


Theorem canonical_original_reached_recompute_body_pair : forall body carry_id form source_fuel repeated_fuel iw cfg context
    source_parent repeated_parent induction source_memory repeated_memory upper,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  (forall index,0<=index<upper->forall seed original repeated,
    bind_runtime_values source_parent [induction;carry_id]
      [ScalarBinding (make_bits iw Index index);seed]=Returned original ->
    bind_runtime_values repeated_parent [induction;carry_id]
      [ScalarBinding (make_bits iw Index index);seed]=Returned repeated ->
    environments_agree_on
      (readonly_prefix_required_ids (half_dot_prefix form)
        [half_dot_left (half_dot_suffix form);half_dot_right (half_dot_suffix form)])
      original repeated /\prefix_results_fresh (half_dot_prefix form) repeated /\
    memory_headers_equal source_memory repeated_memory /\
    prefix_load_memory_agreement iw cfg (execution_access_context context)
      (half_dot_prefix form) original source_memory repeated_memory) ->
  paired_original_memory_on_range
    (half_dot_source_loop_body source_fuel iw cfg context source_parent induction carry_id body)
    (half_dot_source_loop_body repeated_fuel iw cfg context repeated_parent induction carry_id body) source_memory repeated_memory upper.
Proof.
  intros body carry_id form source_fuel repeated_fuel iw cfg context source_parent repeated_parent induction source_memory repeated_memory upper
    Described Checked Locals index Range seed source_result source_final repeated_result repeated_final Source Repeated.
  unfold half_dot_source_loop_body in Source,Repeated.
  destruct (bind_runtime_values source_parent [induction;carry_id]
    [ScalarBinding (make_bits iw Index index);seed])
    as [original|reason| |reason|reason] eqn:SourceBind;cbn [bind_execution] in Source;try discriminate.
  destruct (bind_runtime_values repeated_parent [induction;carry_id]
    [ScalarBinding (make_bits iw Index index);seed])
    as [repeated|reason| |reason|reason] eqn:RepeatedBind;
    cbn [bind_execution] in Repeated;try discriminate.
  destruct (Locals index Range seed original repeated SourceBind RepeatedBind) as [Agree [Fresh [Headers Reads]]].
  pose proof (original_half_dot_distinct_fuel_recompute_body_coupling body carry_id form source_fuel repeated_fuel iw cfg context
    original repeated source_memory repeated_memory seed [source_result] source_final [repeated_result] repeated_final
    Described Checked Agree Fresh Headers Reads (half_dot_source_bound_seed _ _ _ _ _ _ _ SourceBind)
    (half_dot_source_bound_seed _ _ _ _ _ _ _ RepeatedBind) Source Repeated) as [Values [Memory RepeatedMemory]].
  inversion Values;subst repeated_result;repeat split;assumption.
Qed.
