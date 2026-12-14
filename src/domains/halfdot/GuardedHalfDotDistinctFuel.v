(** Actual original and guarded loops couple across framed distinct memories.
    Raw source operands are defined by source admission, without a finite-value
    restriction. Read-set agreement and freshness are constructor obligations.
    Numerical correctness is obtained only after the execution coupling. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeTypes
  RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AddressBinding.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotTailExecution halfdot.GuardedHalfDotOutput halfdot.HalfDotSourceContextTrace.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling.


(** A half-dot description supplies the supported prefix. The independent
    structural check adds source result uniqueness and load-view freshness. *)
Lemma described_half_dot_readset_supported : forall body carry form,
  describe_half_dot_body carry body=Some form ->
  forallb readonly_prefix_primitiveb (half_dot_prefix form)=true.
Proof.
  intros body carry form Described.
  destruct (describe_half_dot_body_checked _ _ _ Described) as [_ [_ [_ Checked]]].
  apply forallb_forall;intros instruction Hin.
  apply forallb_forall with (x:=instruction) in Checked;[|exact Hin].
  destruct instruction;cbn [half_dot_prefix_instructionb half_dot_prefix_ids] in Checked;
    reflexivity || discriminate.
Qed.

Theorem original_guarded_half_dot_distinct_fuel_body_coupling :
  forall body carry_id form ids source_fuel candidate_fuel iw cfg context original candidate source_memory candidate_memory
    source_seed half_seed valid source_values source_final candidate_values candidate_final,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  environments_agree_on
    (readonly_prefix_required_ids (half_dot_prefix form)
      [half_dot_left (half_dot_suffix form);half_dot_right (half_dot_suffix form)])
    original candidate ->
  prefix_results_fresh (half_dot_prefix form) candidate ->
  memory_headers_equal source_memory candidate_memory ->
  prefix_load_memory_agreement iw cfg (execution_access_context context)
    (half_dot_prefix form) original source_memory candidate_memory ->
  original_half_prefix_raw source_fuel iw cfg context form original source_memory ->
  original carry_id=Some source_seed ->
  candidate (half_dot_carry (half_dot_suffix form))=
    Some (FloatingBinding (FloatBits Binary16 half_seed)) ->
  candidate (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  candidate (guarded_dot_negative_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  candidate (guarded_dot_positive_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  eval_region_in_context source_fuel iw cfg context YieldExit [FloatingType Binary32]
    body original source_memory=Returned (source_values,source_final) ->
  eval_region_in_context candidate_fuel iw cfg context YieldExit
    [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_form_region form ids) candidate candidate_memory=
      Returned (candidate_values,candidate_final) ->
  exists left right source_result half_result next_valid,
    source_values=[source_result] /\ source_final=source_memory /\
    candidate_values=[half_result;guarded_dot_flag_binding next_valid] /\
    candidate_final=candidate_memory /\
    half_dot_scalar_trace iw (half_dot_suffix form)
      (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) source_seed source_result /\
    guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 half_seed)) valid
      (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) half_result next_valid /\
    observe_half_dot_source_region form source_fuel iw cfg context original source_memory=
      Returned ((FloatingBinding (FloatBits Binary16 left),
        FloatingBinding (FloatBits Binary16 right)),(source_values,source_memory)).
Proof.
  intros body carry_id form ids source_fuel candidate_fuel iw cfg context original candidate source_memory candidate_memory
    source_seed half_seed valid source_values source_final candidate_values candidate_final
    Described Checked Agree Fresh Headers Reads Raw SourceSeed HalfSeed Valid Negative Positive Source Candidate.
  destruct (described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _
    Described SourceSeed Source) as
    (remaining&local&lhs&rhs&source_result&Prefix&Left&Right&SourceTrace&SourceValues&SourceMemory).
  destruct (Raw remaining local Prefix) as (left&right&LeftRaw&RightRaw).
  rewrite LeftRaw in Left;inversion Left;subst lhs.
  rewrite RightRaw in Right;inversion Right;subst rhs.
  assert (SourceObservation:observe_half_dot_source_region form source_fuel iw cfg context original source_memory=
    Returned ((FloatingBinding (FloatBits Binary16 left),
      FloatingBinding (FloatBits Binary16 right)),(source_values,source_memory))).
  { destruct (describe_half_dot_body_checked _ _ _ Described) as [SourceBody _].
    pose proof Source as SourceRegion;rewrite SourceBody in SourceRegion.
    unfold half_dot_form_region in SourceRegion;rewrite region_prefix_execution,Prefix in SourceRegion.
    cbn [bind_execution] in SourceRegion.
    unfold observe_half_dot_source_region;rewrite Prefix;cbn [bind_execution].
    rewrite LeftRaw,RightRaw,SourceRegion;cbn [bind_execution].
    rewrite SourceMemory;reflexivity. }
  destruct (checked_readonly_prefix_ordered_operands
    (half_dot_prefix form) source_fuel iw cfg context original candidate source_memory candidate_memory
    remaining local source_memory (half_dot_left (half_dot_suffix form))
    (half_dot_right (half_dot_suffix form))
    (FloatingBinding (FloatBits Binary16 left))
    (FloatingBinding (FloatBits Binary16 right))
    Checked Agree Fresh Headers Reads Prefix LeftRaw RightRaw)
    as [_ [after [CandidatePrefix [CandidateLeft [CandidateRight Preserve]]]]].
  unfold guarded_half_dot_form_region in Candidate.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Candidate) as
    (candidate_remaining&candidate_local&candidate_state&ActualPrefix&Tail).
  destruct(readonly_prefix_checkb_sound _ Checked)as[Supported _].
  destruct(readonly_prefix_success_distinct_fuel(half_dot_prefix form) source_fuel candidate_fuel iw cfg context
    candidate candidate_memory remaining after candidate_memory candidate_remaining candidate_local candidate_state
    Supported CandidatePrefix ActualPrefix)as[SameEnv SameMemory].
  subst candidate_local candidate_state.
  destruct (describe_half_dot_body_checked _ _ _ Described) as [_ [TailChecked _]].
  destruct (guarded_half_dot_tail_execution_step iw (half_dot_suffix form) ids
    candidate_remaining cfg context after candidate_memory candidate_values candidate_final left right half_seed valid
    TailChecked CandidateLeft CandidateRight
    (Preserve _ _ HalfSeed) (Preserve _ _ Valid)
    (Preserve _ _ Negative) (Preserve _ _ Positive) Tail)
    as (half_result&next_valid&CandidateValues&CandidateMemory&CandidateTrace).
  exists left,right,source_result,half_result,next_valid.
  repeat split;assumption.
Qed.

Theorem canonical_half_dot_observed_distinct_fuel_body_pair : forall body carry_id form ids source_fuel candidate_fuel iw cfg context
    source_parent candidate_parent induction source_memory candidate_memory,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  (forall index source_seed half_seed valid original candidate,
    bind_runtime_values source_parent [induction;carry_id]
      [ScalarBinding (make_bits iw Index index);source_seed]=Returned original ->
    bind_runtime_values candidate_parent
      [induction;half_dot_carry (half_dot_suffix form);guarded_dot_valid_carry ids]
      [ScalarBinding (make_bits iw Index index);
       FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]=Returned candidate ->
    canonical_half_dot_memory_local_facts source_fuel iw cfg context form ids original candidate source_memory candidate_memory) ->
  observed_half_dot_memory_body iw (half_dot_suffix form)
    (half_dot_source_loop_body source_fuel iw cfg context source_parent induction carry_id body)
    (guarded_half_dot_loop_body candidate_fuel iw cfg context candidate_parent induction form ids)
    (observe_half_dot_source_loop_body form source_fuel iw cfg context source_parent induction carry_id)
    source_memory candidate_memory.
Proof.
  intros body carry_id form ids source_fuel candidate_fuel iw cfg context source_parent candidate_parent induction source_memory candidate_memory
    Described Checked Locals index source_seed half_seed valid source_result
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
  destruct (Locals index source_seed half_seed valid original candidate SourceBind CandidateBind) as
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

Theorem original_half_dot_distinct_fuel_recompute_body_coupling :
  forall body carry_id form source_fuel repeated_fuel iw cfg context original repeated source_memory repeated_memory initial
    source_values source_final repeated_values repeated_final,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  environments_agree_on
    (readonly_prefix_required_ids (half_dot_prefix form)
      [half_dot_left (half_dot_suffix form);half_dot_right (half_dot_suffix form)])
    original repeated ->
  prefix_results_fresh (half_dot_prefix form) repeated ->
  memory_headers_equal source_memory repeated_memory ->
  prefix_load_memory_agreement iw cfg (execution_access_context context)
    (half_dot_prefix form) original source_memory repeated_memory ->
  original carry_id=Some initial ->repeated carry_id=Some initial ->
  eval_region_in_context source_fuel iw cfg context YieldExit [FloatingType Binary32]
    body original source_memory=Returned (source_values,source_final) ->
  eval_region_in_context repeated_fuel iw cfg context YieldExit [FloatingType Binary32]
    body repeated repeated_memory=Returned (repeated_values,repeated_final) ->
  source_values=repeated_values /\source_final=source_memory /\repeated_final=repeated_memory.
Proof.
  intros body carry_id form source_fuel repeated_fuel iw cfg context original repeated source_memory repeated_memory initial
    source_values source_final repeated_values repeated_final Described Checked Agree
    Fresh Headers Reads SourceSeed RepeatedSeed Source Repeated.
  destruct (described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _
    Described SourceSeed Source) as
    (remaining&local&lhs&rhs&source_result&Prefix&Left&Right&SourceTrace&SourceValues&SourceMemory).
  destruct (checked_readonly_prefix_ordered_operands (half_dot_prefix form) source_fuel iw cfg context
    original repeated source_memory repeated_memory remaining local source_memory
    (half_dot_left (half_dot_suffix form)) (half_dot_right (half_dot_suffix form)) lhs rhs
    Checked Agree Fresh Headers Reads Prefix Left Right)
    as [_ [after [RepeatPrefix [RepeatLeft [RepeatRight Preserve]]]]].
  destruct (described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _
    Described RepeatedSeed Repeated) as
    (repeated_remaining&repeated_local&repeated_left&repeated_right&repeated_result&
      ActualPrefix&ActualLeft&ActualRight&RepeatedTrace&RepeatedValues&RepeatedMemory).
  destruct(readonly_prefix_checkb_sound _ Checked)as[Supported _].
  destruct(readonly_prefix_success_distinct_fuel(half_dot_prefix form) source_fuel repeated_fuel iw cfg context
    repeated repeated_memory remaining after repeated_memory repeated_remaining repeated_local repeated_memory
    Supported RepeatPrefix ActualPrefix)as[SameEnv SameMemory].
  subst repeated_local.
  rewrite RepeatLeft in ActualLeft;inversion ActualLeft;subst repeated_left.
  rewrite RepeatRight in ActualRight;inversion ActualRight;subst repeated_right.
  destruct (described_half_dot_execution _ _ _ _ _ _ _ _ _ _ _ Described Source) as
    (unused&operands&final_environment&value&ExecutedPrefix&Sequence&Result&Values&Memory).
  pose proof (half_dot_sequence_extension_ids_distinct _ _ _ _ Sequence) as Extensions.
  destruct (describe_half_dot_body_checked _ _ _ Described) as [_ [TailChecked _]].
  pose proof (checked_half_dot_carry_product_distinct _ TailChecked) as Carry.
  assert (source_result=repeated_result) by
    (eapply half_dot_scalar_trace_deterministic;eassumption).
  subst repeated_result;rewrite SourceValues,RepeatedValues;repeat split;assumption.
Qed.

Theorem canonical_original_distinct_fuel_recompute_body_pair : forall body carry_id form source_fuel repeated_fuel iw cfg context
    source_parent repeated_parent induction source_memory repeated_memory,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  (forall index seed original repeated,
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
  paired_original_memory_body
    (half_dot_source_loop_body source_fuel iw cfg context source_parent induction carry_id body)
    (half_dot_source_loop_body repeated_fuel iw cfg context repeated_parent induction carry_id body) source_memory repeated_memory.
Proof.
  intros body carry_id form source_fuel repeated_fuel iw cfg context source_parent repeated_parent induction source_memory repeated_memory
    Described Checked Locals index seed source_result source_final repeated_result repeated_final Source Repeated.
  unfold half_dot_source_loop_body in Source,Repeated.
  destruct (bind_runtime_values source_parent [induction;carry_id]
    [ScalarBinding (make_bits iw Index index);seed])
    as [original|reason| |reason|reason] eqn:SourceBind;cbn [bind_execution] in Source;try discriminate.
  destruct (bind_runtime_values repeated_parent [induction;carry_id]
    [ScalarBinding (make_bits iw Index index);seed])
    as [repeated|reason| |reason|reason] eqn:RepeatedBind;
    cbn [bind_execution] in Repeated;try discriminate.
  destruct (Locals _ _ _ _ SourceBind RepeatedBind) as [Agree [Fresh [Headers Reads]]].
  pose proof (original_half_dot_distinct_fuel_recompute_body_coupling body carry_id form source_fuel repeated_fuel iw cfg context
    original repeated source_memory repeated_memory seed [source_result] source_final [repeated_result] repeated_final
    Described Checked Agree Fresh Headers Reads (half_dot_source_bound_seed _ _ _ _ _ _ _ SourceBind)
    (half_dot_source_bound_seed _ _ _ _ _ _ _ RepeatedBind) Source Repeated) as [Values [Memory RepeatedMemory]].
  inversion Values;subst repeated_result;repeat split;assumption.
Qed.
