(** Actual original and guarded loops compute one shared ordered sample list,
    across framed distinct memories or one shared memory.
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

(** This property follows from defined operand typing of the original prefix.
    It allows all initialized FP16 bit patterns, including NaNs and infinities. *)
Definition original_half_prefix_raw fuel iw cfg context form env memory :=
  forall remaining local,
    eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) env memory=
      Returned (remaining,(local,memory)) ->
    exists left right,
      local (half_dot_left (half_dot_suffix form))=
        Some (FloatingBinding (FloatBits Binary16 left)) /\
      local (half_dot_right (half_dot_suffix form))=
        Some (FloatingBinding (FloatBits Binary16 right)).

Definition guarded_half_dot_loop_body fuel iw cfg context parent induction form ids :=
  fun index carried memory=>bind_execution
    (bind_runtime_values parent
      [induction;half_dot_carry (half_dot_suffix form);guarded_dot_valid_carry ids]
      (ScalarBinding (make_bits iw Index index)::carried))
    (fun local=>eval_region_in_context fuel iw cfg context YieldExit
      [FloatingType Binary16;ScalarType (Integer W1)]
      (guarded_half_dot_form_region form ids) local memory).

(** These local facts are obtained by the checked constructor and admission.
    They concern dependencies, identifier freshness, constant bindings, and
    original definedness. They do not mention candidate samples or errors. *)
Definition canonical_half_dot_local_facts fuel iw cfg context form ids original candidate memory :=
  environments_agree_on
    (readonly_prefix_required_ids (half_dot_prefix form)
      [half_dot_left (half_dot_suffix form);half_dot_right (half_dot_suffix form)])
    original candidate /\
  prefix_results_fresh (half_dot_prefix form) candidate /\
  original_half_prefix_raw fuel iw cfg context form original memory /\
  candidate (guarded_dot_negative_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) /\
  candidate (guarded_dot_positive_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)).

Lemma half_dot_source_bound_seed : forall iw parent induction carry_id index seed local,
  bind_runtime_values parent [induction;carry_id]
    [ScalarBinding (make_bits iw Index index);seed]=Returned local ->
  local carry_id=Some seed.
Proof.
  intros iw parent induction carry_id index seed local Bind.
  cbn [bind_runtime_values] in Bind.
  destruct (bind_fresh parent induction (ScalarBinding (make_bits iw Index index)))
    as [first|reason| |reason|reason] eqn:First;cbn [bind_execution] in Bind;try discriminate.
  destruct (bind_fresh first carry_id seed) as [second|reason| |reason|reason] eqn:Second;
    cbn [bind_execution bind_runtime_values] in Bind;try discriminate.
  inversion Bind;subst;exact (bind_fresh_lookup _ _ _ _ Second).
Qed.

Lemma guarded_half_dot_bound_seeds : forall iw parent induction carry_id valid_id
    index seed flag local,
  bind_runtime_values parent [induction;carry_id;valid_id]
    [ScalarBinding (make_bits iw Index index);seed;flag]=Returned local ->
  local carry_id=Some seed /\local valid_id=Some flag.
Proof.
  intros iw parent induction carry_id valid_id index seed flag local Bind.
  cbn [bind_runtime_values] in Bind.
  destruct (bind_fresh parent induction (ScalarBinding (make_bits iw Index index)))
    as [first|reason| |reason|reason] eqn:First;cbn [bind_execution] in Bind;try discriminate.
  destruct (bind_fresh first carry_id seed) as [second|reason| |reason|reason] eqn:Second;
    cbn [bind_execution bind_runtime_values] in Bind;try discriminate.
  destruct (bind_fresh second valid_id flag) as [third|reason| |reason|reason] eqn:Third;
    cbn [bind_execution bind_runtime_values] in Bind;try discriminate.
  inversion Bind;subst;split.
  - eapply bind_fresh_preserves_known;[exact Third|exact (bind_fresh_lookup _ _ _ _ Second)].
  - exact (bind_fresh_lookup _ _ _ _ Third).
Qed.

(** An actual half FMA on raw half operands cannot produce poison or undef.
    This fact is independent of finiteness and allows failed guards to continue. *)
Lemma guarded_half_dot_step_raw_result : forall iw half_seed valid left right result next_valid,
  guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 half_seed)) valid
    (FloatingBinding (FloatBits Binary16 left))
    (FloatingBinding (FloatBits Binary16 right)) result next_valid ->
  exists raw,result=FloatingBinding (FloatBits Binary16 raw).
Proof.
  intros iw half_seed valid left right result next_valid Trace.
  destruct (guarded_half_dot_step_fma _ _ _ _ _ _ _ Trace) as [args [Pair Fma]].
  destruct Pair as [-> | ->];cbn [app] in Fma;
    destruct (eval_float_fma_bits _ _ _ _ _ _ _ Fma) as [raw [Result _]];
    exists raw;exact Result.
Qed.

(** The pair witness has actual executions as antecedents. It is supplied by
    the canonical body theorem, rather than numerical facts from a caller. *)
Definition paired_half_dot_body iw tail (source_body candidate_body:runtime_loop_body)
    (memory:byte_memory) :=
  forall index source_seed half_seed valid source_result source_final
    candidate_values candidate_final,
  source_body index [source_seed] memory=Returned ([source_result],source_final) ->
  candidate_body index [FloatingBinding (FloatBits Binary16 half_seed);
    guarded_dot_flag_binding valid] memory=Returned (candidate_values,candidate_final) ->
  exists left right half_result next_valid,
    source_final=memory /\ candidate_final=memory /\
    candidate_values=[half_result;guarded_dot_flag_binding next_valid] /\
    half_dot_scalar_trace iw tail (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) source_seed source_result /\
    guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 half_seed)) valid
      (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) half_result next_valid.

(** Complete original recomputation uses the original carry type and seed.
    Extra speculative bindings may differ outside the checked prefix read set. *)

Definition paired_original_body (source_body repeated_body:runtime_loop_body) (memory:byte_memory) :=
  forall index seed source_result source_final repeated_result repeated_final,
    source_body index [seed] memory=Returned ([source_result],source_final) ->
    repeated_body index [seed] memory=Returned ([repeated_result],repeated_final) ->
    source_result=repeated_result /\source_final=memory /\repeated_final=memory.

(** The false branch runs the whole original loop from the original seed.
    No already computed approximate carry occurs in its input list. *)

(** Framed distinct memories. *)
Theorem original_guarded_half_dot_memory_body_coupling :
  forall body carry_id form ids fuel iw cfg context original candidate source_memory candidate_memory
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
  original_half_prefix_raw fuel iw cfg context form original source_memory ->
  original carry_id=Some source_seed ->
  candidate (half_dot_carry (half_dot_suffix form))=
    Some (FloatingBinding (FloatBits Binary16 half_seed)) ->
  candidate (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  candidate (guarded_dot_negative_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  candidate (guarded_dot_positive_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    body original source_memory=Returned (source_values,source_final) ->
  eval_region_in_context fuel iw cfg context YieldExit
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
    observe_half_dot_source_region form fuel iw cfg context original source_memory=
      Returned ((FloatingBinding (FloatBits Binary16 left),
        FloatingBinding (FloatBits Binary16 right)),(source_values,source_memory)).
Proof.
  intros body carry_id form ids fuel iw cfg context original candidate source_memory candidate_memory
    source_seed half_seed valid source_values source_final candidate_values candidate_final
    Described Checked Agree Fresh Headers Reads Raw SourceSeed HalfSeed Valid Negative Positive Source Candidate.
  destruct (described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _
    Described SourceSeed Source) as
    (remaining&local&lhs&rhs&source_result&Prefix&Left&Right&SourceTrace&SourceValues&SourceMemory).
  destruct (Raw remaining local Prefix) as (left&right&LeftRaw&RightRaw).
  rewrite LeftRaw in Left;inversion Left;subst lhs.
  rewrite RightRaw in Right;inversion Right;subst rhs.
  assert (SourceObservation:observe_half_dot_source_region form fuel iw cfg context original source_memory=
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
    (half_dot_prefix form) fuel iw cfg context original candidate source_memory candidate_memory
    remaining local source_memory (half_dot_left (half_dot_suffix form))
    (half_dot_right (half_dot_suffix form))
    (FloatingBinding (FloatBits Binary16 left))
    (FloatingBinding (FloatBits Binary16 right))
    Checked Agree Fresh Headers Reads Prefix LeftRaw RightRaw)
    as [_ [after [CandidatePrefix [CandidateLeft [CandidateRight Preserve]]]]].
  unfold guarded_half_dot_form_region in Candidate.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Candidate) as
    (candidate_remaining&candidate_local&candidate_state&ActualPrefix&Tail).
  rewrite CandidatePrefix in ActualPrefix;inversion ActualPrefix;
    subst candidate_remaining candidate_local candidate_state.
  destruct (describe_half_dot_body_checked _ _ _ Described) as [_ [TailChecked _]].
  destruct (guarded_half_dot_tail_execution_step iw (half_dot_suffix form) ids
    remaining cfg context after candidate_memory candidate_values candidate_final left right half_seed valid
    TailChecked CandidateLeft CandidateRight
    (Preserve _ _ HalfSeed) (Preserve _ _ Valid)
    (Preserve _ _ Negative) (Preserve _ _ Positive) Tail)
    as (half_result&next_valid&CandidateValues&CandidateMemory&CandidateTrace).
  exists left,right,source_result,half_result,next_valid.
  repeat split;assumption.
Qed.

Definition canonical_half_dot_memory_local_facts fuel iw cfg context form ids
    original candidate source_memory candidate_memory :=
  canonical_half_dot_local_facts fuel iw cfg context form ids original candidate source_memory /\
  memory_headers_equal source_memory candidate_memory /\
  prefix_load_memory_agreement iw cfg (execution_access_context context)
    (half_dot_prefix form) original source_memory candidate_memory.

Definition paired_half_dot_memory_body iw tail (source_body candidate_body:runtime_loop_body)
    (source_memory candidate_memory:byte_memory) :=
  forall index source_seed half_seed valid source_result source_final
    candidate_values candidate_final,
  source_body index [source_seed] source_memory=Returned ([source_result],source_final) ->
  candidate_body index [FloatingBinding (FloatBits Binary16 half_seed);
    guarded_dot_flag_binding valid] candidate_memory=Returned (candidate_values,candidate_final) ->
  exists left right half_result next_valid,
    source_final=source_memory /\ candidate_final=candidate_memory /\
    candidate_values=[half_result;guarded_dot_flag_binding next_valid] /\
    half_dot_scalar_trace iw tail (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) source_seed source_result /\
    guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 half_seed)) valid
      (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) half_result next_valid.

Theorem paired_runtime_half_dot_memory_loops : forall source_fuel candidate_fuel iw tail
    source_body candidate_body iv upper step source_seed half_seed valid source_memory candidate_memory
    source_values source_final candidate_values candidate_final,
  paired_half_dot_memory_body iw tail source_body candidate_body source_memory candidate_memory ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    iv upper step [source_seed] source_memory=Returned (source_values,source_final) ->
  run_runtime_for candidate_fuel iw [FloatingType Binary16;ScalarType (Integer W1)]
    candidate_body iv upper step
    [FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid] candidate_memory=
      Returned (candidate_values,candidate_final) ->
  exists samples source_result half_result result_valid,
    source_values=[source_result] /\ source_final=source_memory /\
    candidate_values=[half_result;guarded_dot_flag_binding result_valid] /\
    candidate_final=candidate_memory /\
    half_dot_fold_trace iw tail source_seed samples source_result /\
    guarded_half_dot_fold_trace iw (FloatingBinding (FloatBits Binary16 half_seed))
      valid samples half_result result_valid /\
    (step=1 ->map fst samples=half_dot_iteration_indices iv (Z.to_nat (upper-iv))).
Proof.
  induction source_fuel as [|source_fuel IH];intros candidate_fuel iw tail
    source_body candidate_body iv upper step source_seed half_seed valid source_memory candidate_memory
    source_values source_final candidate_values candidate_final Pair Source Candidate;
    unfold run_runtime_for in Source,Candidate;cbn [run_typed_for] in Source;
    destruct (iv<?upper) eqn:Active.
  - discriminate.
  - destruct candidate_fuel;cbn [run_typed_for] in Candidate;rewrite Active in Candidate;
      inversion Source;inversion Candidate;subst;
      exists [],source_seed,(FloatingBinding (FloatBits Binary16 half_seed)),valid;
      repeat split;try reflexivity;try constructor;
      intros Unit;apply Z.ltb_ge in Active;
      rewrite (half_dot_inactive_count iv upper Active);reflexivity.
  - destruct candidate_fuel as [|candidate_fuel];cbn [run_typed_for] in Candidate;
      rewrite Active in Candidate;[discriminate|].
    destruct (signed_index_rangeb iw (iv+step)) eqn:Range;[|discriminate].
    destruct (check_typed_region_result (runtime_arguments_check iw [FloatingType Binary32])
      (source_body iv [source_seed] source_memory))
      as [[source_carried source_state]|reason| |reason|reason] eqn:SourceIteration;
      cbn [bind_execution] in Source;try discriminate.
    destruct (checked_fp32_single_result _ _ _ _ SourceIteration) as
      [source_next [SourceCarried SourceReturned]];subst source_carried.
    destruct (check_typed_region_result
      (runtime_arguments_check iw [FloatingType Binary16;ScalarType (Integer W1)])
      (candidate_body iv [FloatingBinding (FloatBits Binary16 half_seed);
        guarded_dot_flag_binding valid] candidate_memory))
      as [[candidate_carried candidate_state]|reason| |reason|reason] eqn:CandidateIteration;
      cbn [bind_execution] in Candidate;try discriminate.
    pose proof (checked_guarded_result_original _ _ _ _ CandidateIteration) as CandidateReturned.
    destruct (Pair _ _ _ _ _ _ _ _ SourceReturned CandidateReturned) as
      (left&right&half_next&next_valid&SourceMemory&CandidateMemory&CandidateCarried&SourceStep&CandidateStep).
    subst source_state candidate_state candidate_carried.
    destruct (guarded_half_dot_step_raw_result _ _ _ _ _ _ _ CandidateStep) as [raw HalfNext];subst half_next.
    destruct (IH candidate_fuel iw tail source_body candidate_body (iv+step) upper step
      source_next raw next_valid source_memory candidate_memory source_values source_final candidate_values candidate_final
      Pair Source Candidate) as
      (samples&source_result&half_result&result_valid&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Indices).
    exists ((iv,(FloatingBinding (FloatBits Binary16 left),
      FloatingBinding (FloatBits Binary16 right)))::samples),source_result,half_result,result_valid.
    repeat split;try assumption;try (econstructor;eassumption).
    intros Unit;subst step;apply Z.ltb_lt in Active.
    rewrite (half_dot_active_count iv upper Active);cbn [map half_dot_iteration_indices].
    rewrite (Indices eq_refl);reflexivity.
  - destruct candidate_fuel;cbn [run_typed_for] in Candidate;rewrite Active in Candidate;
      inversion Source;inversion Candidate;subst;
      exists [],source_seed,(FloatingBinding (FloatBits Binary16 half_seed)),valid;
      repeat split;try reflexivity;try constructor;
      intros Unit;apply Z.ltb_ge in Active;
      rewrite (half_dot_inactive_count iv upper Active);reflexivity.
Qed.

Theorem canonical_half_dot_memory_body_pair : forall body carry_id form ids fuel iw cfg context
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
    canonical_half_dot_memory_local_facts fuel iw cfg context form ids original candidate source_memory candidate_memory) ->
  paired_half_dot_memory_body iw (half_dot_suffix form)
    (half_dot_source_loop_body fuel iw cfg context source_parent induction carry_id body)
    (guarded_half_dot_loop_body fuel iw cfg context candidate_parent induction form ids) source_memory candidate_memory.
Proof.
  intros body carry_id form ids fuel iw cfg context source_parent candidate_parent induction source_memory candidate_memory
    Described Checked Locals index source_seed half_seed valid source_result
    source_final candidate_values candidate_final Source Candidate.
  unfold half_dot_source_loop_body in Source;cbn [bind_execution] in Source.
  destruct (bind_runtime_values source_parent [induction;carry_id]
    [ScalarBinding (make_bits iw Index index);source_seed])
    as [original|reason| |reason|reason] eqn:SourceBind;cbn [bind_execution] in Source;try discriminate.
  unfold guarded_half_dot_loop_body in Candidate;cbn [bind_execution] in Candidate.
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
  destruct (original_guarded_half_dot_memory_body_coupling body carry_id form ids fuel iw cfg context
    original candidate source_memory candidate_memory source_seed half_seed valid [source_result] source_final
    candidate_values candidate_final Described Checked Agree Fresh Headers Reads Raw SourceSeed
    HalfSeed Valid Negative Positive Source Candidate) as
    (left&right&source_next&half_result&next_valid&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Observation).
  inversion SourceValues;subst source_next.
  exists left,right,half_result,next_valid;repeat split;assumption.
Qed.

(** Complete original recomputation uses the original carry type and seed.
    Extra speculative bindings may differ outside the checked prefix read set. *)
Theorem original_half_dot_memory_recompute_body_coupling :
  forall body carry_id form fuel iw cfg context original repeated source_memory repeated_memory initial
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
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    body original source_memory=Returned (source_values,source_final) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    body repeated repeated_memory=Returned (repeated_values,repeated_final) ->
  source_values=repeated_values /\source_final=source_memory /\repeated_final=repeated_memory.
Proof.
  intros body carry_id form fuel iw cfg context original repeated source_memory repeated_memory initial
    source_values source_final repeated_values repeated_final Described Checked Agree
    Fresh Headers Reads SourceSeed RepeatedSeed Source Repeated.
  destruct (described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _
    Described SourceSeed Source) as
    (remaining&local&lhs&rhs&source_result&Prefix&Left&Right&SourceTrace&SourceValues&SourceMemory).
  destruct (checked_readonly_prefix_ordered_operands (half_dot_prefix form) fuel iw cfg context
    original repeated source_memory repeated_memory remaining local source_memory
    (half_dot_left (half_dot_suffix form)) (half_dot_right (half_dot_suffix form)) lhs rhs
    Checked Agree Fresh Headers Reads Prefix Left Right)
    as [_ [after [RepeatPrefix [RepeatLeft [RepeatRight Preserve]]]]].
  destruct (described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _
    Described RepeatedSeed Repeated) as
    (repeated_remaining&repeated_local&repeated_left&repeated_right&repeated_result&
      ActualPrefix&ActualLeft&ActualRight&RepeatedTrace&RepeatedValues&RepeatedMemory).
  rewrite RepeatPrefix in ActualPrefix;inversion ActualPrefix;
    subst repeated_remaining repeated_local.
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

Definition paired_original_memory_body (source_body repeated_body:runtime_loop_body) (source_memory repeated_memory:byte_memory) :=
  forall index seed source_result source_final repeated_result repeated_final,
    source_body index [seed] source_memory=Returned ([source_result],source_final) ->
    repeated_body index [seed] repeated_memory=Returned ([repeated_result],repeated_final) ->
    source_result=repeated_result /\source_final=source_memory /\repeated_final=repeated_memory.

Theorem paired_runtime_original_memory_recomputation : forall source_fuel repeated_fuel iw
    source_body repeated_body iv upper step initial source_memory repeated_memory source_values source_final
    repeated_values repeated_final,
  paired_original_memory_body source_body repeated_body source_memory repeated_memory ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    iv upper step [initial] source_memory=Returned (source_values,source_final) ->
  run_runtime_for repeated_fuel iw [FloatingType Binary32] repeated_body
    iv upper step [initial] repeated_memory=Returned (repeated_values,repeated_final) ->
  source_values=repeated_values /\source_final=source_memory /\repeated_final=repeated_memory.
Proof.
  induction source_fuel as [|source_fuel IH];intros repeated_fuel iw source_body repeated_body
    iv upper step initial source_memory repeated_memory source_values source_final repeated_values repeated_final
    Pair Source Repeated;
    unfold run_runtime_for in Source,Repeated;cbn [run_typed_for] in Source;
    destruct (iv<?upper) eqn:Active.
  - discriminate.
  - destruct repeated_fuel;cbn [run_typed_for] in Repeated;rewrite Active in Repeated;
      inversion Source;inversion Repeated;subst;repeat split;reflexivity.
  - destruct repeated_fuel as [|repeated_fuel];cbn [run_typed_for] in Repeated;
      rewrite Active in Repeated;[discriminate|].
    destruct (signed_index_rangeb iw (iv+step)) eqn:Range;[|discriminate].
    destruct (check_typed_region_result (runtime_arguments_check iw [FloatingType Binary32])
      (source_body iv [initial] source_memory))
      as [[source_carried source_state]|reason| |reason|reason] eqn:SourceIteration;
      cbn [bind_execution] in Source;try discriminate.
    destruct (checked_fp32_single_result _ _ _ _ SourceIteration) as
      [source_next [SourceCarried SourceReturned]];subst source_carried.
    destruct (check_typed_region_result (runtime_arguments_check iw [FloatingType Binary32])
      (repeated_body iv [initial] repeated_memory))
      as [[repeated_carried repeated_state]|reason| |reason|reason] eqn:RepeatedIteration;
      cbn [bind_execution] in Repeated;try discriminate.
    destruct (checked_fp32_single_result _ _ _ _ RepeatedIteration) as
      [repeated_next [RepeatedCarried RepeatedReturned]];subst repeated_carried.
    destruct (Pair _ _ _ _ _ _ SourceReturned RepeatedReturned) as [Next [SourceMemory RepeatedMemory]].
    subst repeated_next source_state repeated_state.
    eapply IH;[exact Pair|exact Source|exact Repeated].
  - destruct repeated_fuel;cbn [run_typed_for] in Repeated;rewrite Active in Repeated;
      inversion Source;inversion Repeated;subst;repeat split;reflexivity.
Qed.

Theorem canonical_original_memory_recompute_body_pair : forall body carry_id form fuel iw cfg context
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
    (half_dot_source_loop_body fuel iw cfg context source_parent induction carry_id body)
    (half_dot_source_loop_body fuel iw cfg context repeated_parent induction carry_id body) source_memory repeated_memory.
Proof.
  intros body carry_id form fuel iw cfg context source_parent repeated_parent induction source_memory repeated_memory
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
  pose proof (original_half_dot_memory_recompute_body_coupling body carry_id form fuel iw cfg context
    original repeated source_memory repeated_memory seed [source_result] source_final [repeated_result] repeated_final
    Described Checked Agree Fresh Headers Reads (half_dot_source_bound_seed _ _ _ _ _ _ _ SourceBind)
    (half_dot_source_bound_seed _ _ _ _ _ _ _ RepeatedBind) Source Repeated) as [Values [Memory RepeatedMemory]].
  inversion Values;subst repeated_result;repeat split;assumption.
Qed.

(** The false branch runs the whole original loop from the original seed.
    No already computed approximate carry occurs in its input list. *)
Theorem actual_lazy_original_memory_recomputation_exact : forall source_fuel repeated_fuel iw
    source_body repeated_body lower upper step initial source_memory repeated_memory accumulator source_final
    stored yes values final,
  paired_original_memory_body source_body repeated_body source_memory repeated_memory ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    lower upper step [initial] source_memory=Returned ([accumulator],source_final) ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  eval_runtime_if iw [FloatingType Binary16] (guarded_dot_flag_value false) yes
    (fun state=>half_dot_complete_original_output iw
      (run_runtime_for repeated_fuel iw [FloatingType Binary32] repeated_body
        lower upper step [initial] state)) repeated_memory=Returned (values,final) ->
  values=[stored] /\final=repeated_memory /\source_final=source_memory.
Proof.
  intros source_fuel repeated_fuel iw source_body repeated_body lower upper step initial
    source_memory repeated_memory accumulator source_final stored yes values final Pair Source Truncate Branch.
  rewrite guarded_half_choice_false in Branch.
  pose proof (checked_single_half_output_original _ _ _ _ Branch) as Output.
  destruct (half_dot_complete_original_output_returned _ _ _ _ Output) as
    (repeated&repeated_stored&Run&RepeatedTruncate&Values).
  destruct (paired_runtime_original_memory_recomputation source_fuel repeated_fuel iw
    source_body repeated_body lower upper step initial source_memory repeated_memory [accumulator] source_final
    [repeated] final Pair Source Run) as [Results [SourceMemory RepeatedMemory]].
  inversion Results;subst repeated.
  assert (stored=repeated_stored) by congruence;subst repeated_stored.
  repeat split;assumption.
Qed.

(** This stronger pair witness retains the executable original observer,
    so original recipe operands are determined by actual source execution. *)
Definition observed_half_dot_memory_body iw tail (source_body candidate_body:runtime_loop_body)
    (observed:Z->list runtime_binding->byte_memory->execution_outcome half_dot_source_observation)
    (source_memory candidate_memory:byte_memory) :=
  forall index source_seed half_seed valid source_result source_final candidate_values candidate_final,
    source_body index [source_seed] source_memory=Returned ([source_result],source_final) ->
    candidate_body index [FloatingBinding (FloatBits Binary16 half_seed);
      guarded_dot_flag_binding valid] candidate_memory=Returned (candidate_values,candidate_final) ->
    exists left right half_result next_valid,
      source_final=source_memory /\candidate_final=candidate_memory /\
      candidate_values=[half_result;guarded_dot_flag_binding next_valid] /\
      half_dot_scalar_trace iw tail (FloatingBinding (FloatBits Binary16 left))
        (FloatingBinding (FloatBits Binary16 right)) source_seed source_result /\
      guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 half_seed)) valid
        (FloatingBinding (FloatBits Binary16 left))
        (FloatingBinding (FloatBits Binary16 right)) half_result next_valid /\
      observed index [source_seed] source_memory=Returned
        ((FloatingBinding (FloatBits Binary16 left),FloatingBinding (FloatBits Binary16 right)),
          ([source_result],source_memory)).

Theorem canonical_half_dot_observed_memory_body_pair : forall body carry_id form ids fuel iw cfg context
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
    canonical_half_dot_memory_local_facts fuel iw cfg context form ids original candidate source_memory candidate_memory) ->
  observed_half_dot_memory_body iw (half_dot_suffix form)
    (half_dot_source_loop_body fuel iw cfg context source_parent induction carry_id body)
    (guarded_half_dot_loop_body fuel iw cfg context candidate_parent induction form ids)
    (observe_half_dot_source_loop_body form fuel iw cfg context source_parent induction carry_id)
    source_memory candidate_memory.
Proof.
  intros body carry_id form ids fuel iw cfg context source_parent candidate_parent induction source_memory candidate_memory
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
  destruct (original_guarded_half_dot_memory_body_coupling body carry_id form ids fuel iw cfg context
    original candidate source_memory candidate_memory source_seed half_seed valid [source_result] source_final
    candidate_values candidate_final Described Checked Agree Fresh Headers Reads Raw SourceSeed
    HalfSeed Valid Negative Positive Source Candidate) as
    (left&right&source_next&half_result&next_valid&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Observation).
  inversion SourceValues;subst source_next.
  exists left,right,half_result,next_valid;repeat split;try assumption.
  unfold observe_half_dot_source_loop_body;rewrite SourceBind;cbn [bind_execution];exact Observation.
Qed.

Theorem paired_runtime_observed_half_dot_memory_loops : forall source_fuel candidate_fuel iw tail
    source_body candidate_body observed lower upper source_seed half_seed valid source_memory candidate_memory
    source_values source_final candidate_values candidate_final,
  observed_half_dot_memory_body iw tail source_body candidate_body observed source_memory candidate_memory ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    lower upper 1 [source_seed] source_memory=Returned (source_values,source_final) ->
  run_runtime_for candidate_fuel iw [FloatingType Binary16;ScalarType (Integer W1)]
    candidate_body lower upper 1
    [FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid] candidate_memory=
      Returned (candidate_values,candidate_final) ->
  exists samples source_result half_result result_valid,
    source_values=[source_result] /\source_final=source_memory /\
    candidate_values=[half_result;guarded_dot_flag_binding result_valid] /\candidate_final=candidate_memory /\
    half_dot_fold_trace iw tail source_seed samples source_result /\
    guarded_half_dot_fold_trace iw (FloatingBinding (FloatBits Binary16 half_seed))
      valid samples half_result result_valid /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat (upper-lower)) /\
    collect_ordered_half_dot_source source_fuel iw observed lower upper source_seed source_memory=
      Returned (samples,(source_result,source_memory)).
Proof.
  induction source_fuel as [|source_fuel IH];intros candidate_fuel iw tail
    source_body candidate_body observed lower upper source_seed half_seed valid source_memory candidate_memory
    source_values source_final candidate_values candidate_final Pair Source Candidate;
    unfold run_runtime_for in Source,Candidate;cbn [run_typed_for] in Source;
    destruct (lower<?upper) eqn:Active.
  - discriminate.
  - destruct candidate_fuel;cbn [run_typed_for] in Candidate;rewrite Active in Candidate;
      inversion Source;inversion Candidate;subst;
      exists [],source_seed,(FloatingBinding (FloatBits Binary16 half_seed)),valid;
      repeat split;try reflexivity;try constructor.
    all:try (apply Z.ltb_ge in Active;rewrite (half_dot_inactive_count lower upper Active);reflexivity).
    all:cbn [collect_ordered_half_dot_source];rewrite Active;reflexivity.
  - destruct candidate_fuel as [|candidate_fuel];cbn [run_typed_for] in Candidate;
      rewrite Active in Candidate;[discriminate|].
    destruct (signed_index_rangeb iw (lower+1)) eqn:Range;[|discriminate].
    destruct (check_typed_region_result (runtime_arguments_check iw [FloatingType Binary32])
      (source_body lower [source_seed] source_memory))
      as [[source_carried source_state]|reason| |reason|reason] eqn:SourceIteration;
      cbn [bind_execution] in Source;try discriminate.
    pose proof (check_runtime_region_result_typed _ _ _ _ _ SourceIteration) as SourceTyped.
    destruct (checked_fp32_single_result _ _ _ _ SourceIteration) as
      [source_next [SourceCarried SourceReturned]];subst source_carried.
    destruct (check_typed_region_result
      (runtime_arguments_check iw [FloatingType Binary16;ScalarType (Integer W1)])
      (candidate_body lower [FloatingBinding (FloatBits Binary16 half_seed);
        guarded_dot_flag_binding valid] candidate_memory))
      as [[candidate_carried candidate_state]|reason| |reason|reason] eqn:CandidateIteration;
      cbn [bind_execution] in Candidate;try discriminate.
    pose proof (checked_guarded_result_original _ _ _ _ CandidateIteration) as CandidateReturned.
    destruct (Pair _ _ _ _ _ _ _ _ SourceReturned CandidateReturned) as
      (left&right&half_next&next_valid&SourceMemory&CandidateMemory&CandidateCarried&SourceStep&CandidateStep&Observation).
    subst source_state candidate_state candidate_carried.
    destruct (guarded_half_dot_step_raw_result _ _ _ _ _ _ _ CandidateStep) as [raw HalfNext];subst half_next.
    destruct (IH candidate_fuel iw tail source_body candidate_body observed (lower+1) upper
      source_next raw next_valid source_memory candidate_memory source_values source_final candidate_values candidate_final
      Pair Source Candidate) as
      (samples&source_result&half_result&result_valid&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Indices&Collected).
    exists ((lower,(FloatingBinding (FloatBits Binary16 left),
      FloatingBinding (FloatBits Binary16 right)))::samples),source_result,half_result,result_valid.
    repeat split;try assumption;try (econstructor;eassumption).
    + apply Z.ltb_lt in Active;rewrite (half_dot_active_count lower upper Active).
      cbn [map half_dot_iteration_indices];rewrite Indices;reflexivity.
    + cbn [collect_ordered_half_dot_source];rewrite Active,Range,Observation.
      cbn [bind_execution];rewrite SourceTyped,Collected;reflexivity.
  - destruct candidate_fuel;cbn [run_typed_for] in Candidate;rewrite Active in Candidate;
      inversion Source;inversion Candidate;subst;
      exists [],source_seed,(FloatingBinding (FloatBits Binary16 half_seed)),valid;
      repeat split;try reflexivity;try constructor.
    all:try (apply Z.ltb_ge in Active;rewrite (half_dot_inactive_count lower upper Active);reflexivity).
    all:cbn [collect_ordered_half_dot_source];rewrite Active;reflexivity.
Qed.

(** One shared memory is the special case of two equal memories. *)
Theorem original_guarded_half_dot_body_coupling :
  forall body carry_id form ids fuel iw cfg context original candidate memory
    source_seed half_seed valid source_values source_final candidate_values candidate_final,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  environments_agree_on
    (readonly_prefix_required_ids (half_dot_prefix form)
      [half_dot_left (half_dot_suffix form);half_dot_right (half_dot_suffix form)])
    original candidate ->
  prefix_results_fresh (half_dot_prefix form) candidate ->
  original_half_prefix_raw fuel iw cfg context form original memory ->
  original carry_id=Some source_seed ->
  candidate (half_dot_carry (half_dot_suffix form))=
    Some (FloatingBinding (FloatBits Binary16 half_seed)) ->
  candidate (guarded_dot_valid_carry ids)=Some (guarded_dot_flag_binding valid) ->
  candidate (guarded_dot_negative_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits)) ->
  candidate (guarded_dot_positive_constant ids)=
    Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    body original memory=Returned (source_values,source_final) ->
  eval_region_in_context fuel iw cfg context YieldExit
    [FloatingType Binary16;ScalarType (Integer W1)]
    (guarded_half_dot_form_region form ids) candidate memory=
      Returned (candidate_values,candidate_final) ->
  exists left right source_result half_result next_valid,
    source_values=[source_result] /\ source_final=memory /\
    candidate_values=[half_result;guarded_dot_flag_binding next_valid] /\
    candidate_final=memory /\
    half_dot_scalar_trace iw (half_dot_suffix form)
      (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) source_seed source_result /\
    guarded_half_dot_step_trace iw (FloatingBinding (FloatBits Binary16 half_seed)) valid
      (FloatingBinding (FloatBits Binary16 left))
      (FloatingBinding (FloatBits Binary16 right)) half_result next_valid.
Proof.
 intros body carry_id form ids fuel iw cfg context original candidate memory source_seed half_seed valid
 source_values source_final candidate_values candidate_final.
 intros.
 destruct(original_guarded_half_dot_memory_body_coupling body carry_id form ids fuel iw cfg context original candidate memory memory
 source_seed half_seed valid source_values source_final candidate_values candidate_final)
 as(left&right&source_result&half_result&next_valid&Values&SourceFinal&Candidates&CandidateFinal&Scalar&Step&_);
 try eassumption;try first[intros ?;reflexivity|apply prefix_load_memory_agreement_refl].
 exists left,right,source_result,half_result,next_valid;repeat split;assumption.
Qed.
Theorem paired_runtime_half_dot_loops : forall source_fuel candidate_fuel iw tail
    source_body candidate_body iv upper step source_seed half_seed valid memory
    source_values source_final candidate_values candidate_final,
  paired_half_dot_body iw tail source_body candidate_body memory ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    iv upper step [source_seed] memory=Returned (source_values,source_final) ->
  run_runtime_for candidate_fuel iw [FloatingType Binary16;ScalarType (Integer W1)]
    candidate_body iv upper step
    [FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid] memory=
      Returned (candidate_values,candidate_final) ->
  exists samples source_result half_result result_valid,
    source_values=[source_result] /\ source_final=memory /\
    candidate_values=[half_result;guarded_dot_flag_binding result_valid] /\
    candidate_final=memory /\
    half_dot_fold_trace iw tail source_seed samples source_result /\
    guarded_half_dot_fold_trace iw (FloatingBinding (FloatBits Binary16 half_seed))
      valid samples half_result result_valid /\
    (step=1 ->map fst samples=half_dot_iteration_indices iv (Z.to_nat (upper-iv))).
Proof.
 intros;eapply paired_runtime_half_dot_memory_loops;try eassumption;try first[intros ?;reflexivity|apply prefix_load_memory_agreement_refl].
Qed.
Theorem canonical_half_dot_body_pair : forall body carry_id form ids fuel iw cfg context
    source_parent candidate_parent induction memory,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  (forall index source_seed half_seed valid original candidate,
    bind_runtime_values source_parent [induction;carry_id]
      [ScalarBinding (make_bits iw Index index);source_seed]=Returned original ->
    bind_runtime_values candidate_parent
      [induction;half_dot_carry (half_dot_suffix form);guarded_dot_valid_carry ids]
      [ScalarBinding (make_bits iw Index index);
       FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]=Returned candidate ->
    canonical_half_dot_local_facts fuel iw cfg context form ids original candidate memory) ->
  paired_half_dot_body iw (half_dot_suffix form)
    (half_dot_source_loop_body fuel iw cfg context source_parent induction carry_id body)
    (guarded_half_dot_loop_body fuel iw cfg context candidate_parent induction form ids) memory.
Proof.
 intros body carry_id form ids fuel iw cfg context source_parent candidate_parent induction memory Described Checked Facts.
 apply canonical_half_dot_memory_body_pair;[exact Described|exact Checked|].
 intros index source_seed half_seed valid original candidate Source Candidate.
 split;[exact(Facts index source_seed half_seed valid original candidate Source Candidate)|split;first[intros ?;reflexivity|apply prefix_load_memory_agreement_refl]].
Qed.
Theorem original_half_dot_recompute_body_coupling :
  forall body carry_id form fuel iw cfg context original repeated memory initial
    source_values source_final repeated_values repeated_final,
  describe_half_dot_body carry_id body=Some form ->
  readonly_prefix_checkb (half_dot_prefix form)=true ->
  environments_agree_on
    (readonly_prefix_required_ids (half_dot_prefix form)
      [half_dot_left (half_dot_suffix form);half_dot_right (half_dot_suffix form)])
    original repeated ->
  prefix_results_fresh (half_dot_prefix form) repeated ->
  original carry_id=Some initial ->repeated carry_id=Some initial ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    body original memory=Returned (source_values,source_final) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    body repeated memory=Returned (repeated_values,repeated_final) ->
  source_values=repeated_values /\source_final=memory /\repeated_final=memory.
Proof.
 intros;eapply original_half_dot_memory_recompute_body_coupling;try eassumption;try first[intros ?;reflexivity|apply prefix_load_memory_agreement_refl].
Qed.
Theorem paired_runtime_original_recomputation : forall source_fuel repeated_fuel iw
    source_body repeated_body iv upper step initial memory source_values source_final
    repeated_values repeated_final,
  paired_original_body source_body repeated_body memory ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    iv upper step [initial] memory=Returned (source_values,source_final) ->
  run_runtime_for repeated_fuel iw [FloatingType Binary32] repeated_body
    iv upper step [initial] memory=Returned (repeated_values,repeated_final) ->
  source_values=repeated_values /\source_final=memory /\repeated_final=memory.
Proof.
 intros;eapply paired_runtime_original_memory_recomputation;try eassumption;try first[intros ?;reflexivity|apply prefix_load_memory_agreement_refl].
Qed.
Theorem canonical_original_recompute_body_pair : forall body carry_id form fuel iw cfg context
    source_parent repeated_parent induction memory,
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
      original repeated /\prefix_results_fresh (half_dot_prefix form) repeated) ->
  paired_original_body
    (half_dot_source_loop_body fuel iw cfg context source_parent induction carry_id body)
    (half_dot_source_loop_body fuel iw cfg context repeated_parent induction carry_id body) memory.
Proof.
 intros body carry_id form fuel iw cfg context source_parent repeated_parent induction memory Described Checked Facts.
 apply canonical_original_memory_recompute_body_pair with(form:=form);[exact Described|exact Checked|].
 intros index seed original repeated Source Repeated.
 destruct(Facts index seed original repeated Source Repeated)as[Agree Fresh].
 split;[exact Agree|split;[exact Fresh|split;first[intros ?;reflexivity|apply prefix_load_memory_agreement_refl]]].
Qed.
Theorem actual_lazy_original_recomputation_exact : forall source_fuel repeated_fuel iw
    source_body repeated_body lower upper step initial memory accumulator source_final
    stored yes values final,
  paired_original_body source_body repeated_body memory ->
  run_runtime_for source_fuel iw [FloatingType Binary32] source_body
    lower upper step [initial] memory=Returned ([accumulator],source_final) ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  eval_runtime_if iw [FloatingType Binary16] (guarded_dot_flag_value false) yes
    (fun state=>half_dot_complete_original_output iw
      (run_runtime_for repeated_fuel iw [FloatingType Binary32] repeated_body
        lower upper step [initial] state)) memory=Returned (values,final) ->
  values=[stored] /\final=memory /\source_final=memory.
Proof.
 intros;eapply actual_lazy_original_memory_recomputation_exact;try eassumption;try first[intros ?;reflexivity|apply prefix_load_memory_agreement_refl].
Qed.
