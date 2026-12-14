(** Actual original and guarded fold executions establish complete scalar
    stored-output correctness. Same original ordered samples are required. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Strings.String.
From Kcert.Spec.ir Require Import Scalar Structured StructuredIR RuntimeBinding
  RuntimeTypes RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute
  FloatingConversions FloatingResult FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FloatingUnits HalfDotScalar.
From Kcert.Analyses.numerics Require Import HalfDotSourceTrace.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace halfdot.GuardedHalfDotBounds.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
Import ListNotations.
Open Scope Z_scope.

(** The direct half carry is already stored-format data. The DotFP16 profile
    conservatively includes an additional endpoint rounding allowance. *)
Theorem guarded_half_dot_actual_stored_output : forall iw tail initial samples accumulator stored candidate,
  half_dot_fold_trace iw tail initial samples accumulator ->
  float_binding_product_units initial=Some 0 ->
  guarded_half_dot_fold_trace iw guarded_dot_half_zero true samples candidate true ->
  (0<List.length samples<=256)%nat ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  exists terms reference actual source_units candidate_units,
    half_dot_terms half_binding_units samples=Some terms /\
    List.length terms=List.length samples /\
    stored=FloatingBinding (FloatBits Binary16 reference) /\
    candidate=FloatingBinding (FloatBits Binary16 actual) /\
    floating_finite_units Binary16 reference=Some source_units /\
    floating_finite_units Binary16 actual=Some candidate_units /\
    Z.abs(16777216*source_units-half_dot_term_sum terms)<=
      dot_stored_budget DotFP32 (List.length samples) (half_dot_term_norm terms) /\
    Z.abs(16777216*candidate_units-half_dot_term_sum terms)<=
      dot_accumulation_budget DotFP16 (List.length samples) (half_dot_term_norm terms) /\
    floating_budget_equiv Binary16
      (dot_output_budget DotFP16 (List.length samples) (half_dot_term_norm terms)) reference actual.
Proof.
  intros iw tail initial samples accumulator stored candidate Source Initial Candidate [Positive Count] Store.
  destruct (guarded_half_dot_fold_numerical_trace _ _ _ Candidate Count) as
    [terms [candidate_units [Terms [Length [CandidateUnits [Bounded [_ CandidateError]]]]]]].
  assert (TermCount:(List.length terms<=small_half_dot_count_limit)%nat).
  { rewrite Length;exact Count. }
  destruct (small_half_dot_terms_headroom terms TermCount Bounded) as [_ [SourceGuard OutputGuard]].
  destruct (half_dot_actual_fold_stored_budget _ _ _ _ _ _ _ Source Terms Initial SourceGuard OutputGuard Store)
    as [source_units [SourceUnits SourceError]].
  destruct (half_binding_units_invert _ _ SourceUnits) as [reference [Stored ReferenceUnits]].
  destruct (half_binding_units_invert _ _ CandidateUnits) as [actual [Actual ActualUnits]].
  exists terms,reference,actual,source_units,candidate_units.
  split;[exact Terms|];split;[exact Length|];split;[exact Stored|];split;[exact Actual|];
    split;[exact ReferenceUnits|];split;[exact ActualUnits|];split;[exact SourceError|];
    split;[exact CandidateError|].
  exact (direct_half_candidate_endpoint_budget (List.length samples) (half_dot_term_norm terms)
    (half_dot_term_sum terms) reference actual source_units candidate_units Positive
    (half_dot_term_norm_nonnegative terms) (finite_units_valid _ _ _ ReferenceUnits)
    (finite_units_valid _ _ _ ActualUnits) ReferenceUnits ActualUnits SourceError CandidateError).
Qed.

(** These witnesses retain the checked source instruction order. Distinct
    result IDs are established by actual successful SSA execution. *)
Lemma half_dot_binding_pair_deterministic : forall ids first second lhs rhs args args',
  first<>second ->half_dot_binding_pair ids first second lhs rhs args ->
  half_dot_binding_pair ids first second lhs rhs args' ->args=args'.
Proof.
  intros ids first second lhs rhs args args' Different [[Ids Args]|[Ids Args]] [[Ids' Args']|[Ids' Args']];
    try congruence;subst ids;inversion Ids';congruence.
Qed.

Lemma half_dot_scalar_trace_deterministic : forall iw tail lhs rhs initial result result',
  half_dot_left_extended tail<>half_dot_right_extended tail ->
  half_dot_carry tail<>half_dot_product tail ->
  half_dot_scalar_trace iw tail lhs rhs initial result ->
  half_dot_scalar_trace iw tail lhs rhs initial result' ->result=result'.
Proof.
  intros iw tail lhs rhs initial result result' Extended Carry
    (el&er&product&multiply_args&add_args&L&R&Pair&P&AddPair&Add)
    (el'&er'&product'&multiply_args'&add_args'&L'&R'&Pair'&P'&AddPair'&Add').
  assert (el=el') by congruence;assert (er=er') by congruence;subst el' er'.
  assert (multiply_args=multiply_args') by
    (exact (half_dot_binding_pair_deterministic _ _ _ _ _ _ _ Extended Pair Pair')).
  subst multiply_args';assert (product=product') by congruence;subst product'.
  assert (add_args=add_args') by
    (exact (half_dot_binding_pair_deterministic _ _ _ _ _ _ _ Carry AddPair AddPair')).
  subst add_args';congruence.
Qed.

Theorem half_dot_fold_trace_deterministic : forall iw tail initial samples result result',
  half_dot_left_extended tail<>half_dot_right_extended tail ->
  half_dot_carry tail<>half_dot_product tail ->
  half_dot_fold_trace iw tail initial samples result ->
  half_dot_fold_trace iw tail initial samples result' ->result=result'.
Proof.
  intros iw tail initial samples result result' Extended Carry Trace;revert result'.
  induction Trace;intros other Other.
  - inversion Other;reflexivity.
  - inversion Other;subst.
    assert (next=next0) by (eapply half_dot_scalar_trace_deterministic;eassumption).
    subst next0;apply IHTrace;assumption.
Qed.

Lemma consecutive_fresh_results_distinct : forall env first first_value local second second_value next,
  bind_fresh env first first_value=Returned local ->
  bind_fresh local second second_value=Returned next ->first<>second.
Proof.
  intros env first first_value local second second_value next First Second Same;subst second.
  pose proof (bind_fresh_lookup _ _ _ _ First) as Lookup.
  unfold bind_fresh in Second;rewrite Lookup in Second;discriminate.
Qed.

Lemma half_dot_sequence_extension_ids_distinct : forall iw tail env final,
  floating_ssa_sequence iw (half_dot_tail_instructions tail) env final ->
  half_dot_left_extended tail<>half_dot_right_extended tail.
Proof.
  intros iw tail env final Trace.
  unfold half_dot_tail_instructions in Trace.
  inversion Trace as [|result operation operands following start local ending args value Lookup Compute Bind Following];subst.
  inversion Following as [|result' operation' operands' following' start' local' ending' args' value' Lookup' Compute' Bind' Rest];subst.
  exact (consecutive_fresh_results_distinct _ _ _ _ _ _ _ Bind Bind').
Qed.

Lemma checked_half_dot_carry_product_distinct : forall tail,
  half_dot_tail_check tail=true ->half_dot_carry tail<>half_dot_product tail.
Proof.
  intros tail Check;unfold half_dot_tail_check in Check.
  apply Bool.andb_true_iff in Check as [_ Separation].
  intros Equal.
  eapply (half_dot_separated tail (half_dot_product tail) (half_dot_carry tail) Separation);
    [cbn;auto|cbn;auto|symmetry;exact Equal].
Qed.

(** Full original recomputation always starts with the original source seed.
    The speculative half carry does not enter this callback. *)
Definition half_dot_complete_original_output iw source_run : execution_outcome (list runtime_binding*byte_memory) :=
  bind_execution source_run (fun result=>match result with
    | ([accumulator],memory)=>bind_execution
        (eval_floating iw (FloatTruncate NearestEven) [accumulator])
        (fun stored=>Returned ([stored],memory))
    | _=>Unsupported "original half-dot result arity"%string end).

Lemma half_dot_complete_original_output_returned : forall iw source_run values final,
  half_dot_complete_original_output iw source_run=Returned (values,final) ->
  exists accumulator stored,source_run=Returned ([accumulator],final) /\
    eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored /\values=[stored].
Proof.
  intros iw source_run values final Execute;unfold half_dot_complete_original_output in Execute.
  destruct source_run as [[carried memory]|reason| |reason|reason];cbn [bind_execution] in Execute;try discriminate.
  destruct carried as [|accumulator [|extra following]];cbn [bind_execution] in Execute;try discriminate.
  destruct (eval_floating iw (FloatTruncate NearestEven) [accumulator]) as [stored|reason| |reason|reason]
    eqn:Store;cbn [bind_execution] in Execute;try discriminate.
  inversion Execute;subst;exists accumulator,stored;repeat split;try reflexivity;exact Store.
Qed.

Lemma checked_single_half_output_original : forall iw outcome values final,
  check_runtime_region_result iw [FloatingType Binary16] outcome=Returned (values,final) ->
  outcome=Returned (values,final).
Proof.
  intros iw outcome values final Execute.
  destruct outcome as [[carried memory]|reason| |reason|reason];
    unfold check_runtime_region_result,check_typed_region_result in Execute;cbn [bind_execution] in Execute;try discriminate.
  destruct (runtime_arguments_check iw [FloatingType Binary16] carried);[|discriminate].
  inversion Execute;reflexivity.
Qed.

Theorem guarded_half_dot_lazy_fallback_exact : forall iw tail initial samples accumulator stored
    source_run yes memory values final,
  half_dot_left_extended tail<>half_dot_right_extended tail ->
  half_dot_carry tail<>half_dot_product tail ->
  half_dot_fold_trace iw tail initial samples accumulator ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  (forall repeated state,source_run memory=Returned ([repeated],state) ->
    half_dot_fold_trace iw tail initial samples repeated) ->
  eval_runtime_if iw [FloatingType Binary16] (Bits (Integer W1) 0) yes
    (fun state=>half_dot_complete_original_output iw (source_run state)) memory=Returned (values,final) ->
  values=[stored].
Proof.
  intros iw tail initial samples accumulator stored source_run yes memory values final
    Extended Carry Source Store Recompute Branch.
  unfold eval_runtime_if in Branch;rewrite eval_typed_if_false in Branch.
  pose proof (checked_single_half_output_original _ _ _ _ Branch) as Output.
  destruct (half_dot_complete_original_output_returned _ _ _ _ Output)
    as [repeated [repeated_stored [Run [RepeatStore Values]]]].
  assert (accumulator=repeated).
  { eapply half_dot_fold_trace_deterministic;
      [exact Extended|exact Carry|exact Source|exact (Recompute repeated final Run)]. }
  subst repeated;assert (stored=repeated_stored) by congruence;subst repeated_stored;exact Values.
Qed.

Theorem guarded_half_dot_lazy_fallback_zero_budget : forall iw tail initial samples accumulator stored
    source_run yes memory values final reference,
  half_dot_left_extended tail<>half_dot_right_extended tail ->
  half_dot_carry tail<>half_dot_product tail ->
  half_dot_fold_trace iw tail initial samples accumulator ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  stored=FloatingBinding (FloatBits Binary16 reference) ->
  (forall repeated state,source_run memory=Returned ([repeated],state) ->
    half_dot_fold_trace iw tail initial samples repeated) ->
  eval_runtime_if iw [FloatingType Binary16] (Bits (Integer W1) 0) yes
    (fun state=>half_dot_complete_original_output iw (source_run state)) memory=Returned (values,final) ->
  values=[FloatingBinding (FloatBits Binary16 reference)] /\
    floating_budget_equiv Binary16 0 reference reference.
Proof.
  intros iw tail initial samples accumulator stored source_run yes memory values final reference
    Extended Carry Source Store Stored Recompute Branch.
  pose proof (guarded_half_dot_lazy_fallback_exact _ _ _ _ _ _ _ _ _ _ _
    Extended Carry Source Store Recompute Branch) as Values.
  rewrite Stored in Values;split;[exact Values|].
  pose proof (eval_floating_return_typed _ _ _ _ Store) as Typed;rewrite Stored in Typed.
  change (floating_raw_validb Binary16 reference=true) in Typed.
  apply floating_budget_exact;[lia|apply floating_result_equiv_refl;apply floating_raw_validb_spec;exact Typed].
Qed.

Theorem guarded_half_dot_empty_output : forall iw tail initial accumulator stored candidate,
  eval_floating iw (FloatConstant Binary32 0) []=Returned initial ->
  half_dot_fold_trace iw tail initial [] accumulator ->
  guarded_half_dot_fold_trace iw guarded_dot_half_zero true [] candidate true ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  stored=candidate /\stored=guarded_dot_half_zero /\
    floating_budget_equiv Binary16 (dot_output_budget DotFP16 0 0) 0 0.
Proof.
  intros iw tail initial accumulator stored candidate Zero Source Candidate Store.
  apply eval_floating_payload_returned in Zero;inversion Zero;subst initial.
  inversion Source;subst accumulator;inversion Candidate;subst candidate.
  destruct iw; (vm_compute in Store;inversion Store;subst stored;split;[reflexivity|];
    split;[reflexivity|];apply floating_budget_exact;
    [cbn;lia|apply floating_result_equiv_refl;apply floating_raw_validb_spec;vm_compute;reflexivity]).
Qed.

(** The public local endpoint includes every source trip count from zero
    through 256. The actual source constant fixes the empty-loop zero bits. *)
Theorem guarded_half_dot_complete_stored_output : forall iw tail initial samples accumulator stored candidate,
  eval_floating iw (FloatConstant Binary32 0) []=Returned initial ->
  half_dot_fold_trace iw tail initial samples accumulator ->
  guarded_half_dot_fold_trace iw guarded_dot_half_zero true samples candidate true ->
  (List.length samples<=256)%nat ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  exists terms reference actual source_units candidate_units,
    half_dot_terms half_binding_units samples=Some terms /\
    List.length terms=List.length samples /\
    stored=FloatingBinding (FloatBits Binary16 reference) /\
    candidate=FloatingBinding (FloatBits Binary16 actual) /\
    floating_finite_units Binary16 reference=Some source_units /\
    floating_finite_units Binary16 actual=Some candidate_units /\
    Z.abs(16777216*source_units-half_dot_term_sum terms)<=
      dot_stored_budget DotFP32 (List.length samples) (half_dot_term_norm terms) /\
    Z.abs(16777216*candidate_units-half_dot_term_sum terms)<=
      dot_accumulation_budget DotFP16 (List.length samples) (half_dot_term_norm terms) /\
    floating_budget_equiv Binary16
      (dot_output_budget DotFP16 (List.length samples) (half_dot_term_norm terms)) reference actual.
Proof.
  intros iw tail initial samples accumulator stored candidate Zero Source Candidate Count Store.
  destruct samples as [|sample following].
  - destruct (guarded_half_dot_empty_output _ _ _ _ _ _ Zero Source Candidate Store)
      as [Equal [Stored Budget]].
    rewrite Stored in Equal;subst stored candidate.
    exists [],0,0,0,0.
    split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];
      split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|];
      split;[change (0<=8388608);lia|];split;[change (0<=0);lia|exact Budget].
  - eapply guarded_half_dot_actual_stored_output;[exact Source|exact (eval_float32_zero_seed _ _ Zero)|
      exact Candidate|split;[cbn;lia|exact Count]|exact Store].
Qed.
