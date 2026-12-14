(** Actual half-dot arithmetic and actual stores yield processed-output memory
    correctness. The norm/budget identity is supplied by the immutable original
    source context, independently of candidate execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory FloatingOps FloatingCompute
  ExecutionOutcome FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemref.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation NumericalProfiles.
From Kcert.Spec.numerics Require Import HalfDotScalar.
From Kcert.Analyses Require Import halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
From Kcert.Analyses Require Import memory.NumericalOutputStore.
Import ListNotations.
Open Scope Z_scope.

Theorem actual_guarded_half_dot_store_extend : forall iw cfg source_context candidate_context slots budget left right tail initial samples
    accumulator stored candidate terms source_view candidate_view source_args candidate_args
    source_final candidate_final offset id,
  eval_floating iw (FloatConstant Binary32 0) []=Returned initial ->
  half_dot_fold_trace iw tail initial samples accumulator ->
  guarded_half_dot_fold_trace iw guarded_dot_half_zero true samples candidate true ->
  (List.length samples<=256)%nat ->
  eval_floating iw (FloatTruncate NearestEven) [accumulator]=Returned stored ->
  half_dot_terms half_binding_units samples=Some terms ->
  dot_output_budget DotFP16 (List.length samples) (half_dot_term_norm terms)<=
    budget {|output_format:=Binary16;output_allocation:=id;output_offset:=offset|} ->
  budgeted_memory_observation (config_byte_order cfg) slots budget left right ->
  floating_observation_defined (config_byte_order cfg) slots left ->
  typed_view_valid {|typed_view_kind:=FloatingStorage Binary16;typed_view_layout:=source_view|} ->
  typed_view_valid {|typed_view_kind:=FloatingStorage Binary16;typed_view_layout:=candidate_view|} ->
  view_allocation source_view=id ->view_allocation candidate_view=id ->
  resolve_memref_access iw source_view source_args=Returned offset ->
  resolve_memref_access iw candidate_view candidate_args=Returned offset ->
  eval_runtime_memref_store iw cfg source_context left (FloatingMemrefBinding Binary16 source_view) source_args stored=
    Returned source_final ->
  eval_runtime_memref_store iw cfg candidate_context right (FloatingMemrefBinding Binary16 candidate_view) candidate_args candidate=
    Returned candidate_final ->
  (forall slot,In slot slots ->floating_slot_disjoint
    {|output_format:=Binary16;output_allocation:=id;output_offset:=offset|} slot) ->
  budgeted_memory_observation (config_byte_order cfg)
    ({|output_format:=Binary16;output_allocation:=id;output_offset:=offset|}::slots) budget source_final candidate_final /\
  floating_observation_defined (config_byte_order cfg)
    ({|output_format:=Binary16;output_allocation:=id;output_offset:=offset|}::slots) source_final.
Proof.
  intros iw cfg source_context candidate_context slots budget left right tail initial samples accumulator stored candidate terms
    source_view candidate_view source_args candidate_args source_final candidate_final offset id
    Zero SourceTrace CandidateTrace Count Truncate Terms Policy Prior Defined SourceView CandidateView
    SourceId CandidateId SourceResolve CandidateResolve SourceStore CandidateStore Disjoint.
  destruct (guarded_half_dot_complete_stored_output _ _ _ _ _ _ _ Zero SourceTrace CandidateTrace Count Truncate)
    as [actual_terms [reference [actual [source_units [candidate_units
      [ActualTerms [_ [Stored [Candidate [_ [_ [_ [_ Bound]]]]]]]]]]]]].
  rewrite Terms in ActualTerms;inversion ActualTerms;subst actual_terms.
  rewrite Stored in SourceStore;rewrite Candidate in CandidateStore.
  eapply actual_floating_store_extend with (iw:=iw) (source_context:=source_context) (candidate_context:=candidate_context)
    (source_view:=source_view) (candidate_view:=candidate_view)
    (source_args:=source_args) (candidate_args:=candidate_args)
    (reference:=reference) (actual:=actual) (offset:=offset) (id:=id);try eassumption.
  eapply floating_budget_monotone;[exact Policy|exact Bound].
Qed.
