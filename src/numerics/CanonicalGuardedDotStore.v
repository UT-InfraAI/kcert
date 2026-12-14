(** Concrete canonical guarded-dot instantiation of the internal store law.
    Original operand samples and budget are derived from actual executions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR
 FloatingMemoryTotality ExecutionOutcome FloatingOps FloatingCompute FloatingNumericalBudget FloatingResult.
From Kcert.Spec.machine Require Import ByteMemory Memref TypedStorage TypedMemref LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles.
From Kcert.Domains.halfdot Require Import GuardedHalfDotConstructorCoupling.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace halfdot.HalfDotNumericalTrace halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop.
From Kcert.Numerics.output Require Import GuardedHalfDotOutputNumerics.
Import ListNotations.
Open Scope Z_scope.

Lemma actual_floating_stored_raw:forall iw cfg context memory format view args value final,
 eval_runtime_memref_store iw cfg context memory(FloatingMemrefBinding format view)args value=Returned final ->
 exists raw,value=FloatingBinding(FloatBits format raw) /\floating_raw_valid format raw.
Proof.
 intros iw cfg context memory format view args value final Store.
 destruct(traced_runtime_store_exists _ _ _ _ _ _ _ _ Store)as[event Recorded].
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Recorded)as[layout[container[Layout[Converted Write]]]].
 destruct value as[scalar|descriptor|floating|actual descriptor];cbn[runtime_store_value]in Converted;try discriminate.
 destruct floating as[actual raw|actual];[|discriminate].
 cbn[runtime_store_value]in Converted.
 destruct(floating_format_eqb actual format &&floating_raw_validb actual raw)eqn:Guard;[|discriminate].
 apply Bool.andb_true_iff in Guard as[Format Valid];apply floating_format_eqb_spec in Format;subst actual.
 exists raw;split;[reflexivity|apply floating_raw_validb_spec;exact Valid].
Qed.

Theorem actual_same_or_budgeted_output_store:forall iw cfg source_context candidate_context format slot budget source candidate source_final candidate_final
 source_view candidate_view source_args candidate_args original selected,
 typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=source_view|}->
 typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=candidate_view|}->
 output_format slot=format ->view_allocation source_view=output_allocation slot ->view_allocation candidate_view=output_allocation slot ->
 resolve_memref_access iw source_view source_args=Returned(output_offset slot)->
 resolve_memref_access iw candidate_view candidate_args=Returned(output_offset slot)->
 eval_runtime_memref_store iw cfg source_context source(FloatingMemrefBinding format source_view)source_args original=Returned source_final ->
 eval_runtime_memref_store iw cfg candidate_context candidate(FloatingMemrefBinding format candidate_view)candidate_args selected=Returned candidate_final ->
 0<=budget slot ->
 (selected=original \/exists reference actual,
   original=FloatingBinding(FloatBits format reference) /\selected=FloatingBinding(FloatBits format actual) /\
   floating_budget_equiv format(budget slot)reference actual)->
 actual_paired_floating_store iw cfg source_context candidate_context format slot budget source candidate source_final candidate_final.
Proof.
 intros iw cfg source_context candidate_context format slot budget source candidate source_final candidate_final source_view candidate_view
 source_args candidate_args original selected SourceView CandidateView Format SourceId CandidateId SourceResolve CandidateResolve SourceStore CandidateStore
 Nonnegative[Exact|[reference[actual[Original[Selected Bound]]]]].
 - subst selected;destruct(actual_floating_stored_raw _ _ _ _ _ _ _ _ _ SourceStore)as[raw[Original Valid]].
   subst original;exists source_view,candidate_view,source_args,candidate_args,raw,raw.
   split;[exact SourceView|]. split;[exact CandidateView|]. split;[exact Format|]. split;[exact SourceId|]. split;[exact CandidateId|].
   split;[exact SourceResolve|]. split;[exact CandidateResolve|]. split;[exact SourceStore|]. split;[exact CandidateStore|].
   apply floating_budget_exact;[exact Nonnegative|apply floating_result_equiv_refl;exact Valid].
 - subst original selected;exists source_view,candidate_view,source_args,candidate_args,reference,actual.
   split;[exact SourceView|]. split;[exact CandidateView|]. split;[exact Format|]. split;[exact SourceId|]. split;[exact CandidateId|].
   split;[exact SourceResolve|]. split;[exact CandidateResolve|]. split;[exact SourceStore|]. split;[exact CandidateStore|exact Bound].
Qed.

Definition original_half_dot_local_budget form fuel iw cfg context parent induction carry upper memory:=
 match produce_original_half_dot_operand_context form fuel iw cfg context parent induction carry 0 upper memory with
 | Returned(count,Some norm,true)=>dot_output_budget DotFP16 count(Z.max 0 norm)
 | _=>0 end.
Lemma original_half_dot_local_budget_nonnegative:forall form fuel iw cfg context parent induction carry upper memory,
 0<=original_half_dot_local_budget form fuel iw cfg context parent induction carry upper memory.
Proof.
 intros;unfold original_half_dot_local_budget.
 destruct(produce_original_half_dot_operand_context _ _ _ _ _ _ _ _ _ _ _)as[[[count norm]finite]|reason| |reason|reason];try lia.
 destruct norm as[norm|];[destruct finite|];try lia.
 apply dot_output_budget_nonnegative;lia.
Qed.
