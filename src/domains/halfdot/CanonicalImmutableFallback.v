(** Actual lazy fallback samples are the immutable original source samples.
    The finite transport certificate derives readset and freshness premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryTotality FiniteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace halfdot.HalfDotFoldExecution halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport execution.IterationControl.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import OriginalFallbackExecution.
From Kcert.Domains.halfdot Require Import OriginalFallbackOperandIdentity.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_canonical_fallback_immutable_fold_and_truncation_from_admitted_memory:forall ids original
 (syntax:checked_output_original_loop original(output_original_sum_id ids))iw cfg signature schema values entries parameters facts upper output
 (checked:checked_original_fallback_transport iw facts(output_original_induction _ _ syntax)(output_original_carry _ _ syntax)upper
 (output_original_form _ _ syntax)parameters schema output)
 source_parent candidate_parent admitted_memory source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)admitted_memory facts source_parent->0<=count<scalar_half iw Index->count<=upper->
 environments_agree_on(original_operand_entry_ids(output_original_form _ _ syntax))source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 collect_original_half_dot_operand_prefixes(Z.to_nat count)(output_original_form _ _ syntax)source_fuel iw cfg source_context source_parent
 (output_original_induction _ _ syntax)(output_original_carry _ _ syntax)0 source_memory=Returned source_samples->
 lookup_scalar candidate_parent(output_original_lower _ _ syntax)=Returned(Bits Index 0)->
 lookup_scalar candidate_parent(output_original_upper _ _ syntax)=Returned(Bits Index count)->
 lookup_scalar candidate_parent(output_original_stride _ _ syntax)=Returned(Bits Index 1)->
 lookup_bindings candidate_parent[output_original_seed _ _ syntax]=Returned[FloatingBinding(FloatBits Binary32 0)]->
 eval_region_in_context candidate_fuel iw cfg candidate_context YieldExit[FloatingType Binary16](canonical_output_fallback ids original)candidate_parent candidate_memory=Returned(returned,final)->
 exists sum half,returned=[half] /\final=candidate_memory /\
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ syntax))(FloatingBinding(FloatBits Binary32 0))source_samples sum /\
 eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half.
Proof.
 intros ids original syntax iw cfg signature schema values entries parameters facts upper output checked
 source_parent candidate_parent admitted_memory source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots
 Caller Parameters SourceContext CandidateContext Models Range Upper Agree Output Slots Headers Frame Original Lower Count Stride Seed Run.
 destruct(actual_canonical_fallback_operand_collector_and_truncation ids original syntax iw cfg candidate_context candidate_fuel candidate_parent candidate_memory count
 (FloatingBinding(FloatBits Binary32 0))returned final Range Lower Count Stride Seed Run)
 as(samples&sum&half&operand_fuel&Values&Memory&Fold&Truncate&Collected&Length).
 assert(Samples:samples=source_samples).
 { eapply actual_checked_fallback_collector_identity_from_admitted_memory with(lower:=0)(count:=Z.to_nat count);
   [exact checked|exact Caller|exact Parameters|exact SourceContext|exact CandidateContext|exact Models|lia| |exact Agree|exact Output|exact Slots|exact Headers|exact Frame|exact Original|exact Collected].
   rewrite Z2Nat.id by lia;lia. }
 subst samples;exists sum,half;repeat split;assumption.
Qed.
(** The admission facts may model the source memory or the caller allocation listing. *)
Theorem actual_canonical_fallback_immutable_fold_and_truncation:forall ids original
 (syntax:checked_output_original_loop original(output_original_sum_id ids))iw cfg signature schema values entries parameters facts upper output
 (checked:checked_original_fallback_transport iw facts(output_original_induction _ _ syntax)(output_original_carry _ _ syntax)upper
 (output_original_form _ _ syntax)parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)source_memory facts source_parent->0<=count<scalar_half iw Index->count<=upper->
 environments_agree_on(original_operand_entry_ids(output_original_form _ _ syntax))source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 collect_original_half_dot_operand_prefixes(Z.to_nat count)(output_original_form _ _ syntax)source_fuel iw cfg source_context source_parent
 (output_original_induction _ _ syntax)(output_original_carry _ _ syntax)0 source_memory=Returned source_samples->
 lookup_scalar candidate_parent(output_original_lower _ _ syntax)=Returned(Bits Index 0)->
 lookup_scalar candidate_parent(output_original_upper _ _ syntax)=Returned(Bits Index count)->
 lookup_scalar candidate_parent(output_original_stride _ _ syntax)=Returned(Bits Index 1)->
 lookup_bindings candidate_parent[output_original_seed _ _ syntax]=Returned[FloatingBinding(FloatBits Binary32 0)]->
 eval_region_in_context candidate_fuel iw cfg candidate_context YieldExit[FloatingType Binary16](canonical_output_fallback ids original)candidate_parent candidate_memory=Returned(returned,final)->
 exists sum half,returned=[half] /\final=candidate_memory /\
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ syntax))(FloatingBinding(FloatBits Binary32 0))source_samples sum /\
 eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half.
Proof.
 intros ids original syntax iw cfg signature schema values entries parameters facts upper output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots.
 exact(actual_canonical_fallback_immutable_fold_and_truncation_from_admitted_memory ids original syntax iw cfg signature schema values entries parameters facts upper output checked
 source_parent candidate_parent source_memory source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots).
Qed.
Theorem actual_canonical_fallback_immutable_fold_and_truncation_from_initial_base:forall ids original
 (syntax:checked_output_original_loop original(output_original_sum_id ids))iw cfg signature schema values entries parameters facts upper output
 (checked:checked_original_fallback_transport iw facts(output_original_induction _ _ syntax)(output_original_carry _ _ syntax)upper
 (output_original_form _ _ syntax)parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->0<=count<scalar_half iw Index->count<=upper->
 environments_agree_on(original_operand_entry_ids(output_original_form _ _ syntax))source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries candidate_memory)->
 memory_framing slots source_memory(owned_caller_projection entries candidate_memory)->
 collect_original_half_dot_operand_prefixes(Z.to_nat count)(output_original_form _ _ syntax)source_fuel iw cfg source_context source_parent
 (output_original_induction _ _ syntax)(output_original_carry _ _ syntax)0 source_memory=Returned source_samples->
 lookup_scalar candidate_parent(output_original_lower _ _ syntax)=Returned(Bits Index 0)->
 lookup_scalar candidate_parent(output_original_upper _ _ syntax)=Returned(Bits Index count)->
 lookup_scalar candidate_parent(output_original_stride _ _ syntax)=Returned(Bits Index 1)->
 lookup_bindings candidate_parent[output_original_seed _ _ syntax]=Returned[FloatingBinding(FloatBits Binary32 0)]->
 eval_region_in_context candidate_fuel iw cfg candidate_context YieldExit[FloatingType Binary16](canonical_output_fallback ids original)candidate_parent candidate_memory=Returned(returned,final)->
 exists sum half,returned=[half] /\final=candidate_memory /\
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ syntax))(FloatingBinding(FloatBits Binary32 0))source_samples sum /\
 eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half.
Proof.
 intros ids original syntax iw cfg signature schema values entries parameters facts upper output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots.
 exact(actual_canonical_fallback_immutable_fold_and_truncation_from_admitted_memory ids original syntax iw cfg signature schema values entries parameters facts upper output checked
 source_parent candidate_parent (listed_memory entries) source_memory candidate_memory source_context candidate_context source_fuel candidate_fuel count source_samples returned final output_view slots).
Qed.
Lemma checked_original_output_carry_product_distinct:forall original result(checked:checked_output_original_loop original result),
 half_dot_carry(half_dot_suffix(output_original_form _ _ checked))<>half_dot_product(half_dot_suffix(output_original_form _ _ checked)).
Proof.
 intros original result checked.
 destruct(describe_half_dot_body_checked _ _ _(output_original_described _ _ checked))as[Body[Tail[Carry Prefix]]].
 unfold half_dot_tail_check in Tail;apply Bool.andb_true_iff in Tail as[Pairs Separate].
 intro Equal;eapply half_dot_separated;[exact Separate|cbn;right;right;left;reflexivity|cbn;left;reflexivity|symmetry;exact Equal].
Qed.
