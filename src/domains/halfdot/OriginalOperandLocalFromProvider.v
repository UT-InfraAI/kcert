(** Finite source admission supplies raw FP16 operands and fresh prefix results.
    The caller supplies its original buffers; the compiler derives the local
    iteration facts from immutable source syntax and actual executions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryTotality FiniteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace.
From Kcert.Domains.halfdot Require Import HalfDotReferenceAdmission.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts execution.RuntimeResultReadFrames execution.StructuredBindingFrame correspondence.OriginalPrefixCallerProjection memory.DirectParameterReadFraming execution.IterationControl readonly.ReadonlyRegion admission.AdmissionCertificate halfdot.FP32LocalSyntax halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotSyntax.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Domains.halfdot Require Import OriginalOperandBaseReplay.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation actual_original_operands_local_fp32_step_from_transport := (actual_original_operands_local_fp32_step_from_transport (product_cap:=product_cap)).
Local Notation local_fp32_step_trace := (local_fp32_step_trace (product_cap:=product_cap)).
Theorem actual_certified_original_operand_local_step_from_transport_provider:forall iw cfg signature schema values entries parameters
 facts induction upper form ids output(checked:checked_original_operand_local_transport iw facts induction upper form ids parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel
 source_samples source_count seed valid candidate_iter returned final output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->
 0<=index<upper->(Z.to_nat index<source_count)%nat->
 collect_original_half_dot_operand_prefixes source_count form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))0 source_memory=Returned source_samples->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries(listed_memory entries))->
 memory_framing slots source_memory(owned_caller_projection entries(listed_memory entries))->
 operand_prefix_transport_provider parameters values form source_fuel iw cfg source_context candidate_context source_memory candidate_memory->
 candidate_parent(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))->
 candidate_parent(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))->
 bind_runtime_values candidate_parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding valid]=Returned candidate_iter->
 eval_region_in_context candidate_fuel iw cfg candidate_context YieldExit local_fp32_types(local_fp32_form_region form ids)candidate_iter candidate_memory=Returned(returned,final)->
 exists lhs rhs product result next_valid,returned=[result;guarded_dot_flag_binding next_valid]/\final=candidate_memory/\
 local_fp32_step_trace iw seed valid lhs rhs product result next_valid/\
 (lhs,rhs)=original_operand_lookup source_samples(Z.to_nat index).
Proof.
 intros iw cfg signature schema values entries parameters facts induction upper form ids output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context index source_fuel candidate_fuel
 source_samples source_count seed valid candidate_iter returned final output_view slots Caller Parameters SourceContext CandidateContext Models
 Range Count Collected Agree Output Slots BaseHeaders BaseFrame Provider Negative Positive Bound Candidate.
 set(reference:=original_operand_reference _ _ _ _ _ _ _ _ _ checked).
 destruct(admitted_half_dot_reference_state _ _ _ _ _ _ reference cfg source_context(listed_memory entries)source_parent index Models Range)
 as[source_iter[SourceBind SourceModels]].
 assert(Observed:observe_original_half_dot_operands form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))index source_memory=
 Returned(original_operand_lookup source_samples(Z.to_nat index))).
 { pose proof(original_zero_based_operand_lookup source_count form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))source_memory source_samples(Z.to_nat index)Collected Count)as Produced.
   rewrite Z2Nat.id in Produced by lia;exact Produced. }
 destruct(actual_original_operand_pair_raw_from_initial_base iw cfg signature schema values entries parameters
 facts induction upper form ids output checked source_parent source_memory source_context index source_fuel
 (original_operand_lookup source_samples(Z.to_nat index))output_view slots
 Caller Parameters SourceContext Models Range Output Slots BaseHeaders BaseFrame Observed)
 as[left[right Pair]].
 assert(Iteration:environments_agree_on(original_operand_entry_ids form)source_iter candidate_iter).
 { eapply paired_runtime_head_readset with(head:=induction)(first_ids:=[half_dot_carry(half_dot_suffix form)])
   (second_ids:=[half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]);
   [exact Agree|intros id Member;eapply result_ids_disjointb_sound;[exact(original_operand_extra_ids _ _ _ _ _ _ _ _ _ checked)|exact Member]|exact SourceBind|exact Bound]. }
 assert(Live:environments_agree_on(original_operand_live_ids form)source_iter candidate_iter).
 { intros id Member;apply Iteration;apply in_or_app;left;exact Member. }
 assert(Fresh:prefix_results_fresh(half_dot_prefix form)candidate_iter).
 { intros id Member;rewrite <-(Iteration id ltac:(apply in_or_app;right;exact Member)).
   eapply admitted_readonly_prefix_results_fresh;
   [exact SourceModels|exact(reference_results_absent _ _ _ _ _ _ reference)|exact Member]. }
 assert(IterParameters:parameter_environment parameters values source_iter).
 { eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact SourceBind|exact Parameters]. }
 destruct(guarded_half_dot_bound_seeds _ _ _ _ _ _ _ _ _ Bound)as[Carry Valid].
 rewrite Pair in Observed.
 destruct(actual_original_operands_local_fp32_step_from_transport iw cfg form ids source_parent candidate_iter
 source_fuel candidate_fuel source_context candidate_context source_memory candidate_memory induction index source_iter left right seed valid returned final
 (reference_prefix_supported _ _ _ _ _ _ reference)(Provider source_iter candidate_iter IterParameters Live Fresh)SourceBind Observed
 (original_operand_tail _ _ _ _ _ _ _ _ _ checked)Carry Valid
 ltac:(eapply bind_runtime_values_preserves_existing;[exact Bound|exact Negative])
 ltac:(eapply bind_runtime_values_preserves_existing;[exact Bound|exact Positive])Candidate)
 as(product&result&next_valid&Values&Frame&Trace).
 exists(FloatingBinding(FloatBits Binary16 left)),(FloatingBinding(FloatBits Binary16 right)),product,result,next_valid.
 split;[exact Values|];split;[exact Frame|];split;[exact Trace|symmetry;exact Pair].
Qed.

End CapacityProductCap.
