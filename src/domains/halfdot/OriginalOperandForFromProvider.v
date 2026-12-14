(** The actual generated local For obtains its full operand lookup identity from
    the immutable original collector and the finite source transport factory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames execution.StructuredBindingFrame halfdot.FP32LocalSyntax halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotSyntax execution.IterationControl halfdot.ActualHalfProductPartition.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep.
From Kcert.Domains.halfdot Require Import LocalOperandLookupTrace.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFromProvider HalfDotReferenceAdmission.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation actual_certified_original_operand_local_step_from_transport_provider := (actual_certified_original_operand_local_step_from_transport_provider (product_cap:=product_cap)).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Local Notation run_runtime_for_source_operand_trace := (run_runtime_for_source_operand_trace (product_cap:=product_cap)).
Theorem actual_certified_original_operand_for_trace_from_transport_provider:forall iw cfg signature schema values entries parameters facts induction upper form ids output
 (checked:checked_original_operand_local_transport iw facts induction upper form ids parameters schema output)
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context source_fuel body_fuel loop_fuel source_samples source_count
 lane stride initial valid returned final output_view slots,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->
 Z.of_nat source_count<=upper->0<=lane->0<=stride->
 collect_original_half_dot_operand_prefixes source_count form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))0 source_memory=Returned source_samples->
 environments_agree_on(original_operand_entry_ids form)source_parent candidate_parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries(listed_memory entries))->
 memory_framing slots source_memory(owned_caller_projection entries(listed_memory entries))->
 operand_prefix_transport_provider parameters values form source_fuel iw cfg source_context candidate_context source_memory candidate_memory->
 candidate_parent(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))->
 candidate_parent(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))->
 run_runtime_for loop_fuel iw local_fp32_types(local_fp32_loop_body body_fuel iw cfg candidate_context candidate_parent induction form ids)
 lane(Z.of_nat source_count)stride[initial;guarded_dot_flag_binding valid]candidate_memory=Returned(returned,final)->
 exists samples result flag,returned=[result;guarded_dot_flag_binding flag]/\final=candidate_memory/\
 local_fp32_fold_trace iw initial valid samples result flag/\local_fp32_sample_indices lane stride samples/\
 (length samples<=loop_fuel)%nat/\Forall(fun sample=>fst sample<Z.of_nat source_count)samples/\
 Z.of_nat source_count<=lane+Z.of_nat(length samples)*stride/\
 source_half_operand_identity(original_operand_lookup source_samples)samples.
Proof.
 intros iw cfg signature schema values entries parameters facts induction upper form ids output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context source_fuel body_fuel loop_fuel source_samples source_count
 lane stride initial valid returned final output_view slots Caller Parameters SourceContext CandidateContext Models Count Lane Stride Collected
 Agree Output Slots BaseHeaders BaseFrame Provider Negative Positive Execute.
 eapply run_runtime_for_source_operand_trace;[exact Lane|exact Stride| |exact Execute].
 intros index seed flag local_values next Range Body.
 unfold local_fp32_loop_body in Body.
 destruct(bind_runtime_values candidate_parent[induction;half_dot_carry(half_dot_suffix form);guarded_dot_valid_carry ids]
 [ScalarBinding(make_bits iw Index index);seed;guarded_dot_flag_binding flag])as[local|reason| |reason|reason]eqn:Bound;
 cbn[bind_execution]in Body;try discriminate.
 (* The loop is readonly. The induction uses the unchanged candidate memory. *)
 assert(NatRange:(Z.to_nat index<source_count)%nat).
 { apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia. }
 (* Instantiate the trace theorem at the actual unchanged memory. *)
 destruct(actual_certified_original_operand_local_step_from_transport_provider iw cfg signature schema values entries parameters facts induction upper form ids output checked
 source_parent candidate_parent source_memory candidate_memory source_context candidate_context index source_fuel body_fuel source_samples source_count seed flag local local_values next output_view slots
 Caller Parameters SourceContext CandidateContext Models ltac:(lia)NatRange Collected Agree Output Slots BaseHeaders BaseFrame
 Provider Negative Positive Bound Body)
 as(lhs&rhs&product&result&next_flag&Values&Memory&Trace&Identity).
 split;[exact Memory|exists lhs,rhs,product,result,next_flag;split;[exact Values|split;assumption]].
Qed.

End CapacityProductCap.
