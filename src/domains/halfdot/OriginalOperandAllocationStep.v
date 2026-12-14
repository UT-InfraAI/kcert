(** Readonly input-allocation agreement supplies the operand prefix transport.
    Candidate and source fuel may differ. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref FiniteMemory AddressBinding MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotSourceContextTrace prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts execution.RuntimeResultReadFrames execution.StructuredBindingFrame correspondence.OriginalPrefixCallerProjection memory.DirectParameterReadFraming readonly.ReadonlyGlobalPrefixContext halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotLoopCoupling halfdot.FP32LocalSyntax halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Analyses Require Import execution.IterationControl.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep.
From Kcert.Analyses Require Import readonly.ReadonlyAllocationLocalTransport.
From Kcert.Analyses Require Import readonly.ReadonlyInputAllocationTransport.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem input_allocation_operand_prefix_transport:forall iw cfg signature schema values entries parameters
 form fuel source_context candidate_context source_memory candidate_memory output,
 input_contract_valid iw cfg signature schema values entries->readonly_prefix_checkb(half_dot_prefix form)=true->
 check_execution_context iw source_context=Returned tt->check_execution_context iw candidate_context=Returned tt->
 direct_parameter_reads_separatedb parameters schema output(half_dot_prefix form)=true->
 input_allocations_agree(original_input_allocation_ids parameters values(half_dot_prefix form))source_memory candidate_memory->
 operand_prefix_transport_provider parameters values form fuel iw cfg source_context candidate_context source_memory candidate_memory.
Proof.
 intros iw cfg signature schema values entries parameters form fuel source_context candidate_context source_memory candidate_memory output
 Caller PrefixChecked SourceContext CandidateContext Separated Inputs source_iter candidate_iter Parameters Agree Fresh remaining local final SourcePrefix.
 exact(checked_readonly_allocations_cross_context_transport(half_dot_prefix form)fuel iw cfg source_context candidate_context
 source_iter candidate_iter source_memory candidate_memory[half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)]remaining local final
 PrefixChecked SourceContext CandidateContext
 (checked_direct_parameter_global_views _ _ _ _ _ _ _ _ _ Caller Parameters(separated_direct_loads_are_direct _ _ _ _ Separated))
 Agree Fresh(input_allocation_frame_derives_prefix_load_frame _ _ _ _ _ _ Parameters(separated_direct_loads_are_direct _ _ _ _ Separated)Inputs)SourcePrefix).
Qed.
