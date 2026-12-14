(** The actual admitted local For and exact published words carry arithmetic
    evidence indexed by the immutable original operand observation. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured SequenceAdmission StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryTotality FiniteMemory ThreadStep ThreadCorrespondence.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace halfdot.FP32LocalSyntax halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotSyntax prefix.PurePrefix execution.IterationControl execution.TerminalValueLoopExecution halfdot.ActualLaneIndices halfdot.ActualHalfProductPartition base.StridedReductionPartition halfdot.ImmutablePartitionCorrespondence correspondence.OwnedOriginalEntryAgreement readonly.ReadonlyPrefixReadSetTransport publication.BlockWordPublication.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication.
From Kcert.Analyses Require Import boolean.BooleanLanePublication vector.LanePublicationControl.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.OwnedBooleanCapacityStep.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep OriginalOperandLocalFactory.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents.
From Kcert.Domains.halfdot Require Import CheckedLocalProtocolBindings.
From Kcert.Domains.halfdot Require Import OriginalOperandForFromProvider.
From Kcert.Analyses Require Import readonly.ReadonlyInputAllocationTransport.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.machine Require Import Invocation FiniteMemory MemoryEquivalence Interleaving Barrier Trace Progress StaticAttributions StaticScratch AttributedInvocation.
From Kcert.Analyses Require Import correspondence.ActualInputAllocationFrames.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Analyses Require Import collective.BlockPoolConflicts memory.DirectParameterReadFraming.
From Kcert.Domains.halfdot Require Import OrdinaryPublicationSourceAllocations.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_ordinary_publication_has_immutable_input_arithmetic := (actual_ordinary_publication_has_immutable_input_arithmetic (product_cap:=product_cap)).
Local Notation checked_local_source_protocol := (checked_local_source_protocol (product_cap:=product_cap)).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Theorem actual_owned_publication_derives_immutable_input_arithmetic:forall iw cfg signature schema values entries parameters facts induction upper form ids output
 (transport:checked_original_operand_local_transport iw facts induction upper form ids parameters schema output)
 syntax source_upper(checked:checked_local_source_protocol syntax induction form ids source_upper)
 limits physical origin env source_parent source_memory candidate_memory source_context source_fuel source_samples source_count fuel
 partial_view flag_view output_view slots lanes,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 dim_x(launch_block(context_launch physical))=Z.of_nat lanes->dim_y(launch_block(context_launch physical))=1->dim_z(launch_block(context_launch physical))=1->
 eval_pure_prefix iw(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned env->
 env source_upper=Some(ScalarBinding(Bits Index(Z.of_nat source_count)))->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->
 Z.of_nat source_count<=upper->
 collect_original_half_dot_operand_prefixes source_count form source_fuel iw cfg source_context source_parent induction(half_dot_carry(half_dot_suffix form))0 source_memory=Returned source_samples->
 environments_agree_on(original_operand_entry_ids form)source_parent env->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries(listed_memory entries))->
 memory_framing slots source_memory(owned_caller_projection entries(listed_memory entries))->
 ordinary_boolean_publication_evidence iw cfg(PhysicalContext limits physical)syntax env candidate_memory fuel partial_view flag_view
 (Z.of_N(context_thread(physical_access_context physical)))->
 forall settings declarations(realization:owned_scratch_realization settings declarations entries)capabilities candidate_source initial current slot,
 iw=launch_index_width(settings_limits settings)->cfg=settings_memory settings->signature=map snd parameters->
 caller_globalsb entries=true->
 initialize_owned_invocation _ _ _ realization capabilities candidate_source parameters values=Returned initial->
 reachable_collective initial current->candidate_memory=collective_memory current->
 (forall state,reachable_collective initial state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters values(half_dot_prefix form))(view_allocation output_view)slot state event)->
 exists samples raw flag local waiting final,
 (0<lanes)%nat/\(Z.to_nat(Z.of_N(context_thread(physical_access_context physical)))<lanes)%nat/\
 local_fp32_fold_trace iw source_half_dot_zero true samples(FloatingBinding(FloatBits Binary32 raw))flag/\
 actual_lane_complete_indices lanes source_count(Z.to_nat(Z.of_N(context_thread(physical_access_context physical))))samples/\
 source_half_operand_identity(original_operand_lookup source_samples)samples/\
 map actual_half_operand_pair samples=nth(Z.to_nat(Z.of_N(context_thread(physical_access_context physical))))
 (strided_reduction_terms lanes(immutable_source_values(original_operand_lookup source_samples)source_count))[]/\
 bind_runtime_values env[protocol_partial_result syntax;protocol_validity_result syntax]
 [FloatingBinding(FloatBits Binary32 raw);guarded_dot_flag_binding flag]=Returned local/\
 floating_raw_valid Binary32 raw/\
 thread_execution iw cfg(PhysicalContext limits physical)
 (ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))env FinishThread)candidate_memory
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)waiting)final/\
 initialized_word cfg final(view_allocation partial_view)(4*Z.of_N(context_thread(physical_access_context physical)))raw/\
 initialized_word cfg final(view_allocation flag_view)(4*Z.of_N(context_thread(physical_access_context physical)))(if flag then 1 else 0)/\
 waiting(protocol_flag_word_result syntax)=Some(ScalarBinding(Bits(Integer W32)(if flag then 1 else 0)))/\
 actual_boolean_local_result_payload iw cfg(PhysicalContext limits physical)syntax env candidate_memory fuel raw(if flag then 1 else 0).
Proof.
 intros iw cfg signature schema values entries parameters facts induction upper form ids output transport syntax source_upper checked
 limits physical origin env source_parent source_memory candidate_memory source_context source_fuel source_samples source_count fuel partial_view flag_view output_view slots lanes
 Caller Parameters SourceContext Context Block Y Z History CountBinding Models Bound Collected Agree Output Slots BaseHeaders BaseFrame Published
 settings declarations realization capabilities candidate_source initial current slot IndexWidth MemoryConfig Signature Globals Initialized Reach Memory Roles.
 assert(Separated:direct_parameter_reads_separatedb parameters schema output(half_dot_prefix form)=true)
 by exact(original_operand_separated _ _ _ _ _ _ _ _ _ transport).
 assert(Headers:memory_headers_equiv(listed_memory entries)source_memory).
 { apply memory_headers_equiv_sym;intros id.
   specialize(BaseHeaders id);rewrite(original_caller_projection_listed_identity entries id)in BaseHeaders;exact BaseHeaders. }
 assert(Frame:memory_framing slots(listed_memory entries)source_memory).
 { apply memory_framing_sym;intros id address Outside.
   specialize(BaseFrame id address Outside);rewrite(original_caller_projection_listed_identity entries id)in BaseFrame;exact BaseFrame. }
 assert(Inputs:input_allocations_agree(original_input_allocation_ids parameters values(half_dot_prefix form))source_memory candidate_memory).
 { subst iw cfg signature candidate_memory.
   eapply actual_owned_source_and_reachable_inputs_agree;
   [exact Caller|exact Globals|exact Initialized|exact Output|exact Separated|exact Roles|exact Reach|exact Headers|exact Frame|exact Slots]. }
 eapply(actual_ordinary_publication_has_immutable_input_arithmetic iw cfg signature schema values entries parameters facts induction upper form ids output transport
 syntax source_upper checked limits physical origin env source_parent source_memory candidate_memory source_context source_fuel source_samples source_count fuel
 partial_view flag_view output_view slots lanes);
 [exact Caller|exact Parameters|exact SourceContext|exact Context|exact Block|exact Y|exact Z|exact History|exact CountBinding|
 exact Models|exact Bound|exact Collected|exact Agree|exact Output|exact Slots|exact BaseHeaders|exact BaseFrame|exact Inputs|exact Published].
Qed.

End CapacityProductCap.
