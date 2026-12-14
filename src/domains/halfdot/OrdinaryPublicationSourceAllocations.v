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
From Kcert.Analyses Require Import readonly.ReadonlyInputAllocationTransport.
From Kcert.Domains.halfdot Require Import OriginalOperandForFromProvider OriginalOperandAllocationStep HalfDotReferenceAdmission.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_certified_original_operand_for_trace_from_transport_provider := (actual_certified_original_operand_for_trace_from_transport_provider (product_cap:=product_cap)).
Local Notation actual_checked_local_setup_numeric_bindings := (actual_checked_local_setup_numeric_bindings (product_cap:=product_cap)).
Local Notation checked_local_source_protocol := (checked_local_source_protocol (product_cap:=product_cap)).
Local Notation local_fp32_fold_trace := (local_fp32_fold_trace (product_cap:=product_cap)).
Local Notation local_protocol_body := (local_protocol_body (product_cap:=product_cap)).
Local Notation local_protocol_carry := (local_protocol_carry (product_cap:=product_cap)).
Local Notation local_protocol_induction := (local_protocol_induction (product_cap:=product_cap)).
Local Notation local_protocol_upper := (local_protocol_upper (product_cap:=product_cap)).
Local Notation local_protocol_validity := (local_protocol_validity (product_cap:=product_cap)).
Theorem actual_ordinary_publication_has_immutable_arithmetic_from_transport_provider:forall iw cfg signature schema values entries parameters facts induction upper form ids output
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
 operand_prefix_transport_provider parameters values form source_fuel iw cfg source_context(PhysicalContext limits physical)source_memory candidate_memory->
 ordinary_boolean_publication_evidence iw cfg(PhysicalContext limits physical)syntax env candidate_memory fuel partial_view flag_view
 (Z.of_N(context_thread(physical_access_context physical)))->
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
 Caller Parameters SourceContext Context Block Y Z History CountBinding Models Bound Collected Agree Output Slots BaseHeaders BaseFrame Provider Published.
 destruct(actual_checked_local_setup_numeric_bindings _ _ _ _ _ checked _ _ _ _ _ Context Y Z History)
 as[Seed[True[Negative[Positive[StrideExact LaneExact]]]]].
 destruct Published as[lower[count[stride[initial[raw[word[local[waiting[final Facts]]]]]]]]].
 destruct Facts as[Lower[Count[Stride[Initial[LowerRange[CountRange[StrideRange[Local[Run[Results[Raw[Word[Execution[Extension[PartialWord[FlagWord[Waiting Boolean]]]]]]]]]]]]]]]]].
 rewrite(local_protocol_upper _ _ _ _ _ checked),CountBinding in Count;inversion Count;subst count.
 rewrite Block in StrideExact;rewrite StrideExact in Stride;inversion Stride;subst stride.
 rewrite LaneExact in Lower;inversion Lower;subst lower.
 cbn[lookup_bindings]in Initial;rewrite Seed,True in Initial;cbn[bind_execution]in Initial;inversion Initial;subst initial.
 assert(Payload:actual_boolean_local_result_payload iw cfg(PhysicalContext limits physical)syntax env candidate_memory fuel raw word).
 { exists(Z.of_N(context_thread(physical_access_context physical))),(Z.of_nat source_count),(Z.of_nat lanes),[source_half_dot_zero;guarded_dot_flag_binding true].
   split;[exact LaneExact|]. split;[rewrite(local_protocol_upper _ _ _ _ _ checked);exact CountBinding|].
   split;[exact StrideExact|]. split;[cbn[lookup_bindings];rewrite Seed,True;reflexivity|].
   split;[exact LowerRange|]. split;[exact CountRange|]. split;[exact StrideRange|exact Run]. }
 unfold ordinary_terminal_loop_body in Run.
 rewrite(local_protocol_induction _ _ _ _ _ checked),(local_protocol_carry _ _ _ _ _ checked),
 (local_protocol_validity _ _ _ _ _ checked),(local_protocol_body _ _ _ _ _ checked)in Run.
 change(run_runtime_for fuel iw local_fp32_types(local_fp32_loop_body fuel iw cfg(PhysicalContext limits physical)env induction form ids)
 (Z.of_N(context_thread(physical_access_context physical)))(Z.of_nat source_count)(Z.of_nat lanes)
 [source_half_dot_zero;guarded_dot_flag_binding true]candidate_memory=
 Returned([FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)word)],candidate_memory))in Run.
 destruct(actual_certified_original_operand_for_trace_from_transport_provider iw cfg signature schema values entries parameters facts induction upper form ids output transport
 source_parent env source_memory candidate_memory source_context(PhysicalContext limits physical)source_fuel fuel fuel source_samples source_count
 (Z.of_N(context_thread(physical_access_context physical)))(Z.of_nat lanes)source_half_dot_zero true
 [FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)word)]candidate_memory output_view slots
 Caller Parameters SourceContext Context Models Bound ltac:(lia)ltac:(lia)Collected Agree Output Slots BaseHeaders BaseFrame Provider Negative Positive Run)
 as[samples[result[flag[Values[Memory[Trace[Indices[Length[Bounds[Stop Identity]]]]]]]]]].
 injection Values as ResultValue FlagValue;subst result.
 assert(Flag:word=(if flag then 1 else 0)).
 { unfold guarded_dot_flag_binding,guarded_dot_flag_value in FlagValue;inversion FlagValue;reflexivity. }
 assert(PositiveLanes:(0<lanes)%nat)by lia.
 assert(LaneRange:0<=Z.of_N(context_thread(physical_access_context physical))<Z.of_nat lanes).
 { destruct(check_physical_execution_context_sound _ _ _ Context)as[Width Valid].
   pose proof(one_dimensional_thread_identity _ _ Valid Y Z)as Linear.
   destruct Valid as[_[_[_ ThreadBounds]]];unfold coordinates_in_bounds in ThreadBounds;cbn in ThreadBounds.
   change(dim_x(context_thread_coordinates physical)=Z.of_N(context_thread(physical_access_context physical)))in Linear.
   rewrite <-Linear,<-Block;tauto. }
 assert(LaneNatural:(Z.to_nat(Z.of_N(context_thread(physical_access_context physical)))<lanes)%nat).
 { apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;exact(proj2 LaneRange). }
 assert(Complete:actual_lane_complete_indices lanes source_count(Z.to_nat(Z.of_N(context_thread(physical_access_context physical))))samples).
 { unfold actual_lane_complete_indices;rewrite Z2Nat.id by lia;repeat split;assumption. }
 exists samples,raw,flag,local,waiting,final.
 split;[exact PositiveLanes|]. split;[exact LaneNatural|]. split;[exact Trace|]. split;[exact Complete|]. split;[exact Identity|].
 split;[eapply actual_half_operand_lane_identity;eassumption|].
 split;[unfold guarded_dot_flag_binding,guarded_dot_flag_value;rewrite <-Flag;exact Results|]. split;[exact Raw|]. split;[exact Execution|]. split;[exact PartialWord|].
 split;[rewrite <-Flag;exact FlagWord|]. split;[rewrite <-Flag;exact Waiting|rewrite <-Flag;exact Payload].
Qed.
Theorem actual_ordinary_publication_has_immutable_input_arithmetic:forall iw cfg signature schema values entries parameters facts induction upper form ids output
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
 input_allocations_agree(original_input_allocation_ids parameters values(half_dot_prefix form))source_memory candidate_memory->
 ordinary_boolean_publication_evidence iw cfg(PhysicalContext limits physical)syntax env candidate_memory fuel partial_view flag_view
 (Z.of_N(context_thread(physical_access_context physical)))->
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
 Caller Parameters SourceContext Context Block Y Z History CountBinding Models Bound Collected Agree Output Slots BaseHeaders BaseFrame Inputs.
 apply(actual_ordinary_publication_has_immutable_arithmetic_from_transport_provider iw cfg signature schema values entries parameters facts induction upper form ids output transport syntax source_upper checked
 limits physical origin env source_parent source_memory candidate_memory source_context source_fuel source_samples source_count fuel partial_view flag_view output_view slots lanes
 Caller Parameters SourceContext Context Block Y Z History CountBinding Models Bound Collected Agree Output Slots BaseHeaders BaseFrame).
 exact(input_allocation_operand_prefix_transport iw cfg signature schema values entries parameters form source_fuel source_context(PhysicalContext limits physical)
 source_memory candidate_memory output Caller(reference_prefix_supported _ _ _ _ _ _(original_operand_reference _ _ _ _ _ _ _ _ _ transport))SourceContext Context(original_operand_separated _ _ _ _ _ _ _ _ _ transport)Inputs).
Qed.

End CapacityProductCap.
