From Kcert.Spec.machine Require Import ThreadStep ThreadCorrespondence.
From Kcert.Domains.halfdot Require Import TreeImmutableOutputBoundary.
From Kcert.Domains.halfdot Require Import TreeImmutableOutput TreeOutputSyntax TreeLeaderOutputExecution PublishedReductionTree ReductionPartialLoads ReductionTreeProgram.
From Kcert.Analyses Require Import base.BalancedReductionPlan halfdot.ReductionPlanExecution.
From Kcert.Numerics.output Require Import ActualTreeOutputBudget.
(** Finite checked canonical output syntax plus actual source, publication,
    and selected-region executions derive raw output bits and the FP16 law. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome FloatingOps FloatingCompute FloatingResult FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryTotality FiniteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.FP32LocalTrace halfdot.HalfDotSourceContextTrace halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames execution.IterationFootprints execution.IterationControl prefix.ScalarPrefixProvenance halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax LeaderDecodedLoop PublishedLeaderFold LeaderExactFallback.
From Kcert.Analyses Require Import admission.AdmissionCertificate.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch publication.OwnedPublishedWordArray.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import OriginalFallbackOperandIdentity.
From Kcert.Domains.halfdot Require Import CanonicalImmutableFallback.
From Kcert.Domains.halfdot Require Import CanonicalLeaderOutputExecution.
From Kcert.Analyses Require Import halfdot.CapacityDotHeadroom.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices halfdot.ActualHalfProductPartition halfdot.OriginalOperandLookup.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
From Kcert.Numerics.output Require Import PublishedParallelPolicy.
From Kcert.Domains.halfdot Require Import CanonicalImmutableOutput.
From Kcert.Numerics.output Require Import ActualCanonicalOutputBudget.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem actual_checked_tree_output_budget_and_thread_prefix {product_cap:half_product_cap}:forall iw facts upper parameters schema output ids original following actual lanes fresh
 (checked:checked_tree_immutable_output iw facts upper parameters schema output ids original following actual lanes fresh)
 ,
 let shadow:=tree_immutable_ordered_shadow _ _ _ _ _ _ _ _ _ _ _ _ checked in
 let syntax:=immutable_output_syntax _ _ _ _ _ _ _ _ _ _ shadow in
 let source:=output_checked_original _ _ _ _ syntax in
 let program:=tree_output_program _ _ _ _ _ _(tree_immutable_syntax _ _ _ _ _ _ _ _ _ _ _ _ checked)in
 forall cfg signature values entries source_parent source_memory source_context source_fuel source_samples source_result reference
 context fuel parent memory partial_view flag_view published count final output_view slots samples,
 input_contract_valid iw cfg signature schema values entries->parameter_environment parameters values source_parent->
 check_execution_context iw source_context=Returned tt->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context source_context)(listed_memory entries)facts source_parent->
 0<=count<scalar_half iw Index->count<=upper->
 environments_agree_on(original_operand_entry_ids(output_original_form _ _ source))source_parent parent->
 argument_view values output=Some output_view->(forall slot,In slot slots->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source_memory(owned_caller_projection entries memory)->memory_framing slots source_memory(owned_caller_projection entries memory)->
 collect_original_half_dot_operand_prefixes(Z.to_nat count)
 (output_original_form _ _ source)source_fuel iw cfg source_context source_parent
 (output_original_induction _ _ source)
 (output_original_carry _ _ source)0 source_memory=Returned source_samples->
 half_dot_fold_trace iw(half_dot_suffix(output_original_form _ _ source))local_fp32_zero source_samples source_result->
 eval_floating iw(FloatTruncate NearestEven)[source_result]=Returned(FloatingBinding(FloatBits Binary16 reference))->floating_raw_valid Binary16 reference->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view(Z.of_nat(length published))->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view(Z.of_nat(length published))->
 Z.of_nat(length published)<scalar_half iw Index->leader_slots_from iw cfg memory partial_view flag_view 0 published->
 parent(leader_partial_view_id(output_leader_ids ids))=Some(FloatingMemrefBinding Binary32 partial_view)->
 parent(leader_flag_view_id(output_leader_ids ids))=Some(MemrefBinding flag_view)->
 lookup_scalar parent(output_lower_id ids)=Returned(Bits Index 0)->
 lookup_scalar parent(output_upper_id ids)=Returned(Bits Index(Z.of_nat(length published)))->
 lookup_scalar parent(output_stride_id ids)=Returned(Bits Index 1)->parent(output_zero_id ids)=Some local_fp32_zero->
 parent(output_one_word_id ids)=Some(leader_flag_binding true)->
 lookup_scalar parent(output_original_upper _ _ source)=Returned(Bits Index count)->
 (0<lanes)%nat->length samples=lanes->capacity_product_guardb product_cap (Z.to_nat count)=true->
 (forall lane,(lane<lanes)%nat->actual_lane_complete_indices lanes(Z.to_nat count)lane(nth lane samples[]))->
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples->Forall2((actual_local_published_trace (product_cap:=product_cap)) iw)samples published->
 eval_region_in_context fuel iw cfg context YieldExit[]actual parent memory=Returned([],final)->
 exists sum flag raw after remaining,
 published_leader_fold_trace iw cfg(execution_access_context context)memory partial_view flag_view(Z.of_nat(length published))0 local_fp32_zero true published sum flag /\
 after(output_half_id ids)=Some(FloatingBinding(FloatBits Binary16 raw)) /\
 floating_budget_equiv Binary16(actual_flag_error_contribution flag source_samples)reference raw /\
 floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference raw /\
 eval_region_in_context remaining iw cfg context YieldExit[]following after memory=Returned([],final) /\
 existing_bindings_preserved parent after /\
 (forall continuation,thread_execution iw cfg context
 (ThreadRunning YieldExit[]actual parent continuation)memory
 (ThreadRunning YieldExit[]following after continuation)memory).
Proof.
 intros iw facts upper parameters schema output ids original following actual lanes fresh checked shadow syntax source program cfg signature values entries
 source_parent source_memory source_context source_fuel source_samples source_result reference context fuel parent memory partial_view flag_view published count final output_view slots samples
 Caller ParameterBindings SourceContext ExecutionContext Models CountRange CountUpper Agree Output Slots Headers Frame Original SourceFold SourceTruncate RawValid
 PA FA Range Published PV FV Lower Upper Stride Zero One Count Positive Length CountLimit Complete Identity LocalTraces Run.
 assert(PublishedLength:length published=lanes).
 { rewrite <-Length;symmetry;eapply Forall2_length;exact LocalTraces. }
 destruct(actual_checked_tree_immutable_output_with_prefix iw facts upper parameters schema output ids original following actual lanes fresh checked
 cfg signature values entries source_parent source_memory source_context source_fuel source_samples source_result(FloatingBinding(FloatBits Binary16 reference))
 context fuel parent memory partial_view flag_view published count final output_view slots
 PublishedLength Caller ParameterBindings SourceContext ExecutionContext Models CountRange CountUpper Agree Output Slots Headers Frame Original SourceFold SourceTruncate
 PA FA Range Published PV FV Lower Upper Stride Zero One Count Run)
 as(sum&flag&half&after&remaining&Leader&Selected&Half&Following&AfterFrame&Prefix).
 rewrite PublishedLength in PA,FA,Leader.
 assert(Compiled:compile_published_tree(leader_partial_view_id(output_leader_ids ids))fresh lanes=Some program).
 { exact(tree_output_compiled _ _ _ _ _ _(tree_immutable_syntax _ _ _ _ _ _ _ _ _ _ _ _ checked)). }
 assert(Plan:balanced_reduction_plan lanes=Some(published_tree_plan program)).
 { unfold compile_published_tree in Compiled.
   destruct(balanced_reduction_plan lanes)as[plan|]eqn:Accepted;[|discriminate].
   destruct(compile_reduction_plan(partial_read_ids(compile_partial_reads(leader_partial_view_id(output_leader_ids ids))fresh 0 lanes))
    (partial_read_next(compile_partial_reads(leader_partial_view_id(output_leader_ids ids))fresh 0 lanes))plan)as[code|]eqn:Code;[|discriminate].
   injection Compiled as Equality;rewrite<-Equality;reflexivity. }
 destruct((actual_tree_output_from_original_collector_meets_fp16_recipe (product_cap:=product_cap))(published_tree_plan program)(Z.to_nat count)(output_original_form _ _ source)source_fuel iw cfg source_context
 source_parent(output_original_induction _ _ source)(output_original_carry _ _ source)source_memory source_samples
 (execution_access_context context)memory partial_view flag_view lanes samples published(half_dot_suffix(output_original_form _ _ source))source_result reference sum flag half
 Plan Original PA FA Positive Length CountLimit Complete Identity LocalTraces Leader SourceFold SourceTruncate RawValid Selected)
 as(raw&Raw&Contribution&Budget).
 subst half;exists sum,flag,raw,after,remaining.
 rewrite PublishedLength;split;[exact Leader|];split;[exact Half|];split;[exact Contribution|];split;[exact Budget|];split;[exact Following|];split;[exact AfterFrame|exact Prefix].
Qed.
