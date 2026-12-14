From Kcert.Domains.halfdot Require Import TreeImmutableOutput TreeOutputSyntax PublishedReductionTree.
From Kcert.Numerics.output Require Import TreeOutputBudgetBoundary.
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
From Kcert.Spec.machine Require Import ThreadStep ThreadCorrespondence.
From Kcert.Domains.halfdot Require Import CanonicalImmutableOutputBoundary.
From Kcert.Spec.machine Require Import ByteEncoding Interleaving Barrier Trace Progress OperationalConfluence.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import correspondence.OriginalParallelPostfixChecks.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
From Kcert.Analyses Require Import collective.BlockPoolConflicts collective.CollectivePostReplay.
From Kcert.Domains.halfdot Require Import ActualScalarWriterCompleteOutput.
From Kcert.Numerics.output Require Import CanonicalOutputBudgetBoundary.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem actual_checked_tree_output_defines_every_complete_numerical_half {product_cap:half_product_cap}:forall iw facts upper parameters schema output ids original following actual lanes fresh
 (checked:checked_tree_immutable_output iw facts upper parameters schema output ids original following actual lanes fresh)
 ,
 let shadow:=tree_immutable_ordered_shadow _ _ _ _ _ _ _ _ _ _ _ _ checked in
 let syntax:=immutable_output_syntax _ _ _ _ _ _ _ _ _ _ shadow in
 let source:=output_checked_original _ _ _ _ syntax in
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
 forall initial(certificate:operational_source_certificate initial)inputs allocation slot settings capabilities state index physical generation control outer_parent prefix half_id view_id indices
 (writer:checked_scalar_store_following prefix half_id view_id indices),
 (forall a b,slot a=slot b->a=b)->
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs allocation slot current event)->
 iw=launch_index_width(settings_limits settings)->cfg=settings_memory settings->
 context=PhysicalContext(settings_limits settings)physical->
 following=scalar_store_following prefix half_id view_id indices->output_half_id ids=half_id->
 parent view_id=Some(FloatingMemrefBinding Binary16 output_view)->view_element output_view=Store16->
 reachable_collective initial state->collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)physical=Returned tt->
 nth_error(collective_threads state)index=Some(nonwaiting_thread physical generation control)->
 thread_execution iw cfg context control memory
 (ThreadRunning YieldExit[]actual parent(terminal_void_branch_continuation outer_parent))memory->
 exists raw,
 floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference raw /\
 forall schedule other other_events,
 run_trace schedule initial=Returned(other,other_events)->collective_finished other->
 floating_slot_value(config_byte_order cfg)(collective_memory other)
 {|output_format:=Binary16;output_allocation:=allocation;output_offset:=2*slot(context_block(physical_access_context physical))|}=Some raw.
Proof.
 intros iw facts upper parameters schema output ids original following actual lanes fresh checked shadow syntax source cfg signature values entries
 source_parent source_memory source_context source_fuel source_samples source_result reference context fuel parent memory partial_view flag_view published count final output_view slots samples
 Caller ParameterBindings SourceContext ExecutionContext Models CountRange CountUpper Agree Output Slots Headers Frame Original SourceFold SourceTruncate RawValid
 PA FA Range Published PV FV Lower Upper Stride Zero One Count Positive Length CountLimit Complete Identity LocalTraces Run
 initial certificate inputs allocation slot settings capabilities state index physical generation control outer_parent prefix half_id view_id indices writer
 Injective Roles IndexWidth MemoryConfig ContextPhysical FollowingSyntax HalfIdentity View Width Reach Settings Capabilities Memory Bound Selected SelectedPrefix.
 destruct((actual_checked_tree_output_budget_and_thread_prefix (product_cap:=product_cap)) iw facts upper parameters schema output ids original following actual lanes fresh checked
 cfg signature values entries source_parent source_memory source_context source_fuel source_samples source_result reference context fuel parent memory partial_view flag_view published count final output_view slots samples
 Caller ParameterBindings SourceContext ExecutionContext Models CountRange CountUpper Agree Output Slots Headers Frame Original SourceFold SourceTruncate RawValid
 PA FA Range Published PV FV Lower Upper Stride Zero One Count Positive Length CountLimit Complete Identity LocalTraces Run)
 as(sum&flag&raw&after&remaining&Leader&Half&Contribution&Budget&Following&AfterFrame&ArithmeticPrefix).
 assert(AfterView:after view_id=Some(FloatingMemrefBinding Binary16 output_view)).
 { eapply AfterFrame;exact View. }
 rewrite HalfIdentity in Half.
 rewrite FollowingSyntax in Following,ArithmeticPrefix.
 subst iw cfg context.
 assert(Prefix:thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 control memory(ThreadRunning YieldExit[](scalar_store_following prefix half_id view_id indices)after(terminal_void_branch_continuation outer_parent))memory).
 { eapply thread_execution_trans;[exact SelectedPrefix|apply ArithmeticPrefix]. }
 destruct(actual_scalar_writer_tail_defines_every_complete_half initial certificate inputs allocation slot Injective Roles
 settings capabilities state index physical generation control memory prefix half_id view_id indices writer after outer_parent output_view raw remaining final
 Reach Settings Capabilities Memory Bound Selected Prefix Half AfterView Width Following)
 as(post_schedule&post_events&middle&completion&complete&completion_events&RunPost&RunCompletion&Finished&Every).
 exists raw;split;[exact Budget|exact Every].
Qed.
