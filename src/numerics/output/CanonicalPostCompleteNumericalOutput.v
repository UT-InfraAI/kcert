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
From Kcert.Analyses Require Import contextual.ContextualAdmission correspondence.CanonicalPostFactory correspondence.CanonicalPostSyntax correspondence.CanonicalOutputTotality correspondence.ActualActiveCanonicalPost contextual.ContextualValuePrefix correspondence.OwnedPostDispatch execution.RuntimeResultReadFrames execution.IterationFootprints prefix.ScalarPrefixProvenance.
From Kcert.Numerics.output Require Import CanonicalCompleteNumericalOutput.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Lemma retained_scalar_lookup:forall before after id value,
 existing_bindings_preserved before after->lookup_scalar before id=Returned value->lookup_scalar after id=Returned value.
Proof.
 intros before after id value Frame Lookup;apply lookup_scalar_actual_binding in Lookup.
 unfold lookup_scalar;rewrite(Frame _ _ Lookup);reflexivity.
Qed.
Theorem actual_checked_active_post_defines_every_complete_numerical_half {product_cap:half_product_cap}:forall iw facts upper parameters schema output ids original following actual
 (checked:checked_canonical_immutable_output iw facts upper parameters schema output ids original following actual)
 ,
 let syntax:=immutable_output_syntax _ _ _ _ _ _ _ _ _ _ checked in
 let source:=output_checked_original _ _ _ _ syntax in
 forall cfg signature values entries source_parent source_memory source_context source_fuel source_samples source_result reference
 context parent memory partial_view flag_view published count output_view slots lanes samples,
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
 forall initial(certificate:operational_source_certificate initial)inputs allocation slot settings capabilities state index physical generation prefix half_id view_id indices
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
 forall shape post_facts roles post_parameters post_prefix post_region
 (post_checked:checked_canonical_post iw shape post_facts roles post_parameters post_prefix post_region)
 batch batch_upper column column_upper,
 actual=postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ post_checked)->
 postrelease_following _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ post_checked)=RegionEnd ReturnExit[]->
 launch_context_scope shape context->
 admission_environment_models iw cfg(execution_access_context context)memory(canonical_post_upgraded_facts post_facts roles)parent->
 parent(canonical_tid_id roles)=Some(ScalarBinding(Bits Index 0))->parent(canonical_zero_id roles)=Some(ScalarBinding(Bits Index 0))->
 parent(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch))->parent(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper))->
 parent(canonical_column_id roles)=Some(ScalarBinding(Bits Index column))->parent(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index column_upper))->
 batch<batch_upper->column<column_upper->
 result_ids_disjointb(original_operand_entry_ids(output_original_form _ _ source))
 (runtime_prefix_result_ids(postrelease_prefix _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ post_checked)))=true->
 nth_error(collective_threads state)index=Some(nonwaiting_thread physical generation(ThreadRunning ReturnExit[]post_region parent FinishThread))->
 exists raw,
 floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference raw /\
 forall schedule other other_events,
 run_trace schedule initial=Returned(other,other_events)->collective_finished other->
 floating_slot_value(config_byte_order cfg)(collective_memory other)
 {|output_format:=Binary16;output_allocation:=allocation;output_offset:=2*slot(context_block(physical_access_context physical))|}=Some raw.
Proof.
 intros iw facts upper parameters schema output ids original following actual checked syntax source cfg signature values entries
 source_parent source_memory source_context source_fuel source_samples source_result reference context parent memory partial_view flag_view published count output_view slots lanes samples
 Caller ParameterBindings SourceContext ExecutionContext Models CountRange CountUpper Agree Output Slots Headers Frame Original SourceFold SourceTruncate RawValid
 PA FA Range Published PV FV Lower Upper Stride Zero One Count Positive Length CountLimit Complete Identity LocalTraces
 initial certificate inputs allocation slot settings capabilities state index physical generation prefix half_id view_id indices writer
 Injective Roles IndexWidth MemoryConfig ContextPhysical FollowingSyntax HalfIdentity View Width Reach Settings Capabilities Memory Bound
 shape post_facts post_roles post_parameters post_prefix post_region post_checked batch batch_upper column column_upper
 Actual Terminal Scope PostModels Tid GuardZero Batch BatchUpper Column ColumnUpper BatchLess ColumnLess GuardDisjoint Selected.
 destruct(actual_active_canonical_post_constructs_leader_run iw shape post_facts post_roles post_parameters post_prefix post_region post_checked
 cfg context memory parent batch batch_upper column column_upper Scope ExecutionContext PostModels Tid GuardZero Batch BatchUpper Column ColumnUpper BatchLess ColumnLess)
 as(guard_fuel&remaining&local&final&fuel&Guards&Retained&LocalModels&SelectedPrefix&Run).
 assert(LocalAgree:environments_agree_on(original_operand_entry_ids(output_original_form _ _ source))source_parent local).
 { intros id Member.
   rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Guards id
    (result_ids_disjointb_sound _ _ GuardDisjoint id Member));apply Agree;exact Member. }
 assert(LocalPV:local(leader_partial_view_id(output_leader_ids ids))=Some(FloatingMemrefBinding Binary32 partial_view))by(apply Retained;exact PV).
 assert(LocalFV:local(leader_flag_view_id(output_leader_ids ids))=Some(MemrefBinding flag_view))by(apply Retained;exact FV).
 assert(LocalLower:lookup_scalar local(output_lower_id ids)=Returned(Bits Index 0))by(eapply retained_scalar_lookup;eassumption).
 assert(LocalUpper:lookup_scalar local(output_upper_id ids)=Returned(Bits Index(Z.of_nat(length published))))by(eapply retained_scalar_lookup;eassumption).
 assert(LocalStride:lookup_scalar local(output_stride_id ids)=Returned(Bits Index 1))by(eapply retained_scalar_lookup;eassumption).
 assert(LocalZero:local(output_zero_id ids)=Some local_fp32_zero)by(apply Retained;exact Zero).
 assert(LocalOne:local(output_one_word_id ids)=Some(leader_flag_binding true))by(apply Retained;exact One).
 assert(LocalCount:lookup_scalar local(output_original_upper _ _ source)=Returned(Bits Index count))by(eapply retained_scalar_lookup;eassumption).
 assert(LocalView:local view_id=Some(FloatingMemrefBinding Binary16 output_view))by(apply Retained;exact View).
 rewrite <-Actual in Run,SelectedPrefix.
 rewrite Terminal in SelectedPrefix.
 change(thread_execution iw cfg context(ThreadRunning ReturnExit[]post_region parent FinishThread)memory
 (ThreadRunning YieldExit[]actual local(terminal_void_branch_continuation local))memory)in SelectedPrefix.
 eapply((actual_checked_canonical_output_defines_every_complete_numerical_half (product_cap:=product_cap)) iw facts upper parameters schema output ids original following actual checked
 cfg signature values entries source_parent source_memory source_context source_fuel source_samples source_result reference context fuel local memory
 partial_view flag_view published count final output_view slots lanes samples
 Caller ParameterBindings SourceContext ExecutionContext Models CountRange CountUpper LocalAgree Output Slots Headers Frame Original SourceFold SourceTruncate RawValid
 PA FA Range Published LocalPV LocalFV LocalLower LocalUpper LocalStride LocalZero LocalOne LocalCount Positive Length CountLimit Complete Identity LocalTraces Run
 initial certificate inputs allocation slot settings capabilities state index physical generation(ThreadRunning ReturnExit[]post_region parent FinishThread)local prefix half_id view_id indices writer);
 [exact Injective|exact Roles|exact IndexWidth|exact MemoryConfig|exact ContextPhysical|exact FollowingSyntax|exact HalfIdentity|
 exact LocalView|exact Width|exact Reach|exact Settings|exact Capabilities|exact Memory|exact Bound|exact Selected|exact SelectedPrefix].
Qed.
