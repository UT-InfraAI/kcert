(** Actual source, capacity and release executions derive every complete output half. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import FloatingOps FloatingCompute FloatingResult FloatingNumericalBudget SequenceAdmission Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext Interleaving Barrier ThreadStep Trace Progress
 NormalizedInvocation Invocation KernelArguments.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus mapping.RectangularLaneOwners.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Analyses Require Import collective.CollectivePostReplay correspondence.OriginalInputOutputEvents publication.WaitingPublishedWords halfdot.ActualHalfProductPartition halfdot.ActualLaneIndices halfdot.OriginalOperandLookup base.StridedReductionPartition halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
From Kcert.Numerics.output Require Import OriginalParallelActiveOutput.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate OriginalParallelEntryFreshness OriginalParallelCallerBounds OriginalParallelActualCall OriginalParallelResultArithmetic.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication boolean.OwnedBooleanEntryFactory boolean.CanonicalBooleanCapacity boolean.RetainedCanonicalCapacity.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding MemoryTotality MemoryEquivalence PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation NumericalProfiles.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport admission.MappedCollectiveAdmission contextual.ContextualAdmission execution.IterationControl.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax CanonicalImmutableOutput.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax correspondence.CanonicalPostFactory correspondence.OwnedPostDispatch correspondence.OriginalParallelPostfixChecks halfdot.HalfDotFoldExecution halfdot.FP32LocalTrace correspondence.CanonicalParallelParentAgreement prefix.PurePrefix publication.ActualOrdinaryPublicationFrame publication.PublicationBindingFrame.
From Kcert.Numerics.output Require Import CanonicalPostCompleteNumericalOutput PublishedParallelPolicy OriginalGuardedRecipe.
From Kcert.Domains.halfdot Require Import ObservedOriginalNumericalExecution OriginalSerialOutcomeBridge.
From Kcert.Framework Require Import SourceLaunch SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe.
From Kcert.Domains.halfdot Require Import CompiledHalfDotSlotBudget NestedHalfDotContextObserver NestedHalfDotCompiledContext.
From Kcert.Domains.halfdot Require Import OriginalParallelActiveCapacity OriginalParallelNumericalChecks OriginalParallelResultBindings OriginalParallelReleasedWords OriginalParallelReleasedMemory OriginalParallelRootBindings OriginalParallelControlBindings OriginalParallelOutputOrigin ActualOriginalColumnInputFrames RectangularSourceSlots ActualOriginalOwnedEntry.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialContext boolean.OwnedBooleanDenseViews boolean.CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OriginalParallelActiveCoverage ObservedCompleteSlotValues.
From Kcert.Framework Require Import GuardedFP16ExecutionAssembly.
From Kcert.Domains.halfdot Require Import OriginalParallelOwnedStage.
From Kcert.Framework Require Import NumericalExecutionPass OwnedStageRepresentation OwnedSourceStage.
From Kcert.Analyses Require Import collective.CollectiveOutputCoverage correspondence.CallerProjectionTraceFrames correspondence.ActualOutputEventValues.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem prepared_original_parallel_defines_complete_numerical_output {product_cap:half_product_cap}:forall target session bound
 (initialized:compiled_halfdot_initialization target session bound)lanes source
 (entry:(checked_original_parallel_entry (product_cap:=product_cap)) target session bound initialized lanes source),
 let compiled_context:=initialized_halfdot_context target session bound initialized in
 bound_numerical_policy _ _ _ _ _(initialized_halfdot_policy _ _ _ initialized)=SourceDotPolicy DotFP16->
 (checked_original_parallel_numerical_entry (product_cap:=product_cap)) _ _ _ _ _ _ entry->
 forall input invocation schedule final events,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _((parallel_candidate_preparation (product_cap:=product_cap)) _ _ _ _ _ _((original_entry_candidate (product_cap:=product_cap)) _ _ _ _ _ _ entry))input=Returned invocation->
 run_trace schedule(prepared_initial invocation)=Returned(final,events)->collective_finished final->
 exists reference,source_stage_outcome _ _ _ _(SerialSourceStage(session_admission _ session))input reference /\
 budgeted_memory_observation(source_context_order compiled_context)(source_context_slots compiled_context input)
 (original_selected_limit_budget compiled_context input)reference(owned_caller_projection(input_caller input)(collective_memory final)).
Proof.
 intros target session bound initialized lanes source entry compiled_context FP16 numerical input invocation schedule final events Caller Prepared Run Finished.
 destruct(compiled_nested_context_slots_complete _ _ _ _ bound(session_admission _ session)(initialized_nested_site _ _ _ initialized)
 (initialized_nested_controls _ _ _ initialized)input Caller)as[focus[Slots Unique]].
 destruct((prepared_original_parallel_constructs_actual_call (product_cap:=product_cap)) _ _ _ _ _ _ entry input focus invocation Caller Prepared)
 as[Finite Global Contract Attached Initialized Phase Grid Settings Projection Capabilities Roles].
 assert(Coverage:Forall(machine_event_output_coverage(admitted_nested_active_slots focus))events).
 { eapply actual_collective_run_output_coverage;[|constructor|exact Run].
   intros current Reach selected next observed event Step Member.
   exact((prepared_original_parallel_active_event_coverage (product_cap:=product_cap)) _ _ _ _ _ _ entry input focus invocation Caller Prepared numerical current Reach selected next observed event Step Member). }
 assert(Values:Forall(actual_observed_complete_half_slot_values target(session_original _ session)(session_selector _ session)(session_schema _ session)
 (session_admission _ session)input(collective_memory final)(original_selected_limit_budget compiled_context input))(admitted_nested_active_slots focus)).
 { apply Forall_forall;intros slot Active.
   assert(Member:In slot(compiled_nested_context_slots _ _ _ _ bound(session_admission _ session)(initialized_nested_site _ _ _ initialized)input))by(rewrite Slots;exact Active).
   destruct((prepared_original_compiled_slot_defines_complete_numerical_value (product_cap:=product_cap)) _ _ _ initialized lanes source entry input invocation slot Caller Prepared Member numerical)
   as[reference[source_raw[actual[budget[Outcome[Evaluated[Source[Bound Every]]]]]]]].
   assert(Evaluation:evaluate_numerical_recipe(source_context_limit compiled_context)(source_context_of compiled_context input slot)=Some budget).
   { change(evaluate_numerical_recipe(source_context_limit_recipe(bound_numerical_policy _ _ _ _ _(initialized_halfdot_policy _ _ _ initialized))
     (nested_source_context_descriptor(initialized_nested_site _ _ _ initialized)))
     (compiled_nested_context_of _ _ _ _ bound(session_admission _ session)(initialized_nested_site _ _ _ initialized)input slot)=Some budget).
     rewrite FP16;exact Evaluated. }
   assert(Budget:original_selected_limit_budget compiled_context input slot=budget).
   { unfold original_selected_limit_budget,numerical_recipe_value;rewrite Evaluation;reflexivity. }
   assert(Format:output_format slot=Binary16).
   { unfold admitted_nested_active_slots,rectangular_source_slots in Active;apply in_map_iff in Active as[coordinate[<- MemberCoordinate]];reflexivity. }
   assert(Identity:caller_identityb(input_caller input)(output_allocation slot)=true).
   { rewrite(actual_original_active_slot_has_output_allocation _ _ _ _ _ _ _ _ _ focus slot Active).
     eapply caller_argument_allocation_member;[exact Contract|apply actual_original_focus_derives_output_argument]. }
   exists reference,source_raw,actual;split;[exact Outcome|];split;[exact Format|];split;[exact Source|];split.
   - rewrite(projected_floating_slot_is_actual _ _ _ _ Identity);exact(Every schedule final events Run Finished).
   - rewrite Budget;exact Bound. }
 assert(ReferenceTrace:reference_trace(source_contract_index target)(source_contract_memory target)
  (collective_memory(prepared_initial invocation))events(collective_memory final)).
 { pose proof(run_trace_reference_memory _ _ _ _ Run)as ActualTrace;rewrite Settings in ActualTrace;exact ActualTrace. }
 destruct(actual_complete_candidate_and_observed_slot_values_derive_numerical_outcome _ _ _ _ bound(session_admission _ session)
 (initialized_nested_site _ _ _ initialized)(initialized_nested_controls _ _ _ initialized)(initialized_nested_stores _ _ _ initialized)
 input focus(collective_memory(prepared_initial invocation))events(collective_memory final)(original_selected_limit_budget compiled_context input)
 Caller Global Projection ReferenceTrace Coverage Values)as[reference[Outcome Observation]].
 exists reference;split;[exact Outcome|];split.
 - intros slot Member.
   destruct(@source_context_limit_total _ _ _ _ compiled_context input slot Caller Member)as[budget[Evaluated Meaning]].
   unfold original_selected_limit_budget,numerical_recipe_value;rewrite Evaluated;eapply evaluated_numerical_recipe_nonnegative;exact Evaluated.
 - right;change(numerical_memory_observation(config_byte_order(source_contract_memory target))
   (compiled_nested_context_slots _ _ _ _ bound(session_admission _ session)(initialized_nested_site _ _ _ initialized)input)
   (original_selected_limit_budget compiled_context input)reference(owned_caller_projection(input_caller input)(collective_memory final))).
   rewrite Slots;exact Observation.
Qed.

Theorem checked_original_parallel_stage_numerically_refines {product_cap:half_product_cap}:forall target session bound
 (initialized:compiled_halfdot_initialization target session bound)lanes source
 (entry:(checked_original_parallel_entry (product_cap:=product_cap)) target session bound initialized lanes source),
 let compiled_context:=initialized_halfdot_context target session bound initialized in
 bound_numerical_policy _ _ _ _ _(initialized_halfdot_policy _ _ _ initialized)=SourceDotPolicy DotFP16->
 (checked_original_parallel_numerical_entry (product_cap:=product_cap)) _ _ _ _ _ _ entry->
 numerical_execution_refines(source_context_premise compiled_context)(source_context_order compiled_context)(source_context_slots compiled_context)(original_selected_limit_budget compiled_context)
 _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
 ((original_parallel_execution_stage (product_cap:=product_cap)) target session bound initialized lanes source((original_entry_candidate (product_cap:=product_cap)) _ _ _ _ _ _ entry)).
Proof.
 intros target session bound initialized lanes source entry compiled_context FP16 numerical input actual Caller _ Outcome.
 pose(candidate:=(original_entry_candidate (product_cap:=product_cap)) _ _ _ _ _ _ entry).
 pose(stage:=(original_parallel_owned_stage (product_cap:=product_cap)) target session bound initialized lanes source candidate).
 change(owned_stage_outcome _ _ _ _ _ _ _ _ stage input actual)in Outcome.
 destruct Outcome as[invocation[schedule[final[events[Prepared[Run[Finished Equivalent]]]]]]].
 assert(Preparation:owned_source_prepare _ _ _ _((parallel_candidate_preparation (product_cap:=product_cap)) _ _ _ _ _ _ candidate)input=Returned invocation)by exact Prepared.
 destruct((prepared_original_parallel_defines_complete_numerical_output (product_cap:=product_cap)) _ _ _ initialized lanes source entry FP16 numerical input invocation schedule final events
 Caller Preparation Run Finished)as[reference[Reference[Nonnegative Observation]]].
 assert(ResultEquivalent:byte_memory_equiv(owned_caller_projection(input_caller input)(collective_memory final))actual).
 { intros id;specialize(Equivalent id).
   assert(Retired:owned_stage_result_memory _ _ _ _ _ _ _ _ stage input final id=
    owned_caller_projection(input_caller input)(collective_memory final)id).
   { eapply owned_stage_result_retirement_frame;exact Prepared. }
   rewrite Retired in Equivalent;exact Equivalent. }
 exists reference;split;[exact Reference|];split;[exact Nonnegative|].
 destruct Observation as[Exact|Numerical].
 - left;eapply byte_memory_equiv_trans;[exact Exact|exact ResultEquivalent].
 - right;eapply numerical_observation_transport;[apply byte_memory_equiv_refl|exact ResultEquivalent|exact Numerical].
Qed.
