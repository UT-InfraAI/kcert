(** Actual candidate writes cover only active source outputs, even when the
    runtime row count is smaller than the launched grid or zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeMemory RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep ThreadCorrespondence Interleaving Barrier Trace AccessEvents OperationalCommutation Progress PhaseAdmission OperationalConfluence.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses.execution Require Import SelectedCanonicalControl.
From Kcert.Analyses.correspondence Require Import CallerProjectionTraceFrames.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
From Kcert.Analyses.collective Require Import BlockPhaseConflicts SingleBarrierCollective IterationCollective.
From Kcert.Analyses.execution Require Import NoMemoryExecution.
From Kcert.Analyses.correspondence Require Import CanonicalPostCompletion.
From Kcert.Forms.distribute_carries Require Import IndependentCarryPublicationReads.
From Kcert.Domains.halfdot Require Import LaneCaptureInference.
From Kcert.Analyses.prefix Require Import PrefixExecution PrimitivePrefixControl PurePrefixHistory.
From Kcert.Analyses.correspondence Require Import CanonicalPostFactory OwnedPostDispatch.
From Kcert.Analyses.contextual Require Import ContextualValuePrefix ContextualValueControlAdmission.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Analyses.correspondence Require Import OwnedScratchConstruction.
From Kcert.Analyses.execution Require Import StructuredControlFrame.
From Kcert.Analyses.admission Require Import MappedCollectiveAdmission OwnedAttributionAdmission.
From Kcert.Analyses.mapping Require Import RectangularLaneOwners.
From Kcert.Analyses.publication Require Import WaitingPublishedWords BlockWordPublication.
From Kcert.Analyses.collective Require Import BlockPoolConflicts.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.collective Require Import CollectiveInitializationFrame CollectivePostReplay.
From Kcert.Analyses.publication Require Import PublicationBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarryReleasedVector IndependentCarrySetupOrigin IndependentCarryConstructedRelease IndependentCarryPostEntry IndependentCarryLeaderExecution IndependentCarryStoreOperands IndependentCarryReduction IndependentCarryReductionEntry.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarryConstructedLeader.
From Kcert.Analyses.correspondence Require Import ActualOrdinaryHalfCompletion ActualOwnedHalfStoreAddress.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySelectedPool.
From Kcert.Analyses.publication Require Import CheckedSelectedCanonicalRelease.
From Kcert.Analyses.collective Require Import CheckedSelectedCanonicalPool.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep CanonicalBooleanCapacity CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Analyses.boolean Require Import RetainedCanonicalCapacity OwnedBooleanInitialContext OwnedBooleanInitialEnvironment OwnedBooleanEntryFactory OwnedBooleanDenseViews.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray ActualSetupPublicationBindings.
From Kcert.Domains.halfdot Require Import ReadonlyPreparedEvents.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActiveCoverage.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let coordinates:=independent_front_coordinates _ _ _ _ _ _ _ front.
Let shape:=readonly_output_shape coordinates.
Let settings:=baseline_settings target shape.
Let preparation:=readonly_phase_preparation _ _ _ _ phase.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let initial_facts:=readonly_phase_initial_facts _ _ _ _ phase.
Let checked:=readonly_phase_protocol _ _ _ _ phase.
Let entry:=readonly_phase_entry _ _ _ _ phase.
Let extent:=readonly_output_extent coordinates.
Variable input:normalized_invocation_input.
Variable focus:independent_source_focus target session bound rows columns site input.
Variable invocation:prepared_invocation.
Variable call:independent_actual_call target session bound rows columns site source candidate input focus invocation.
Let Finite:=independent_call_finite _ _ _ _ _ _ _ _ _ _ _ call.
Let Global:=independent_call_globals _ _ _ _ _ _ _ _ _ _ _ call.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(independent_source_arguments _ _ _ _ _ _ _ focus)declarations(realized_owned_instances _ _ _ realization).
Let fuel:=N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked).
Let evidence:=independent_retained_evidence target session bound rows columns site source candidate input focus invocation call fuel.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let data:=independent_front_reduction _ _ _ _ _ _ _ front.
Let post_checked:=readonly_phase_post _ _ _ _ phase.
Let dispatch:=canonical_dispatch _ _ _ _ _ _ _ post_checked.
Variable reduction_entry:checked_independent_reduction_entry target session bound rows columns site source candidate names.

Theorem actual_independent_active_event_coverage:forall output,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->
 argument_view(input_values input)(readonly_output_position coordinates)=Some output->
 forall state,reachable_collective(prepared_initial invocation)state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 global_write_output_coverage
   (rectangular_source_slots owned_output_format(view_allocation output)0(independent_source_rows _ _ _ _ _ _ _ focus)columns)event.
Proof.
 intros output Caller Prepared Argument state Reach selected next events event Step Member Write GlobalWrite.
 destruct(readonly_output_prepared_events target session coordinates source phase input invocation Caller Prepared)
   as[Phase[view[Output[Width[GlobalOutput[Offset[Extents[Strides[Roles Inputs]]]]]]]]].
 assert(Same:view=output).
 { change(argument_view(input_values input)(readonly_output_position coordinates)=Some view)in Output;congruence. }
 subst view.
 pose proof(Roles state Reach selected next events event Step Member)as Role.
 unfold owned_block_pool_event,owned_block_publication_event in Role.
 assert(Released:single_barrier_released(context_block(event_owner event))(collective_publications state)=true).
 { destruct(single_barrier_released(context_block(event_owner event))(collective_publications state))eqn:Released;[reflexivity|].
   destruct Role as[Read|Dense];[destruct Read as[[Domain Mode]Input]|destruct Dense as[Domain Rest]];congruence. }
 rewrite Released in Role;destruct Role as[Leader[Read|[Scratch|OutputEvent]]].
 - destruct Read as[[Domain Mode]Input];congruence.
 - destruct Scratch as[Domain Mode];congruence.
 - destruct OutputEvent as[Domain[Mode[Allocation[EventWidth EventOffset]]]].
   destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   destruct observation as[actual|];rewrite Events in Member;cbn in Member;
     [destruct Member as[Same|Empty];[inversion Same;subst actual|contradiction]|contradiction].
   assert(Settings:collective_settings state=settings).
   { rewrite(reachable_collective_settings _ _ Reach);exact(independent_call_settings _ _ _ _ _ _ _ _ _ _ _ call). }
   rewrite Settings in Access;unfold collective_access in Access.
   pose proof(proj2(thread_access_valid _ _ _ _ _ _ Access))as Owner.
   destruct(actual_independent_reachable_selected_pool target session bound rows columns site source candidate input focus invocation call
     output Roles state Reach)as[Pool Bounds].
   pose proof(proj1(Forall_forall _ _)Bounds thread(nth_error_In _ _ At))as Bound.
   assert(ThreadReleased:single_barrier_released(block_of_thread thread)(collective_publications state)=true).
   { unfold block_of_thread;rewrite Owner in Released;exact Released. }
   pose proof(Pool thread(nth_error_In _ _ At)ThreadReleased)as Cap.
   assert(Active:selected_coordinate_bounds
     (gpu_identity_value(thread_context(collective_thread thread))GpuBlockId AxisY)(independent_source_rows _ _ _ _ _ _ _ focus)
     (gpu_identity_value(thread_context(collective_thread thread))GpuBlockId AxisX)columns).
   { eapply checked_selected_released_event_bounds;[exact Cap|exact Access]. }
   destruct Active as[RowRange ColumnRange].
   set(physical:=thread_context(collective_thread thread))in *.
   assert(Shape:context_launch physical=shape)by exact(proj1(check_bound_launch_context_sound _ _ _ Bound)).
   destruct(independent_candidate_coordinate_origin target session bound rows columns site _ _ _
     (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as(_&_&_&_&_&_&ShapeOrigin).
   change(shape=independent_candidate_shape(carry_site_lanes _ _ _ _ _ site)rows columns)in ShapeOrigin.
   assert(Linear:columns*gpu_identity_value physical GpuBlockId AxisY+gpu_identity_value physical GpuBlockId AxisX=
     Z.of_N(context_block(physical_access_context physical))).
   { eapply physical_row_major_linear_block;[exact(bound_context_execution _ _ _ Bound)|
       rewrite Shape,ShapeOrigin;reflexivity|rewrite Shape,ShapeOrigin;reflexivity]. }
   set(slot:=rectangular_source_slot owned_output_format(view_allocation output)0 columns
     (gpu_identity_value physical GpuBlockId AxisY,gpu_identity_value physical GpuBlockId AxisX)).
   exists slot;split.
   + unfold slot,rectangular_source_slots;apply in_map_iff.
     exists(gpu_identity_value physical GpuBlockId AxisY,gpu_identity_value physical GpuBlockId AxisX);split;[reflexivity|].
     apply source_rectangular_active_membership;[pose proof(independent_source_row_range _ _ _ _ _ _ _ focus);lia|
       pose proof(carry_site_columns_positive _ _ _ _ _ site);lia|split;assumption].
   + unfold event_fits_floating_slot;split;[exact Allocation|];split.
     * unfold slot,rectangular_source_slot;cbn[output_offset fst snd floating_bytes].
       rewrite EventOffset,Owner.
       change(owned_output_bytes*Z.of_N(context_block(physical_access_context physical))=
         0+owned_output_bytes*(gpu_identity_value physical GpuBlockId AxisY*columns+gpu_identity_value physical GpuBlockId AxisX)).
       rewrite <-Linear;ring.
     * pose proof(proj1(thread_access_valid _ _ _ _ _ _ Access))as Valid.
       destruct Valid as[a[Known[D[B[V[A[T[Well[Length Bytes]]]]]]]]].
       unfold slot,rectangular_source_slot;cbn[output_format floating_bytes];rewrite EventWidth,owned_output_storage_length in Length;exact Length.
Qed.
End ActiveCoverage.


End OutputProfile.
