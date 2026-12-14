From Kcert.Domains.halfdot Require Import ParallelWorkerSelectedPool.
From Kcert.Domains.halfdot Require Import ParallelWorkerSetupCoordinates.
From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry ActualParallelWorkerEntry ParallelWorkerNumericalChecks ParallelPhaseActualCall.
(** The prepared invocation supplies all shared launch and event evidence. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref KernelArguments StaticAttributions
 AttributedInvocation NormalizedInvocation Invocation Interleaving Barrier Trace Progress PhaseAdmission LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission collective.SingleBarrierCollective collective.IterationCollective collective.BlockPhaseConflicts.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames execution.SelectedCanonicalControl halfdot.SerialOutputFoldSourceFocus correspondence.OwnedScratchConstruction collective.BlockPoolConflicts correspondence.OriginalInputOutputEvents.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelCandidate OriginalParallelEntryFreshness ActualOriginalOwnedEntry ActualOriginalColumnInputFrames OriginalParallelPreparedEventRoles.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity.
From Kcert.Domains.halfdot Require Import OriginalParallelActualCall OriginalParallelNumericalChecks OriginalParallelCallerBounds OriginalParallelSelectedPool.
From Kcert.Analyses Require Import publication.CheckedSelectedCanonicalRelease collective.CheckedSelectedCanonicalPool.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots.
From Kcert.Spec.machine Require Import LaunchContext ByteEncoding AccessEvents OperationalCommutation.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Section ActualCall.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Variable entry:checked_parallel_worker_entry(product_cap:=product_cap)target session bound initialized lanes source phase.
Let candidate:=phase.
Let worker:=worker_entry_checked _ _ _ _ _ _ phase entry.
Let preparation:=phase_candidate_preparation _ _ _ _ _ _ candidate.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let site:=initialized_nested_site _ _ _ initialized.
Let controls:=initialized_nested_controls _ _ _ initialized.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable invocation:prepared_invocation.
Theorem prepared_worker_active_event_coverage:
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 checked_parallel_worker_numerical_entry(product_cap:=product_cap) _ _ _ _ _ _ phase->
 forall state,reachable_collective(prepared_initial invocation)state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 global_write_output_coverage(admitted_nested_active_slots focus)event.
Proof.
 intros Caller Prepared numerical state Reach selected next events event Step Member Write GlobalWrite.
 destruct(prepared_parallel_phase_constructs_actual_call _ _ _ _ _ _ phase input focus invocation Caller Prepared)
 as[Finite Global Contract Attached Initialized Phase Grid InitialSettings Projection Capabilities Roles].
 pose proof(Roles state Reach selected next events event Step Member)as Role.
 unfold owned_block_pool_event,owned_block_publication_event in Role.
 assert(Released:single_barrier_released(context_block(event_owner event))(collective_publications state)=true).
 { destruct(single_barrier_released(context_block(event_owner event))(collective_publications state))eqn:Released;[reflexivity|].
   destruct Role as[Read|Dense].
   - destruct Read as[[Domain Mode]Input];congruence.
   - destruct Dense as[Domain Rest];congruence. }
 rewrite Released in Role;destruct Role as[Leader[Read|[Scratch|Output]]].
 - destruct Read as[[Domain Mode]Input];congruence.
 - destruct Scratch as[Domain Mode];congruence.
 - destruct Output as[Domain[Mode[Allocation[Width Offset]]]].
   destruct(traced_advance_origin _ _ _ _ Step)as[thread[after[memory[observation[At[Local[Access[Next Events]]]]]]]].
   destruct observation as[actual|];rewrite Events in Member;cbn in Member;
    [destruct Member as[Same|Empty];[inversion Same;subst actual|contradiction]|contradiction].
   assert(Settings:collective_settings state=settings)by(rewrite(reachable_collective_settings _ _ Reach);exact InitialSettings).
   rewrite Settings in Access;unfold collective_access in Access.
   pose proof(proj2(thread_access_valid _ _ _ _ _ _ Access))as Owner.
   pose proof(worker_reachable_selected_pool _ _ _ _ _ _ phase entry input focus Finite Global
    (baseline_barriers(selected_contract target))(prepared_initial invocation)Caller Initialized Roles state Reach)as[Pool Bounds].
   pose proof(proj1(Forall_forall _ _)Bounds thread(nth_error_In _ _ At))as Bound.
   assert(ThreadReleased:single_barrier_released(block_of_thread thread)(collective_publications state)=true).
   { unfold block_of_thread;rewrite Owner in Released;exact Released. }
   pose proof(Pool thread(nth_error_In _ _ At)ThreadReleased)as Cap.
   assert(Active:selected_coordinate_bounds(gpu_identity_value(thread_context(collective_thread thread))GpuBlockId AxisY)(ordinary_source_rows focus)
    (gpu_identity_value(thread_context(collective_thread thread))GpuBlockId AxisX)(ordinary_source_columns focus)).
   { eapply checked_selected_released_event_bounds;[exact Cap|exact Access]. }
   destruct Active as[RowRange ColumnRange].
   set(physical:=thread_context(collective_thread thread))in *.
   assert(Shape:context_launch physical=shape)by exact(proj1(check_bound_launch_context_sound _ _ _ Bound)).
   assert(Pitch:ordinary_source_columns focus=original_parallel_columns _ _ _ initialized).
   { eapply actual_original_caller_has_checked_column_pitch;[exact Caller|exact(worker_numerical_column_pitch _ _ _ _ _ _ phase numerical)]. }
   assert(Linear:ordinary_source_columns focus*gpu_identity_value physical GpuBlockId AxisY+
    gpu_identity_value physical GpuBlockId AxisX=Z.of_N(context_block(physical_access_context physical))).
   { eapply physical_row_major_linear_block;[exact(bound_context_execution _ _ _ Bound)|rewrite Shape,Pitch;reflexivity|rewrite Shape;reflexivity]. }
   set(slot:=rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_columns focus)
    (gpu_identity_value physical GpuBlockId AxisY,gpu_identity_value physical GpuBlockId AxisX)).
   exists slot;split.
   + unfold slot,admitted_nested_active_slots,rectangular_source_slots;apply in_map_iff.
     exists(gpu_identity_value physical GpuBlockId AxisY,gpu_identity_value physical GpuBlockId AxisX);split;[reflexivity|].
     apply source_rectangular_active_membership;[exact(ordinary_source_rows_nonnegative focus)|pose proof(ordinary_source_columns_positive focus);lia|split;assumption].
   + unfold event_fits_floating_slot;split;[exact Allocation|];split.
     * unfold slot,rectangular_source_slot;cbn[output_offset fst snd floating_bytes].
       rewrite Offset,Owner.
       change(2*Z.of_N(context_block(physical_access_context physical))=
        0+2*(gpu_identity_value physical GpuBlockId AxisY*ordinary_source_columns focus+gpu_identity_value physical GpuBlockId AxisX)).
       rewrite <-Linear;ring.
     * pose proof(proj1(thread_access_valid _ _ _ _ _ _ Access))as Valid.
       destruct Valid as[a[Known[D[B[V[A[T[Well[Length Bytes]]]]]]]]].
       unfold slot,rectangular_source_slot;cbn[output_format floating_bytes];rewrite Width in Length;exact Length.
Qed.
End ActualCall.

End CapacityProductCap.
