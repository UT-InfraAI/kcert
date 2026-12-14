From Kcert.Domains.halfdot Require Import ParallelWorkerSetupCoordinates.
From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry ActualParallelWorkerEntry ParallelWorkerNumericalChecks ParallelPhaseActualCall.
(** Every actual setup retains the original root values, including zero-row controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation Invocation Interleaving Barrier ThreadStep Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Domains.halfdot Require Import DeferredEnvironmentFrame DeferredEnvironmentPool.
From Kcert.Analyses Require Import execution.SelectedCanonicalControl execution.ParallelCoordinateExecution prefix.PurePrefixPositiveAgreement execution.IterationFootprints admission.PairedPurePrefixAdmission publication.ActualOrdinaryPublicationFrame.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus mapping.RectangularLaneOwners admission.MappedCollectiveAdmission correspondence.CanonicalParallelParentAgreement halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PurePrefix.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts correspondence.OwnedScratchConstruction.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate OriginalParallelEntryFreshness OriginalParallelNumericalChecks ActualOriginalOwnedEntry OriginalParallelCallerBounds OriginalColumnInitialBaseFrame ActualOriginalColumnInputFrames.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialContext boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanDenseViews boolean.OwnedBooleanEntryFactory.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.RetainedCanonicalCapacity.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic ActualOwnedSourcePublicationArithmetic OriginalParallelControlBindings OriginalParallelSetupCoordinates.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockControl.
From Kcert.Domains.halfdot Require Import OriginalParallelActualCall.
From Kcert.Analyses Require Import boolean.OwnedBooleanCollectiveInitialization boolean.CheckedBooleanCollectiveAdmission collective.CheckedSelectedCanonicalPool.
From Kcert.Domains.halfdot Require Import CheckedSelectedCollectiveFrames OwnedBooleanEventSourceFactory.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Section RootBindings.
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
Let syntax:=phase_candidate_syntax _ _ _ _ _ _ candidate.
Let checked:=phase_candidate_protocol _ _ _ _ _ _ candidate.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable Finite:check_finite_memory(settings_memory settings)(input_caller input)=true.
Variable Global:caller_globalsb(input_caller input)=true.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(ordinary_source_arguments focus)declarations(realized_owned_instances _ _ _ realization).
Variable capabilities:barrier_capabilities.
Variable initial:barrier_state.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))(realized_owned_instances _ _ _ realization).
Let roles:=parallel_post_roles site syntax lanes.
Let operand_prefix:=half_dot_prefix(nested_dot_form _ _ _ _ site).
Let post_checked:=phase_candidate_post _ _ _ _ _ _ candidate.
Let row_coordinate physical:=gpu_identity_value physical GpuBlockId AxisY.
Let column_coordinate physical:=gpu_identity_value physical GpuBlockId AxisX.
Let coordinates physical:=selected_coordinate_bindings roles(row_coordinate physical)(ordinary_source_rows focus)(column_coordinate physical)(ordinary_source_columns focus).
Let P:=owned_boolean_environment_frame origin.
Local Notation Mixed:=(checked_boolean_collective_invariant settings(collective_memory initial)(phase_candidate_initial_facts _ _ _ _ _ _ candidate)
 (decoded_body(decoded_function_region kernel))operand_prefix syntax checked partial flag P origin lanes roles parameters operand_prefix post_checked).
Local Notation Selected:=(checked_selected_post_pool settings(phase_candidate_initial_facts _ _ _ _ _ _ candidate)
 (decoded_body(decoded_function_region kernel))operand_prefix syntax checked P roles parameters operand_prefix post_checked
 row_coordinate column_coordinate(ordinary_source_rows focus)(ordinary_source_columns focus)).
Theorem worker_reachable_selected_pool:
 serial_source_contract _ _ _ _(session_admission _ session)input->
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters(input_values input)operand_prefix)
 (view_allocation(ordinary_source_view focus))(fun block=>Z.of_N block)current event)->
 forall state,reachable_collective initial state->Selected state /\
 Forall(fun thread=>check_bound_launch_context(settings_limits settings)shape(thread_context(collective_thread thread))=Returned tt)(collective_threads state).
Proof.
 intros Caller Initialized EventRoles state Reach.
 assert(Signature:parameters=decoded_function_parameters(nested_source_kernel _ _ _ _ site))
 by exact(worker_parameters_are_immutable _ _ _ _ _ _ phase).
 assert(Attached:attach_arguments parameters(input_values input)=Returned(ordinary_source_arguments focus)).
 { rewrite Signature;exact(ordinary_source_attached focus). }
 assert(Owned:initialize_owned_invocation _ _ _ realization capabilities(decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned initial)
 by exact Initialized.
 assert(Contract:input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)
 (session_schema _ session)(input_values input)(input_caller input)).
 { destruct Caller as(values&entries&Same&Contract&Globals);subst input;rewrite Signature.
   rewrite <-(admitted_nested_selected_kernel _ _ _ _ bound(session_admission _ session)site);exact Contract. }
 destruct(initialized_owned_boolean_collective_invariants settings declarations(owned_candidate_scratch _ _ _ plan)(input_caller input)realization
 capabilities(decoded_body(decoded_function_region kernel))parameters(input_values input)(session_schema _ session)(ordinary_source_arguments focus)
 (phase_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(phase_candidate_entry _ _ _ _ _ _ candidate)
 initial operand_prefix checked roles operand_prefix post_checked Contract Attached Owned)as[Positive[Valid[Disjoint[Layouts InitialMixed]]]].
 assert(CompleteExtent:lanes=dimensions_volume(launch_block shape))by(unfold shape,original_parallel_shape,dimensions_volume;cbn;ring).
 assert(Ordinary:forall current,reachable_collective initial current->Mixed current).
 { intros current Current;eapply checked_boolean_collective_reachable;
   [reflexivity|reflexivity|reflexivity|reflexivity|exact CompleteExtent|exact Valid|exact InitialMixed|exact EventRoles|exact Current]. }
 assert(Boundaries:Forall(fun thread=>check_bound_launch_context(settings_limits settings)shape(thread_context(collective_thread thread))=Returned tt /\
 deferred_environment_boundary_for settings(protocol_setup syntax)origin coordinates(thread_context(collective_thread thread)))(collective_threads initial)).
 { apply Forall_forall;intros thread Member.
   destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned Member)
   as[participant[Thread[Owner[Bound Attributions]]]].
   subst thread;cbn[start_collective start_thread collective_thread thread_context seed_context];split;[exact Bound|].
   intros env History;unfold coordinates,row_coordinate,column_coordinate,roles.
   eapply(worker_setup_derives_selected_coordinates _ _ _ _ _ _ phase entry);
   [exact Caller|exact(bound_context_execution _ _ _ Bound)|exact Attributions|].
   assert(Origin:origin(participant_context participant)=participant_environment participant)by(apply actual_owned_boolean_origin;exact Attributions).
   change(eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)(participant_context participant))(protocol_setup syntax)(origin(participant_context participant))=Returned env)in History.
   rewrite Origin in History;exact History. }
 assert(Environment:deferred_environment_pool settings(protocol_setup syntax)(boolean_protocol_following syntax)origin coordinates initial).
 { apply Forall_forall;intros thread Member.
   destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned Member)
   as[participant[Thread[Owner[Bound Attributions]]]].
   subst thread;cbn[start_collective start_thread collective_thread thread_context thread_state seed_context seed_body seed_environment].
   assert(Origin:origin(participant_context participant)=participant_environment participant)by(apply actual_owned_boolean_origin;exact Attributions).
   change(deferred_environment_frame(source_contract_index target)(PhysicalContext(settings_limits settings)(participant_context participant))
    (protocol_setup syntax)(boolean_protocol_following syntax)(origin(participant_context participant))(coordinates(participant_context participant))
    (initial_thread_control(decoded_body(decoded_function_region kernel))(participant_environment participant))).
   rewrite <-Origin.
   assert(SourceSyntax:decoded_body(decoded_function_region kernel)=boolean_protocol_source syntax)by exact(protocol_source_identity _ _ _ _ _ _ checked).
   rewrite SourceSyntax.
   apply deferred_environment_frame_initial;exact(protocol_setup_pure_checked _ _ _ _ _ _ checked). }
 destruct(actual_owned_capacity_initial_metadata _ _ _ realization _ _ _ _ _ Owned)as[_[_[_ Empty]]].
 pose proof(checked_selected_collective_frames_reachable settings(collective_memory initial)(phase_candidate_initial_facts _ _ _ _ _ _ candidate)
 (decoded_body(decoded_function_region kernel))operand_prefix syntax checked partial flag P origin lanes roles parameters operand_prefix post_checked
 row_coordinate column_coordinate(ordinary_source_rows focus)(ordinary_source_columns focus)
 eq_refl eq_refl eq_refl eq_refl CompleteExtent initial state Empty Environment Boundaries Ordinary Reach)as Frames.
 split;[exact(proj1(proj2 Frames))|].
 apply Forall_forall;intros thread Member;exact(proj1(proj1(Forall_forall _ _)(proj2(proj2 Frames))thread Member)).
Qed.
End RootBindings.

End CapacityProductCap.
