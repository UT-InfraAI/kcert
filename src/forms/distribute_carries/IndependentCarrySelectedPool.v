(** Every reachable candidate state retains selected physical coordinates.
    This covers inactive blocks and callers with zero runtime rows. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.correspondence Require Import CanonicalPostFactory CanonicalPostSyntax.
From Kcert.Domains.halfdot Require Import DeferredEnvironmentFrame DeferredEnvironmentPool.
From Kcert.Analyses.execution Require Import SelectedCanonicalControl.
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
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarryReleasedVector IndependentCarrySetupOrigin IndependentCarrySetupAgreement IndependentCarrySetupCoordinates.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep CanonicalBooleanCapacity CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Analyses.boolean Require Import RetainedCanonicalCapacity OwnedBooleanInitialContext OwnedBooleanInitialEnvironment OwnedBooleanEntryFactory OwnedBooleanDenseViews.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray ActualSetupPublicationBindings.
From Kcert.Domains.halfdot Require Import ReadonlyPreparedEvents.
From Kcert.Analyses.boolean Require Import OwnedBooleanCollectiveInitialization CheckedBooleanBlockControl CheckedBooleanCollectiveAdmission.
From Kcert.Analyses.collective Require Import CheckedSelectedCanonicalPool.
From Kcert.Domains.halfdot Require Import CheckedSelectedCollectiveFrames.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SelectedPool.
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
Let initial:=prepared_initial invocation.
Let capabilities:=baseline_barriers(selected_contract target).
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let roles:=readonly_output_roles coordinates.
Let post_checked:=readonly_phase_post _ _ _ _ phase.
Let operand_prefix:=readonly_output_input_scope coordinates.
Let row_coordinate physical:=gpu_identity_value physical GpuBlockId AxisY.
Let column_coordinate physical:=gpu_identity_value physical GpuBlockId AxisX.
Let bindings physical:=selected_coordinate_bindings roles(row_coordinate physical)(independent_source_rows _ _ _ _ _ _ _ focus)(column_coordinate physical)columns.
Let P:=owned_boolean_environment_frame origin.
Local Notation Mixed:=(checked_boolean_collective_invariant settings(collective_memory initial)initial_facts
 (decoded_body(decoded_function_region kernel))operand_prefix syntax checked partial flag P origin extent roles parameters operand_prefix post_checked).
Local Notation Selected:=(checked_selected_post_pool settings initial_facts(decoded_body(decoded_function_region kernel))operand_prefix syntax checked P
 roles parameters operand_prefix post_checked row_coordinate column_coordinate(independent_source_rows _ _ _ _ _ _ _ focus)columns).

Theorem actual_independent_reachable_selected_pool:forall output,
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters(input_values input)operand_prefix)
   (view_allocation output)(fun block=>Z.of_N block)current event)->
 forall state,reachable_collective initial state->Selected state/\
 Forall(fun thread=>check_bound_launch_context(settings_limits settings)shape(thread_context(collective_thread thread))=Returned tt)(collective_threads state).
Proof.
 intros output EventRoles state Reach.
 pose proof(independent_call_contract _ _ _ _ _ _ _ _ _ _ _ call)as Contract.
 pose proof(independent_call_attached _ _ _ _ _ _ _ _ _ _ _ call)as Attached.
 pose proof(independent_call_initialized _ _ _ _ _ _ _ _ _ _ _ call)as Initialized.
 assert(Owned:initialize_owned_invocation _ _ _ realization capabilities(decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned initial)
   by exact Initialized.
 destruct(initialized_owned_boolean_collective_invariants settings declarations(owned_candidate_scratch _ _ _ plan)(input_caller input)realization
   capabilities(decoded_body(decoded_function_region kernel))parameters(input_values input)(session_schema _ session)(independent_source_arguments _ _ _ _ _ _ _ focus)
   initial_facts syntax extent entry initial operand_prefix checked roles operand_prefix post_checked Contract Attached Owned)
   as[Positive[Valid[Disjoint[Layouts InitialMixed]]]].
 pose proof(independent_candidate_roles_origin target session bound rows columns site source candidate)as Roles.
 change(roles=independent_candidate_post_roles target session bound rows columns site syntax(independent_front_reduction _ _ _ _ _ _ _ front))in Roles.
 assert(PartialIdentity:canonical_partial_id roles=protocol_partial_view_id syntax)by(rewrite Roles;reflexivity).
 assert(FlagIdentity:canonical_flag_id roles=protocol_flag_view_id syntax)by(rewrite Roles;reflexivity).
 assert(TidIdentity:canonical_tid_id roles=protocol_tid_id syntax)by(rewrite Roles;reflexivity).
 assert(Extent:extent=canonical_extent roles).
 { rewrite Roles;change(extent=Z.of_nat(carry_site_lanes _ _ _ _ _ site));exact(independent_candidate_extent_origin target session bound rows columns site _ _ _ (independent_front_coordinate_origin _ _ _ _ _ _ _ front)). }
 assert(CompleteExtent:extent=dimensions_volume(launch_block shape)).
 { pose proof(canonical_block_y _ _ _ _ _ _ _ post_checked)as Y;change(dim_y(launch_block shape)=1)in Y.
   pose proof(canonical_block_z _ _ _ _ _ _ _ post_checked)as Z;change(dim_z(launch_block shape)=1)in Z.
   pose proof(canonical_block_extent _ _ _ _ _ _ _ post_checked)as X;change(canonical_extent roles=dim_x(launch_block shape))in X.
   rewrite Extent;unfold dimensions_volume;rewrite Y,Z,<-X;ring. }
 assert(Ordinary:forall current,reachable_collective initial current->Mixed current).
 { intros current Current;eapply checked_boolean_collective_reachable;
   [exact PartialIdentity|exact FlagIdentity|exact TidIdentity|exact Extent|exact CompleteExtent|exact Valid|exact InitialMixed|exact EventRoles|exact Current]. }
 assert(Boundaries:Forall(fun thread=>check_bound_launch_context(settings_limits settings)shape(thread_context(collective_thread thread))=Returned tt/\
   deferred_environment_boundary_for settings(protocol_setup syntax)origin bindings(thread_context(collective_thread thread)))(collective_threads initial)).
 { apply Forall_forall;intros thread Member.
   destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned Member)
     as[participant[Thread[Owner[Bound Attributions]]]].
   subst thread;cbn[start_collective start_thread collective_thread thread_context seed_context];split;[exact Bound|].
   intros env History;unfold bindings,row_coordinate,column_coordinate,roles.
   eapply actual_independent_setup_derives_selected_coordinates;
     [exact(bound_context_execution _ _ _ Bound)|exact Attributions|].
   assert(Origin:origin(participant_context participant)=participant_environment participant)by(apply actual_owned_boolean_origin;exact Attributions).
   change(eval_pure_prefix(source_contract_index target)(PhysicalContext(settings_limits settings)(participant_context participant))
     (protocol_setup syntax)(origin(participant_context participant))=Returned env)in History.
   rewrite Origin in History;exact History. }
 assert(Environment:deferred_environment_pool settings(protocol_setup syntax)(boolean_protocol_following syntax)origin bindings initial).
 { apply Forall_forall;intros thread Member.
   destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned Member)
     as[participant[Thread[Owner[Bound Attributions]]]].
   subst thread;cbn[start_collective start_thread collective_thread thread_context thread_state seed_context seed_body seed_environment].
   assert(Origin:origin(participant_context participant)=participant_environment participant)by(apply actual_owned_boolean_origin;exact Attributions).
   change(deferred_environment_frame(source_contract_index target)(PhysicalContext(settings_limits settings)(participant_context participant))
     (protocol_setup syntax)(boolean_protocol_following syntax)(origin(participant_context participant))(bindings(participant_context participant))
     (initial_thread_control(decoded_body(decoded_function_region kernel))(participant_environment participant))).
   rewrite <-Origin.
   assert(SourceSyntax:decoded_body(decoded_function_region kernel)=boolean_protocol_source syntax)by exact(protocol_source_identity _ _ _ _ _ _ checked).
   rewrite SourceSyntax.
   apply deferred_environment_frame_initial;exact(protocol_setup_pure_checked _ _ _ _ _ _ checked). }
 destruct(actual_owned_capacity_initial_metadata _ _ _ realization _ _ _ _ _ Owned)as[_[_[_ Empty]]].
 pose proof(checked_selected_collective_frames_reachable settings(collective_memory initial)initial_facts
   (decoded_body(decoded_function_region kernel))operand_prefix syntax checked partial flag P origin extent roles parameters operand_prefix post_checked
   row_coordinate column_coordinate(independent_source_rows _ _ _ _ _ _ _ focus)columns
   PartialIdentity FlagIdentity TidIdentity Extent CompleteExtent initial state Empty Environment Boundaries Ordinary Reach)as Frames.
 split;[exact(proj1(proj2 Frames))|].
 apply Forall_forall;intros thread Member;exact(proj1(proj1(Forall_forall _ _)(proj2(proj2 Frames))thread Member)).
Qed.
End SelectedPool.

End OutputProfile.
