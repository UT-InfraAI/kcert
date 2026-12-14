(** The released lane-zero worker executes its admitted guard and enters
    the actual copied leader body with source-compatible reduction inputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryTotality Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.correspondence Require Import ObservedParentFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualValuePrefix.
From Kcert.Analyses.prefix Require Import StructuredPrefixSuccessfulFacts.
From Kcert.Analyses.correspondence Require Import CanonicalPostFactory CanonicalPostSyntax OwnedPostDispatch.
From Kcert.Analyses.publication Require Import PublishedAdmissionUpgrade.
From Kcert.Analyses.contextual Require Import ContextualValueControlAdmission.
From Kcert.Analyses.prefix Require Import ScalarPrefixProvenance.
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
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarrySetupAgreement IndependentCarryReductionEntry IndependentCarryReleasedVector IndependentCarrySetupOrigin.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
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
Section PostEntry.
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
Let post_roles:=readonly_output_roles coordinates.
Let post_checked:=readonly_phase_post _ _ _ _ phase.
Let dispatch:=canonical_dispatch _ _ _ _ _ _ _ post_checked.
Variable fuel:nat.
Let evidence:=independent_retained_evidence target session bound rows columns site source candidate input focus invocation call fuel.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).

Theorem actual_independent_retained_context:forall result,evidence result->
 let physical:=thread_context(collective_thread(capacity_result_original result))in
 check_bound_launch_context(settings_limits settings)shape physical=Returned tt/\
 launch_context_scope shape(PhysicalContext(settings_limits settings)physical)/\
 check_execution_context(source_contract_index target)(PhysicalContext(settings_limits settings)physical)=Returned tt.
Proof.
 intros result Evidence physical.
 destruct Evidence as(BeforeReach&OriginalAt&Rest).
 pose proof(independent_call_initialized _ _ _ _ _ _ _ _ _ _ _ call)as Initialized.
 assert(Owned:initialize_owned_invocation _ _ _ realization(baseline_barriers(selected_contract target))
   (decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned(prepared_initial invocation))by exact Initialized.
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _
   (independent_call_attached _ _ _ _ _ _ _ _ _ _ _ call)Owned(nth_error_In _ _ OriginalAt))
   as(participant&Thread&Owner&Bound&Binding).
 assert(Physical:physical=participant_context participant)by(unfold physical;rewrite Thread;reflexivity).
 rewrite <-Physical in Bound;split;[exact Bound|];split.
 - exists(settings_limits settings),physical;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ Bound))].
 - exact(bound_context_execution _ _ _ Bound).
Qed.

Lemma independent_post_scratch_identities:
 canonical_partial_id post_roles=protocol_partial_view_id syntax/\
 canonical_flag_id post_roles=protocol_flag_view_id syntax/\canonical_extent post_roles=extent.
Proof.
 pose proof(independent_candidate_roles_origin target session bound rows columns site source candidate)as Roles.
 change(post_roles=independent_candidate_post_roles target session bound rows columns site syntax(independent_front_reduction _ _ _ _ _ _ _ front))in Roles.
 rewrite Roles.
 split;[reflexivity|];split;[reflexivity|].
 change(Z.of_nat(carry_site_lanes _ _ _ _ _ site)=extent);symmetry;exact(independent_candidate_extent_origin target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front)).
Qed.

Theorem actual_independent_post_entry:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 result released guard_fuel,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->evidence result->
 let physical:=thread_context(collective_thread(capacity_result_original result))in
 let block:=Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)in
 capacity_result_owner result={|context_block:=block;context_thread:=0%N|}->
 reachable_collective(prepared_initial invocation)released->
 dense_owned_word_access(source_contract_index target)(source_contract_memory target)(physical_access_context physical)(collective_memory released)(partial block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))->
 published_dense_word_array(source_contract_index target)(source_contract_memory target)(collective_memory released)(partial block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))->
 dense_owned_word_access(source_contract_index target)(source_contract_memory target)(physical_access_context physical)(collective_memory released)(flag block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))->
 published_dense_word_array(source_contract_index target)(source_contract_memory target)(collective_memory released)(flag block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))->
 (N.to_nat(contextual_prefix_budget _ _ _ _(postrelease_prefix_certificate _ _ _ _ dispatch))<=guard_fuel)%nat->
 exists remaining after,
 eval_instruction_prefix guard_fuel(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
   (postrelease_prefix _ _ _ _ dispatch)(capacity_result_publication result)(collective_memory released)=Returned(remaining,(after,collective_memory released))/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)(collective_memory released)
   (independent_reduction_worker_facts _ _ _ _ _ _ _ candidate)after/\
 environments_agree_on(independent_parent_observations target session bound rows columns site)
   (independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)after/\
 after(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32(partial block))/\
 thread_execution(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
   (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication result)FinishThread)(collective_memory released)
   (ThreadRunning YieldExit[](independent_expected_leader _ _ _ _ _ _ _ front)after
     (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)after)FinishThread))(collective_memory released).
Proof.
 intros row column_entry observation result released guard_fuel Row Column Evidence physical block Owner Reach PartialDense PartialPublished FlagDense FlagPublished Budget.
 destruct Evidence as(BeforeReach&OriginalAt&CurrentAt&History&SetupModels&Payload&Publication&PublicationModels&SetupFrame&PublicationBindings&Raw&Boolean&Ledger).
 pose proof(independent_call_attached _ _ _ _ _ _ _ _ _ _ _ call)as Attached.
 pose proof(independent_call_initialized _ _ _ _ _ _ _ _ _ _ _ call)as Initialized.
 assert(Owned:initialize_owned_invocation _ _ _ realization(baseline_barriers(selected_contract target))
   (decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned(prepared_initial invocation))by exact Initialized.
 pose proof(nth_error_In _ _ OriginalAt)as Member.
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned Member)
   as(participant&Thread&ParticipantOwner&Bound&Binding).
 assert(Physical:physical=participant_context participant)by(unfold physical;rewrite Thread;reflexivity).
 rewrite <-Physical in Bound.
 assert(Context:check_execution_context(source_contract_index target)(PhysicalContext(settings_limits settings)physical)=Returned tt)
   by exact(bound_context_execution _ _ _ Bound).
 assert(Scope:launch_context_scope shape(PhysicalContext(settings_limits settings)physical)).
 { exists(settings_limits settings),physical;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ Bound))]. }
 assert(Origin:origin physical=participant_environment participant).
 { unfold origin;rewrite Physical;eapply actual_owned_boolean_origin;exact Binding. }
 assert(OriginBinding:bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations
   (realized_owned_instances _ _ _ realization)(physical_access_context physical)=Returned(origin physical)).
 { rewrite Origin,Physical;exact Binding. }
 assert(Coordinates:source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY/\
   source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX).
 { destruct(independent_candidate_coordinate_origin target session bound rows columns site _ _ _
     (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as(_&_&_&_&_&_&Shape).
   change(shape=independent_candidate_shape(carry_site_lanes _ _ _ _ _ site)rows columns)in Shape.
   assert(ShapeBound:check_bound_launch_context(settings_limits settings)(independent_candidate_shape(carry_site_lanes _ _ _ _ _ site)rows columns)physical=Returned tt)
     by(rewrite <-Shape;exact Bound).
   destruct(independent_source_reached_ranges target session bound rows columns site input focus row column_entry Row Column)as[RowRange ColumnRange].
   pose proof(independent_source_row_range _ _ _ _ _ _ _ focus)as Rows.
   assert(Block:context_block(physical_access_context physical)=block)by(change(context_block(capacity_result_owner result)=block);rewrite Owner;reflexivity).
   destruct(checked_rectangular_block_owner_has_source_coordinates _ columns rows(Z.of_nat(carry_site_lanes _ _ _ _ _ site))physical (source_entry_index(focused_source_row_entry row))(source_entry_index column_entry)ShapeBound ltac:(lia)ColumnRange Block)as[RC CC].
   split;symmetry;assumption. }
 destruct Coordinates as[RowCoordinate ColumnCoordinate].
 pose proof(actual_owned_member_setup_has_publication_bindings settings declarations(owned_candidate_scratch _ _ _ plan)(input_caller input)realization
   (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)(session_schema _ session)
   (independent_source_arguments _ _ _ _ _ _ _ focus)initial_facts syntax extent entry(prepared_initial invocation)(readonly_output_input_scope coordinates)
   checked(capacity_result_original result)(capacity_result_setup result)Attached Owned Member History SetupModels)as SetupBindings.
 destruct SetupBindings as[SetupPartial[SetupFlag Tid]].
 fold physical in Tid;change(capacity_result_setup result(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(capacity_result_owner result))))))in Tid.
 rewrite Owner in Tid;cbn[context_thread Z.of_N]in Tid.
 destruct PublicationBindings as[PartialBinding[FlagBinding PublicationTid]].
 change(capacity_result_publication result(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32(partial(context_block(capacity_result_owner result)))))in PartialBinding.
 change(capacity_result_publication result(protocol_flag_view_id syntax)=Some(MemrefBinding(flag(context_block(capacity_result_owner result)))))in FlagBinding.
 rewrite Owner in PartialBinding,FlagBinding;cbn[context_block]in PartialBinding,FlagBinding.
 pose proof(actual_collective_reachable_initialized_extension _ _ Reach)as Extension.
 destruct independent_post_scratch_identities as[PartialId[FlagId ExtentId]].
 assert(Extent:extent=Z.of_nat(carry_site_lanes _ _ _ _ _ site))by(exact(independent_candidate_extent_origin target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))).
 assert(Upgraded:admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory released)(canonical_post_upgraded_facts(boolean_protocol_final_facts _ _ _ _ _ _ checked)post_roles)(capacity_result_publication result)).
 { unfold canonical_post_upgraded_facts;rewrite PartialId,FlagId,ExtentId,Extent.
   eapply actual_published_owned_entry_models with(partial_old:=AdmissionFloatingView Binary32(Z.of_nat(carry_site_lanes _ _ _ _ _ site))false true)(flag_old:=AdmissionView Store32(Z.of_nat(carry_site_lanes _ _ _ _ _ site))false true).
   - rewrite <-PartialId,<-FlagId;exact(canonical_partial_not_flag _ _ _ _ _ _ _ post_checked).
   - pose proof(canonical_partial_fact _ _ _ _ _ _ _ post_checked)as Fact;change(admission_lookup(boolean_protocol_final_facts _ _ _ _ _ _ checked)(canonical_partial_id post_roles)=
       Some(AdmissionFloatingView Binary32(canonical_extent post_roles)false true))in Fact;rewrite PartialId,ExtentId,Extent in Fact;exact Fact.
   - pose proof(canonical_flag_fact _ _ _ _ _ _ _ post_checked)as Fact;change(admission_lookup(boolean_protocol_final_facts _ _ _ _ _ _ checked)(canonical_flag_id post_roles)=
       Some(AdmissionView Store32(canonical_extent post_roles)false true))in Fact;rewrite FlagId,ExtentId,Extent in Fact;exact Fact.
   - exact PartialBinding.
   - exact FlagBinding.
   - exact PublicationModels.
   - exact Extension.
   - exact PartialDense.
   - exact PartialPublished.
   - exact FlagDense.
   - exact FlagPublished. }
 destruct(actual_checked_postrelease_dispatch _ _ _ _ dispatch(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
   (collective_memory released)(capacity_result_publication result)(collective_memory released)guard_fuel Scope Context Upgraded
   (memory_initialized_extension_refl _)Budget)as[remaining[after[bits[active[Guard[Lookup[Active[Execute Control]]]]]]]].
 assert(TrueGuard:after(canonical_condition_id post_roles)=Some(ScalarBinding(Bits(Integer W1)1))).
 { eapply(actual_independent_active_leader_guard target session bound rows columns site source candidate names input focus row column_entry observation
     (settings_limits settings)physical(realized_owned_instances _ _ _ realization)(origin physical)(capacity_result_setup result)(capacity_result_publication result)
     (collective_memory released)guard_fuel remaining after(collective_memory released));
     [exact Row|exact Column|exact RowCoordinate|exact ColumnCoordinate|exact Context|exact OriginBinding|exact History|exact Tid|exact SetupFrame|].
   change(eval_instruction_prefix guard_fuel(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
     (canonical_guard_prefix post_roles)(capacity_result_publication result)(collective_memory released)=Returned(remaining,(after,collective_memory released))).
   pose proof(canonical_guard_syntax _ _ _ _ _ _ _ post_checked)as Guards.
   change(postrelease_prefix _ _ _ _ dispatch=canonical_guard_prefix post_roles)in Guards;rewrite <-Guards;exact Guard. }
 pose proof(canonical_condition_syntax _ _ _ _ _ _ _ post_checked)as Condition.
 change(postrelease_condition _ _ _ _ dispatch=canonical_condition_id post_roles)in Condition;rewrite Condition in Lookup.
 apply lookup_scalar_actual_binding in Lookup;rewrite TrueGuard in Lookup;injection Lookup as Equal;subst bits.
 cbn[Z.eqb]in Active;subst active.
 assert(WorkerModel:admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory released)(independent_reduction_worker_facts _ _ _ _ _ _ _ candidate)after).
 { destruct(contextual_value_prefix_facts_after_success _ _ _ _(postrelease_prefix_certificate _ _ _ _ dispatch)
     _ _ _ _ _ _ _ _ _ Scope Context Upgraded(memory_initialized_extension_refl _)Guard)as[Model InitializedAfter];exact Model. }
 pose proof(actual_independent_setup_parent_agreement target session bound rows columns site source candidate names input focus row column_entry observation
   (settings_limits settings)physical(realized_owned_instances _ _ _ realization)(origin physical)(capacity_result_setup result)
   Row Column RowCoordinate ColumnCoordinate Context OriginBinding History)as Agreement.
 assert(Shared:environments_agree_on(independent_parent_observations target session bound rows columns site)
   (independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)after).
 { eapply actual_admitted_parent_extensions_agree;[exact(independent_observation_parent_models _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|exact Agreement| |].
   - intros id value Known;eapply instruction_prefix_preserves_existing;[exact(independent_observation_tail_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|].
     eapply bind_runtime_values_preserves_existing;[exact(independent_observation_bind _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|exact Known].
   - intros id value Known;eapply instruction_prefix_preserves_existing;[exact Guard|apply SetupFrame;exact Known]. }
 exists remaining,after;split;[exact Guard|];split;[exact WorkerModel|];split;[exact Shared|];split.
 - eapply instruction_prefix_preserves_existing;[exact Guard|exact PartialBinding].
 - change(thread_execution(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
     (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication result)FinishThread)(collective_memory released)
     (ThreadRunning YieldExit[](independent_front_leader _ _ _ _ _ _ _ front)after
     (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)after)FinishThread))(collective_memory released))in Execute.
   pose proof(independent_candidate_leader_origin _ _ _ _ _ _ _ candidate)as Leader.
   change(independent_front_leader _ _ _ _ _ _ _ front=independent_expected_leader _ _ _ _ _ _ _ front)in Leader.
   rewrite Leader in Execute;exact Execute.
Qed.
End PostEntry.

End OutputProfile.
