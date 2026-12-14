From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate ActualParallelWorkerEntry.
(** Actual capacity claims construct readable release memory and leader slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation Invocation Interleaving Barrier ThreadStep Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding MemoryTotality Invocation StaticScratch AttributedInvocation.
From Kcert.Analyses Require Import publication.WaitingPublishedWords collective.CollectiveInitializationFrame publication.PublicationBindingFrame correspondence.CanonicalPostSyntax correspondence.CanonicalPostFactory publication.PublishedAdmissionUpgrade.
From Kcert.Domains.halfdot Require Import LeaderDecodedLoop.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import boolean.CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityLeaderSlots.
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
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic ActualOwnedSourcePublicationArithmetic.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section ReleasedWords.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Let candidate:=phase.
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
Variable fuel:nat.
Let evidence:=retained_capacity_result_evidence settings declarations(input_caller input)realization
 (decoded_body(decoded_function_region kernel))parameters(session_schema _ session)(ordinary_source_arguments focus)
 (phase_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(phase_candidate_entry _ _ _ _ _ _ candidate)initial
 (half_dot_prefix(nested_dot_form _ _ _ _ site))checked fuel.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))
 (realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))
 (realized_owned_instances _ _ _ realization).
Theorem parallel_phase_derives_released_leader_memory:forall results selected released ordered,
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 map capacity_result_index results=seq 0(length(collective_threads initial))->
 Forall evidence results->In selected results->reachable_collective initial released->
 exact_waiting_word_pool(settings_memory settings)(flat_map(canonical_capacity_claim_group partial flag)results)released->
 capacity_lane_order results(context_block(capacity_result_owner selected))(Z.to_nat lanes)ordered->
 let owner:=capacity_result_owner selected in
 dense_owned_word_access(source_contract_index target)(source_contract_memory target)owner(collective_memory released)(partial(context_block owner))lanes/\
 dense_owned_word_access(source_contract_index target)(source_contract_memory target)owner(collective_memory released)(flag(context_block owner))lanes/\
 published_dense_word_array(source_contract_index target)(source_contract_memory target)(collective_memory released)(partial(context_block owner))lanes/\
 published_dense_word_array(source_contract_index target)(source_contract_memory target)(collective_memory released)(flag(context_block owner))lanes/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)owner(collective_memory released)
 (canonical_post_upgraded_facts(boolean_protocol_final_facts _ _ _ _ _ _ checked)(parallel_post_roles site syntax lanes))(capacity_result_publication selected)/\
 leader_slots_from(source_contract_index target)(source_contract_memory target)(collective_memory released)(partial(context_block owner))(flag(context_block owner))0
 (map capacity_result_published ordered).
Proof.
 intros results selected released ordered Initialized Indices Evidence Selected Reach Claims Order owner.
 assert(Owned:initialize_owned_invocation _ _ _ realization capabilities(decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned initial)
 by exact Initialized.
 assert(Signature:parameters=decoded_function_parameters(nested_source_kernel _ _ _ _ site))
 by exact(worker_parameters_are_immutable _ _ _ _ _ _ phase).
 assert(Attached:attach_arguments parameters(input_values input)=Returned(ordinary_source_arguments focus)).
 { rewrite Signature;exact(ordinary_source_attached focus). }
 pose proof(proj1(Forall_forall _ _)Evidence selected Selected)as Retained.
 destruct Retained as(BeforeReach&OriginalAt&CurrentAt&History&SetupModels&Payload&Published&PublicationModels&SetupFrame&PublicationBindings&Raw&Boolean&Ledger).
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned(nth_error_In _ _ OriginalAt))
 as(participant&Thread&Owner&Bound&Attributions).
 assert(Physical:thread_context(collective_thread(capacity_result_original selected))=participant_context participant)by(rewrite Thread;reflexivity).
 assert(OwnerIdentity:owner=physical_access_context(participant_context participant))by(unfold owner,capacity_result_owner;rewrite Physical;reflexivity).
 assert(Extension:memory_initialized_extension(collective_memory initial)(collective_memory released))
 by(eapply actual_collective_reachable_initialized_extension;exact Reach).
 assert(InitialMemory:collective_memory initial=listed_memory(invocation_entries(input_caller input)(realized_owned_instances _ _ _ realization)))
 by exact(proj2(initialize_owned_invocation_memory _ _ _ realization _ _ _ _ _ Owned)).
 assert(InitializedMemory:memory_initialized_extension(listed_memory(invocation_entries(input_caller input)(realized_owned_instances _ _ _ realization)))(collective_memory released)).
 { rewrite <-InitialMemory;exact Extension. }
 destruct(actual_boolean_dense_owned_pair _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate)_
 (owned_candidate_scratch _ _ _ plan)realization _ _ Owner InitializedMemory)as[Partial[Flag[PartialSpace[FlagSpace Different]]]].
 rewrite <-OwnerIdentity in Partial,Flag.
 destruct(actual_owned_capacity_initial_metadata _ _ _ _ _ _ _ _ _ Owned)as[Valid[Settings[Capabilities Publications]]].
 assert(Extent:lanes=dimensions_volume(launch_block(settings_shape(collective_settings initial)))).
 { rewrite Settings;change(lanes=lanes*1*1);ring. }
 assert(Block:In(context_block owner)(map context_block(collective_owners(collective_threads initial))))
 by(apply in_map;unfold collective_owners,pool_owners;apply in_map_iff;
 exists(collective_thread(capacity_result_original selected));split;[reflexivity|apply in_map;exact(nth_error_In _ _ OriginalAt)]).
 assert(Originals:forall result,In result results->nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result)).
 { intros result Known;exact(proj1(proj2(proj1(Forall_forall _ _)Evidence result Known))). }
 assert(Values:forall result,In result results->floating_raw_valid Binary32(capacity_result_raw result)/\(capacity_result_flag result=0\/capacity_result_flag result=1)).
 { intros result Known;pose proof(proj1(Forall_forall _ _)Evidence result Known)as Facts.
   destruct Facts as(_&_&_&_&_&_&_&_&_&_&Value&BooleanValue&_);split;assumption. }
 destruct(actual_full_capacity_publishes_dense_arrays(source_contract_index target)(source_contract_memory target)
 initial released results partial flag lanes(context_block owner)Valid Extent Block Indices Originals Values Claims)as[PartialPublished FlagPublished].
 split;[exact Partial|];split;[exact Flag|];split;[exact PartialPublished|];split;[exact FlagPublished|];split.
 - destruct PublicationBindings as[PV[FV Tid]].
   eapply actual_published_owned_entry_models with
   (partial_old:=AdmissionFloatingView Binary32 lanes false true)(flag_old:=AdmissionView Store32 lanes false true).
   + exact(canonical_partial_not_flag _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ candidate)).
   + exact(canonical_partial_fact _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ candidate)).
   + exact(canonical_flag_fact _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ candidate)).
   + exact PV.
   + exact FV.
   + exact PublicationModels.
   + exact Extension.
   + exact Partial.
   + exact PartialPublished.
   + exact Flag.
   + exact FlagPublished.
 - eapply actual_lane_order_and_publication_claims_derive_leader_slots;[exact Order|exact Values|exact Claims].
Qed.
End ReleasedWords.
