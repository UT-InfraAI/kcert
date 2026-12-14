From Kcert.Domains.halfdot Require Import ParallelPhaseReleasedWords ParallelPhaseCandidate CheckedParallelWorkerEntry.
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
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_original_parallel_parameters_are_immutable := (actual_original_parallel_parameters_are_immutable (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_entry := (parallel_candidate_entry (product_cap:=product_cap)).
Local Notation parallel_candidate_initial_facts := (parallel_candidate_initial_facts (product_cap:=product_cap)).
Local Notation parallel_candidate_post := (parallel_candidate_post (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Section ReleasedWords.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable entry:checked_original_parallel_entry target session bound initialized lanes source.
Let candidate:=original_entry_candidate _ _ _ _ _ _ entry.
Let preparation:=parallel_candidate_preparation _ _ _ _ _ _ candidate.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let site:=initialized_nested_site _ _ _ initialized.
Let controls:=initialized_nested_controls _ _ _ initialized.
Let syntax:=parallel_candidate_syntax _ _ _ _ _ _ candidate.
Let checked:=parallel_candidate_protocol _ _ _ _ _ _ candidate.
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
 (parallel_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(parallel_candidate_entry _ _ _ _ _ _ candidate)initial
 (half_dot_prefix(nested_dot_form _ _ _ _ site))checked fuel.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _(parallel_candidate_entry _ _ _ _ _ _ candidate))
 (realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _(parallel_candidate_entry _ _ _ _ _ _ candidate))
 (realized_owned_instances _ _ _ realization).
Theorem actual_original_capacity_derives_released_leader_memory:forall results selected released ordered,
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
 exact (@parallel_phase_derives_released_leader_memory target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) input focus Finite Global capabilities initial fuel).
Qed.
End ReleasedWords.

End CapacityProductCap.
