(** The actual admitted leader reads the exact published vector, executes
    the copied reduction, and reaches a store with the source value and index. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryTotality Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.correspondence Require Import ObservedParentFrames.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualValuePrefix.
From Kcert.Analyses.prefix Require Import StructuredPrefixSuccessfulFacts.
From Kcert.Analyses.correspondence Require Import CanonicalPostFactory CanonicalPostSyntax OwnedPostDispatch.
From Kcert.Analyses.contextual Require Import ContextualValueAdmission ContextualValueAdmissionTree.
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
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarrySetupAgreement IndependentCarryReductionEntry IndependentCarryReduction IndependentCarryReductionValues.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax NestedHalfDotSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarryReleasedVector IndependentCarrySetupOrigin.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep CanonicalBooleanCapacity CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Analyses.boolean Require Import RetainedCanonicalCapacity OwnedBooleanInitialContext OwnedBooleanInitialEnvironment OwnedBooleanEntryFactory OwnedBooleanDenseViews.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray ActualSetupPublicationBindings.
From Kcert.Domains.halfdot Require Import ReadonlyPreparedEvents.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section LeaderExecution.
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

Let data:=independent_front_reduction _ _ _ _ _ _ _ front.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Let ids:=independent_candidate_final_ids target session bound rows columns site.
Let reads:=independent_leader_partial_reads target session bound rows columns site source candidate.
Variable reduction_entry:checked_independent_reduction_entry target session bound rows columns site source candidate names.

Let lanes:=carry_site_lanes _ _ _ _ _ site.
Lemma independent_final_ids_count:length ids=lanes.
Proof.
 unfold ids,independent_candidate_final_ids;rewrite length_app,length_skipn.
 pose proof(carry_column_result_count _ _ _ _(decoded_carry_column_checked _ _ _(carry_site_column _ _ _ _ _ site)))as Count.
 change(length(carry_column_results(carry_decoded_program _ (carry_site_column _ _ _ _ _ site)))=lanes)%nat in Count.
 rewrite Count;pose proof(decoded_carry_tail_short _ _ _(carry_site_column _ _ _ _ _ site))as Short;lia.
Qed.
Lemma independent_store_indices_scope:
 Forall(fun id=>In id(inferred_scoped_support(independent_reduction_fragment data)))(independent_reduction_indices data).
Proof.
 pose proof(independent_front_coordinate_origin _ _ _ _ _ _ _ front)as Origin.
 change(propose_independent_candidate_coordinates target session bound rows columns site syntax data=Some coordinates)in Origin.
 unfold propose_independent_candidate_coordinates in Origin.
 destruct(independent_reduction_indices data)as[|index indices]eqn:Indices;[discriminate|];destruct indices;[|discriminate].
 destruct(parallel_writer_operands index(independent_reduction_prefix data))as[[left right]|]eqn:Operands;[|discriminate].
 rewrite <-Indices;eapply(independent_reduction_index_in_support data index left right);[exact Indices|exact Operands].
Qed.

Theorem actual_independent_leader_reduction:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)
 limits physical first memory view raws,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)memory
   (independent_reduction_worker_facts _ _ _ _ _ _ _ candidate)first->
 environments_agree_on(independent_parent_observations target session bound rows columns site)
   (independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)first->
 first(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32 view)->
 dense_owned_word_access(source_contract_index target)(source_contract_memory target)(physical_access_context physical)memory view(Z.of_nat lanes)->
 length raws=lanes->independent_fp32_bindings raws=
   independent_observation_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation++
   skipn(length(proposed_carry_tail_results(decoded_carry_column_proposal _ _ _(carry_site_column _ _ _ _ _ site))))
     (independent_observation_full _ _ _ _ _ _ _ _ _ _ _ _ _ observation)->
 (forall lane raw,nth_error raws lane=Some raw->initialized_word(source_contract_memory target)memory(view_allocation view)(4*Z.of_nat lane)raw/\
   value_well_formed(source_contract_index target)(Bits(Integer W32)raw))->
 exists leader_fuel final read_remaining loaded worker_remaining worker_store_parent source_remaining source_store_parent,
 eval_region_in_context leader_fuel(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)YieldExit[]
   (independent_expected_leader _ _ _ _ _ _ _ front)first memory=Returned([],final)/\
 eval_instruction_prefix leader_fuel(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)reads first memory=
   Returned(read_remaining,(loaded,memory))/\
 lookup_bindings loaded ids=Returned(independent_fp32_bindings raws)/\
 eval_instruction_prefix read_remaining(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)
   (independent_reduction_prefix data)loaded memory=Returned(worker_remaining,(worker_store_parent,memory))/\
 eval_region_in_context worker_remaining(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)YieldExit[]
   (RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))(RegionEnd YieldExit[]))
   worker_store_parent memory=Returned([],final)/\
 eval_instruction_prefix(independent_observation_reduction_fuel _ _ _ _ _ _ _ _ _ _ _ _ _ observation)(source_contract_index target)
   (source_contract_memory target)(carry_serial_context target)(independent_reduction_prefix data)
   (independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)(source_entry_before column_entry)=
   Returned(source_remaining,(source_store_parent,source_entry_before column_entry))/\
 eval_region_in_context source_remaining(source_contract_index target)(source_contract_memory target)(carry_serial_context target)YieldExit[]
   (RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))(RegionEnd YieldExit[]))
   source_store_parent(source_entry_before column_entry)=Returned([],source_entry_after column_entry)/\
 source_store_parent(independent_reduction_value data)=worker_store_parent(independent_reduction_value data)/\
 lookup_scalars source_store_parent(independent_reduction_indices data)=lookup_scalars worker_store_parent(independent_reduction_indices data)/\
 memory_initialized_extension memory final.
Proof.
 intros row column_entry observation limits physical first memory view raws Scope Context Model Shared View Dense Raws Values Words.
 pose(admitted:=contextual_value_tree_admission _ _ _ _ _ _(postrelease_yes_tree _ _ _ _ dispatch)).
 pose(leader_fuel:=N.to_nat(contextual_value_region_admission_budget _ _ _ _ _ _ admitted)).
 destruct(contextual_value_region_admission_total _ _ _ _ _ _ admitted(source_contract_memory target)(PhysicalContext limits physical)memory first memory
   leader_fuel Scope Context Model(memory_initialized_extension_refl _)(Nat.le_refl _))as[returned[final[Run[Defined Initialized]]]].
 assert(returned=[])by(inversion Defined;reflexivity);subst returned.
 change(eval_region_in_context leader_fuel(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)YieldExit[]
   (independent_front_leader _ _ _ _ _ _ _ front)first memory=Returned([],final))in Run.
 pose proof(independent_candidate_leader_origin _ _ _ _ _ _ _ candidate)as Leader.
 change(independent_front_leader _ _ _ _ _ _ _ front=independent_expected_leader _ _ _ _ _ _ _ front)in Leader;rewrite Leader in Run.
 pose proof Run as FullRun.
 unfold independent_expected_leader in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[read_remaining[loaded[read_memory[Reads Reduction]]]].
 destruct(actual_published_partial_vector_bindings lanes ids raws(protocol_partial_view_id syntax)(protocol_partial_view_id syntax+64)%nat
   (source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)memory first loaded read_remaining read_memory leader_fuel view
   (proj2(carry_site_lanes_range _ _ _ _ _ site))independent_final_ids_count Raws View Dense Words Reads)as[Loaded Memory];subst read_memory.
 assert(Entry:scoped_renamed_environment(fun id=>In id(inferred_scoped_support(independent_reduction_fragment data)))(fun id=>id)
   (independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)loaded).
 { eapply(actual_independent_loaded_reduction_entry target session bound rows columns site source candidate names reduction_entry
     (source_contract_index target)(source_contract_memory target)(carry_serial_context target)(PhysicalContext limits physical)
     (listed_memory(input_caller input))memory(independent_observation_after_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation)first
     (source_entry_before column_entry)memory leader_fuel read_remaining loaded memory(independent_fp32_bindings raws));
     [exact(independent_observation_tail_models _ _ _ _ _ _ _ _ _ _ _ _ _ observation)|exact Model|exact Shared| |exact Loaded|exact Reads].
   rewrite Values;exact(independent_observation_final_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ observation). }
 pose proof(independent_front_reduction_checked _ _ _ _ _ _ _ front)as Checked.
 change(eval_region_in_context read_remaining(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)YieldExit[]
   (carry_column_reduction column)loaded memory=Returned([],final))in Reduction.
 unfold column in Reduction;rewrite(independent_reduction_syntax _ _ _ Checked)in Reduction;unfold independent_reduction_source in Reduction.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Reduction)as[worker_remaining[worker_store_parent[worker_memory[WorkerPrefix WorkerStore]]]].
 pose proof(independent_observation_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ observation)as SourceReduction.
 rewrite(independent_reduction_syntax _ _ _ Checked)in SourceReduction;unfold independent_reduction_source in SourceReduction.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ SourceReduction)as[source_remaining[source_store_parent[source_memory[SourcePrefix SourceStore]]]].
 assert(SourceContext:check_execution_context(source_contract_index target)(carry_serial_context target)=Returned tt).
 { eapply Kcert.Analyses.readonly.ReadonlyPrefixAdmissionFacts.actual_region_context_checked;exact(independent_source_complete _ _ _ _ _ _ _ focus). }
 destruct(actual_independent_reduction_bindings _ _ _ Checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SourceContext Context Entry SourcePrefix WorkerPrefix)
   as[Same[SourceMemory WorkerMemory]];subst source_memory worker_memory.
 exists leader_fuel,final,read_remaining,loaded,worker_remaining,worker_store_parent,source_remaining,source_store_parent.
 split;[exact FullRun|];split;[exact Reads|];split;[exact Loaded|];split;[exact WorkerPrefix|];split;[exact WorkerStore|];
 split;[exact SourcePrefix|];split;[exact SourceStore|];split.
 - apply Same;apply independent_reduction_value_in_support.
 - split.
   + symmetry;rewrite <-(map_id(independent_reduction_indices data))at 1.
     eapply scoped_lookup_scalars;[exact Same|exact independent_store_indices_scope].
   + exact Initialized.
Qed.
End LeaderExecution.

End OutputProfile.
