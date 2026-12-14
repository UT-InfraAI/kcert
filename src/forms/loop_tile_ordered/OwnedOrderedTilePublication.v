(** Canonical capacity assembly invokes the finite participant constructor.
    Each actual local result remains linked to its source prefix and wait slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace Progress FiniteMemory KernelArguments StaticScratch StaticAttributions AttributedInvocation LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission collective.CollectiveInitializationFrame prefix.PurePrefix admission.PrimitivePrefixAdmissionControl correspondence.OwnedScratchConstruction publication.WaitingPublishedWords collective.SingleBarrierCollective.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanDenseViews.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication boolean.CanonicalBooleanArrivalClaims boolean.OwnedBooleanCapacityStep.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
Import ListNotations.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.OwnedBooleanInitialContext.
From Kcert.Analyses Require Import vector.LanePublicationControl.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialControl publication.OwnedPairedPublication.
From Kcert.Analyses Require Import execution.AttributedControlInitialization publication.PairedPublicationFrontier collective.CollectivePostReplay.
From Kcert.Spec.machine Require Import MemoryTotality ThreadCorrespondence.
From Kcert.Forms.loop_tile_ordered Require Import Checked.
Section Capacity.
Variable settings:interleaving_settings.
Variable declarations:list static_attribution.
Variable plan:owned_workgroup_plan settings declarations.
Variable caller:list allocation_entry.
Variable realization:owned_scratch_realization settings declarations caller.
Variable capabilities:barrier_capabilities.
Variable source:structured_region.
Variable parameters:list(nat*runtime_type).
Variable values:list runtime_binding.
Variable schema:input_contract_schema.
Variable arguments:list kernel_argument.
Variable initial_facts:admission_facts.
Variable syntax:boolean_block_protocol_syntax.
Variable extent:Z.
Variable entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent.
Variable initial:barrier_state.
Variable operand_prefix:list structured_instruction.
Variable checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))initial_facts source operand_prefix syntax.
Variable inputs:list nat.
Variable output:nat.
Variable slot:N->Z.
Variable fuel:nat.
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller.
Hypothesis Attached:attach_arguments parameters values=Returned arguments.
Hypothesis Initialized:initialize_owned_invocation _ _ _ realization capabilities source parameters values=Returned initial.
Hypothesis Capabilities:barrier_capabilities_check capabilities=true.
Hypothesis Budget:(N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)<=fuel)%nat.
Hypothesis Roles:forall current,reachable_collective initial current->forall selected next events event,traced_action(AdvanceThread selected)current=Returned(next,events)->
 In(MemoryEvent event)events->Kcert.Analyses.collective.BlockPoolConflicts.owned_block_pool_event inputs output slot current event.
Local Definition origin:=owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization).
Local Definition partial owner:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)owner.
Local Definition flag owner:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)owner.
Variable changed:structured_region.
Variable second_initial:barrier_state.
Hypothesis InitialPair:initialized_control_pair source changed initial second_initial.
Variable bound width:nat.
Variable stride:Z.
Variable local_candidate:structured_instruction.
Variable local_checked:checked_ordered_tile_local(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))bound width stride(boolean_protocol_local syntax)local_candidate.
Hypothesis Changed:changed=fold_right RegionDo(RegionDo local_candidate(boolean_protocol_suffix syntax))(protocol_setup syntax).
Theorem actual_owned_tiled_publication_prefix:forall original candidate setup_env publication_env memory final_memory,
 In original(collective_threads initial)->initial_control_pair source changed original candidate->
 memory_initialized_extension(collective_memory initial)memory->
 let physical:=thread_context(collective_thread original)in
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)
 (protocol_setup syntax)(origin physical)=Returned setup_env->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)(collective_memory initial)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))setup_env->
 ordinary_boolean_publication_evidence(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 syntax setup_env memory fuel(partial(block_of_thread original))(flag(block_of_thread original))(Z.of_N(context_thread(physical_access_context physical)))->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (thread_state(collective_thread original))memory(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)publication_env)final_memory->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)physical)
 (thread_state(collective_thread candidate))memory(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)publication_env)final_memory.
Proof.
 intros original candidate setup_env publication_env memory final_memory Member Related Extension physical History Models Evidence Full.
 pose proof(owned_boolean_member_initial_control _ _ _ realization _ _ _ _ _ _ _ Attached Initialized Member)as SourceControl.
 fold physical in SourceControl;fold(origin physical)in SourceControl.
 pose proof SourceControl as OriginalControl.
 destruct Related as[context[environment[Old New]]].
 assert(Physical:physical=context)by(unfold physical;rewrite Old;reflexivity).
 rewrite Old in OriginalControl;cbn[nonwaiting_thread collective_thread thread_state]in OriginalControl.
 assert(Environment:environment=origin physical)by(injection OriginalControl as Same;exact Same).
 rewrite New;cbn[nonwaiting_thread collective_thread thread_state];rewrite Environment,Changed.
 rewrite SourceControl,(protocol_source_identity _ _ _ _ _ _ checked)in Full.
 pose proof(actual_owned_boolean_static_contexts settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial Attached Initialized)as StaticPool.
 destruct(proj1(Forall_forall _ _)StaticPool original Member)as[Bound[Scope Rest]].
 assert(Context:check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)=Returned tt).
 { eapply Kcert.Analyses.admission.MappedCollectiveAdmission.bound_context_execution;exact Bound. }
 destruct Evidence as(lower&upper&delta&initial_values&raw&valid&local&waiting&written&Lower&Upper&Stride&Initial&LowerRange&UpperRange&StrideRange&Execute&RestEvidence).
 eapply(checked_ordered_tile_full_publication_prefix(launch_index_width(settings_limits settings))(launch_context_scope(settings_shape settings))
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))bound width stride(boolean_protocol_local syntax)local_candidate local_checked
 (settings_memory settings)(PhysicalContext(settings_limits settings)physical)(collective_memory initial)(origin physical)setup_env(protocol_setup syntax)
 memory fuel(N.to_nat(contextual_instruction_budget _ _ _ _(tile_checked_admission _ _ _ _ _ _ _ _ local_checked)))local ReturnExit[](boolean_protocol_suffix syntax)FinishThread
 ReturnExit[](protocol_barrier syntax)[](protocol_post syntax)publication_env FinishThread final_memory);
 try eassumption.
 - apply Nat.le_refl.
 - exact(protocol_setup_pure_checked _ _ _ _ _ _ checked).
Qed.
Theorem actual_owned_tiled_publication_common_cut:
 exists cut,reachable_collective initial cut /\reachable_collective second_initial cut.
Proof.
 eapply(actual_owned_paired_publication_common_cut settings declarations plan caller realization capabilities source parameters values schema arguments initial_facts syntax extent entry initial operand_prefix checked inputs output slot fuel
 Contract Attached Initialized Capabilities Budget Roles changed second_initial InitialPair).
 exact actual_owned_tiled_publication_prefix.
Qed.
End Capacity.
