(** A shared consumer connects a prefix law to actual prepared launches.
    Transformation modules construct the local law inside the compiler. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding SequenceAdmission StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep KernelArguments StaticAttributions
 Interleaving Barrier Invocation AttributedInvocation NormalizedInvocation PhaseAdmission Trace Progress MemoryEquivalence CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl base.ContractArguments memory.InferredWriteOrigins collective.CollectiveStructuredFrame collective.CollectiveRetainedDescriptorFrames rewrite.AttributedRootReplacement base.BoundedEnvironment fusion.FusedSetupFrames coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization prefix.MatchedPrefixInitialization collective.MatchedPrefixPool fusion.FusedAdmittedPrefix collective.CollectivePostReplay prefix.InferredPrefixTrail prefix.PendingPrefixInitialization prefix.PreparedPrefixChecks prefix.CompletePrefixRewrite contextual.ContextualAdmission prefix.CheckedPrefixReplacement collective.CollectiveInitializationFrame.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedInvocationInitialization CoalescedPreparedSimulation CoarsenedPreparedMemory FusedPreparedInitialization OwnedReadonlyViewInference PreparedPrefixPreparation.
From Kcert.Analyses Require Import admission.ArgumentAdmission admission.OwnedAttributionAdmission admission.MappedCollectiveAdmission scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext scheduling.ScopedObservedPaths.
From Kcert.Framework Require Import PreparedPrefixTransport.
From Kcert.Forms.loop_tile_ordered Require Import PreparedPrefixEntryFacts.
From Kcert.Analyses Require Import prefix.MatchedPrefixInitialization prefix.CompletePrefixRewrite.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable schema:input_contract_schema.
Variable next:normalized_module.
Variable bound:nat.
Let entry_kernel:=owned_preparation_kernel _ _ _ _ before.
Record checked_prepared_prefix_facts:={
 cpf_preparation:checked_prepared_prefix target source selector shape before schema next bound;
 cpf_parameters:admission_facts;
 cpf_initial:admission_facts;
 cpf_derived:derive_parameter_facts(source_contract_index target)(source_contract_memory target)schema 0
 (decoded_function_parameters entry_kernel)=Some cpf_parameters;
 cpf_owned:derive_owned_attribution_facts(source_contract_memory target)(decoded_function_attributions entry_kernel)cpf_parameters=Some cpf_initial;
 cpf_rewrite:checked_prefix_region(source_contract_index target)(launch_context_scope shape)ReturnExit cpf_initial
 (fold_right RegionDo(RegionEnd ReturnExit[])(ppr_source _ _ _ _ _ _ _ _ cpf_preparation))
 (fold_right RegionDo(RegionEnd ReturnExit[])(ppr_candidate _ _ _ _ _ _ _ _ cpf_preparation))
}.
Definition certify_prepared_prefix_facts
 (local_checker:forall facts source candidate,option(Kcert.Analyses.rewrite.LocalReplacement.checked_local_replacement
 (source_contract_index target)(launch_context_scope shape)facts source candidate)):option checked_prepared_prefix_facts.
Proof.
 destruct(certify_prepared_prefix target source selector shape before schema next bound)as[preparation|];[|exact None].
 destruct(derive_parameter_facts(source_contract_index target)(source_contract_memory target)schema 0
 (decoded_function_parameters entry_kernel))as[parameterfacts|]eqn:Derived;[|exact None].
 destruct(derive_owned_attribution_facts(source_contract_memory target)(decoded_function_attributions entry_kernel)parameterfacts)as[facts|]eqn:Owned;[|exact None].
 destruct(certify_prefix_region(source_contract_index target)(launch_context_scope shape)
 (certify_contextual_launch_instruction(source_contract_index target)shape)local_checker ReturnExit facts
 (fold_right RegionDo(RegionEnd ReturnExit[])(ppr_source _ _ _ _ _ _ _ _ preparation))
 (fold_right RegionDo(RegionEnd ReturnExit[])(ppr_candidate _ _ _ _ _ _ _ _ preparation)))as[rewrite|];[|exact None].
 exact(Some{|cpf_preparation:=preparation;cpf_parameters:=parameterfacts;cpf_initial:=facts;cpf_derived:=Derived;cpf_owned:=Owned;cpf_rewrite:=rewrite|}).
Defined.
Variable compiled:checked_prepared_prefix_facts.
Let preparation:=cpf_preparation compiled.
Let old:=ppr_source _ _ _ _ _ _ _ _ preparation.
Let proposed:=ppr_candidate _ _ _ _ _ _ _ _ preparation.
Let operation:=ppr_operation _ _ _ _ _ _ _ _ preparation.
Let following:=ppr_following _ _ _ _ _ _ _ _ preparation.
Let after:=ppr_after _ _ _ _ _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let parameters:=decoded_function_parameters kernel.
Let owned:=map attribution_identity(decoded_function_attributions kernel).
Definition prepared_prefix_fact_entry input original context env:=
 inferred_write_environment parameters(input_values input)owned env/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context context)
 (collective_memory(prepared_initial original))(cpf_initial compiled)env.
Theorem prepared_prefix_fact_entries:forall input original,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->
 Forall(contextual_prefix_source_entry(baseline_settings target shape)old operation following(prepared_prefix_fact_entry input original))
 (collective_threads(prepared_initial original)).
Proof.
 intros input original Contract Original;apply Forall_forall;intros thread Member.
 pose proof(owned_prepared_initial_entry _ _ _ _ _ _ _ _ Original Member)as Entry.
 pose proof(owned_prepared_initial_write_frame _ _ _ _ _ _ _ Original)as Frames.
 apply Forall_forall with(x:=thread)in Frames;[|exact Member].
 destruct Frames as[Control Wait];rewrite Entry in Control.
 exists(thread_context(collective_thread thread)),(coalesced_entry_environment thread);split.
 - rewrite Entry;change(nonwaiting_thread(thread_context(collective_thread thread))0
   (initial_thread_control(decoded_body(decoded_function_region kernel))(coalesced_entry_environment thread))=
   nonwaiting_thread(thread_context(collective_thread thread))0
   (initial_thread_control(prepared_prefix_full old operation following)(coalesced_entry_environment thread))).
   unfold kernel;rewrite(ppr_source_body _ _ _ _ _ _ _ _ preparation);reflexivity.
 - split.
   + eapply owned_prepared_initial_bound_contexts;[exact Original|exact Member].
   + split.
     * exact(proj1(proj2 Control)).
     * eapply owned_prepared_initial_admission_facts;
       [exact(cpf_derived compiled)|exact(cpf_owned compiled)|exact Contract|exact Original|exact Member].
Qed.
Theorem prepared_prefix_facts_local:forall input original,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->forall state context env index fuel final,
 reachable_collective(prepared_initial original)state->collective_settings state=baseline_settings target shape->
 check_bound_launch_context(settings_limits(baseline_settings target shape))shape context=Returned tt->
 prepared_prefix_fact_entry input original context env->
 nth_error(collective_threads state)index=Some(source_prefix_thread old operation following context env)->
 eval_region_in_context fuel(source_contract_index target)(source_contract_memory target)
 (PhysicalContext(settings_limits(baseline_settings target shape))context)ReturnExit[]
 (fold_right RegionDo(RegionEnd ReturnExit[])old)env(collective_memory state)=Returned([],final)->
 exists local source_events candidate_events,
 write_trail candidate_events=write_trail source_events/\
 observed_thread_path(source_contract_index target)(source_contract_memory target)
 (PhysicalContext(settings_limits(baseline_settings target shape))context)
 (prefix_initial_control(local_prefix_plan(settings_limits(baseline_settings target shape))old context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits(baseline_settings target shape))old context env local))final source_events/\
 observed_thread_path(source_contract_index target)(source_contract_memory target)
 (PhysicalContext(settings_limits(baseline_settings target shape))context)
 (prefix_initial_control(local_prefix_plan(settings_limits(baseline_settings target shape))proposed context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits(baseline_settings target shape))proposed context env local))final candidate_events.
Proof.
 intros input original Contract Original state context env index fuel final Reach StateSettings Context[Frame Models]Selected Run.
 assert(Checked:check_execution_context(source_contract_index target)(PhysicalContext(settings_limits(baseline_settings target shape))context)=Returned tt).
 { eapply bound_context_execution;exact Context. }
 assert(Scope:launch_context_scope shape(PhysicalContext(settings_limits(baseline_settings target shape))context)).
 { exists(settings_limits(baseline_settings target shape)),context;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ Context))]. }
 pose proof(actual_collective_reachable_initialized_extension _ _ Reach)as Extension.
 destruct(cpr_law _ _ _ _ _ _(cpf_rewrite compiled)(source_contract_memory target)
 (PhysicalContext(settings_limits(baseline_settings target shape))context)(collective_memory(prepared_initial original))Scope Checked
 fuel env(collective_memory state)final(conj Models Extension)Run)as[local[source_events[candidate_events[Writes[Source Candidate]]]]].
 exists local,source_events,candidate_events;split;[exact Writes|split].
 - pose proof(observed_path_fragment _ _ _ _ _ _ _ _ Source ltac:(discriminate)
   {|fragment_outer_exit:=YieldExit;fragment_outer_types:=[];fragment_outer_suffix:=RegionEnd YieldExit[];fragment_outer_continuation:=FinishThread|})as Path.
   cbn[fragment_control]in Path;rewrite fragment_replace_end_prefix in Path;exact Path.
 - pose proof(observed_path_fragment _ _ _ _ _ _ _ _ Candidate ltac:(discriminate)
   {|fragment_outer_exit:=YieldExit;fragment_outer_types:=[];fragment_outer_suffix:=RegionEnd YieldExit[];fragment_outer_continuation:=FinishThread|})as Path.
   cbn[fragment_control]in Path;rewrite fragment_replace_end_prefix in Path;exact Path.
Qed.
Theorem prepared_prefix_facts_complete_launch_laws:forall input original candidate,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 phase_source_certificate(prepared_initial original)->
 (exists evidence:phase_source_certificate(prepared_initial candidate),True)/\
 (forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events)/\
 collective_finished source_final/\byte_memory_equiv(collective_memory final)(collective_memory source_final)).
Proof.
 intros input original candidate Contract Original Candidate Certificate.
 eapply prepared_prefix_complete_launch_laws_with_entries with(Q:=prepared_prefix_fact_entry input original);try eassumption.
 - intros context env[Frame Models];exact Frame.
 - exact(prepared_prefix_fact_entries _ _ Contract Original).
 - exact(prepared_prefix_facts_local input original Contract Original).
Qed.
End Preparation.
