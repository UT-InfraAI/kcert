(** A shared consumer connects a prefix law to actual prepared launches.
    Transformation modules construct the local law inside the compiler. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep KernelArguments StaticAttributions
 Interleaving Barrier Invocation AttributedInvocation NormalizedInvocation PhaseAdmission Trace Progress MemoryEquivalence CollectiveRank.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl base.ContractArguments memory.InferredWriteOrigins collective.CollectiveStructuredFrame collective.CollectiveRetainedDescriptorFrames rewrite.AttributedRootReplacement base.BoundedEnvironment fusion.FusedSetupFrames coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization prefix.MatchedPrefixInitialization collective.MatchedPrefixPool fusion.FusedAdmittedPrefix collective.CollectivePostReplay prefix.InferredPrefixTrail prefix.PendingPrefixInitialization prefix.PreparedPrefixChecks prefix.CompletePrefixRewrite.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedInvocationInitialization CoalescedPreparedSimulation CoarsenedPreparedMemory FusedPreparedInitialization OwnedReadonlyViewInference PreparedPrefixPreparation.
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
Variable preparation:checked_prepared_prefix target source selector shape before schema next bound.
Let old:=ppr_source _ _ _ _ _ _ _ _ preparation.
Let proposed:=ppr_candidate _ _ _ _ _ _ _ _ preparation.
Let operation:=ppr_operation _ _ _ _ _ _ _ _ preparation.
Let following:=ppr_following _ _ _ _ _ _ _ _ preparation.
Let after:=ppr_after _ _ _ _ _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let parameters:=decoded_function_parameters kernel.
Let owned:=map attribution_identity(decoded_function_attributions kernel).
Definition prepared_prefix_entry values env:=inferred_write_environment parameters values owned env/\fusion_environment_bounded bound env.
Lemma prepared_prefix_source_body:decoded_body(decoded_function_region kernel)=prepared_prefix_full old operation following.
Proof. exact(ppr_source_body _ _ _ _ _ _ _ _ preparation). Qed.
Lemma prepared_prefix_candidate_body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))=
 prepared_prefix_full proposed operation following.
Proof. exact(ppr_candidate_body _ _ _ _ _ _ _ _ preparation). Qed.
Theorem prepared_prefix_initial_memory:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 collective_memory(prepared_initial candidate)=collective_memory(prepared_initial original).
Proof.
 intros input original candidate Original Candidate.
 rewrite(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Original),(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Candidate).
 unfold after;rewrite(ppr_attributions _ _ _ _ _ _ _ _ preparation);reflexivity.
Qed.
Theorem prepared_prefix_initial_pools:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 Forall2(same_initial_prefix_threads old proposed operation following)
 (collective_threads(prepared_initial original))(collective_threads(prepared_initial candidate)).
Proof.
 intros input original candidate Original Candidate.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Original)as Old.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Candidate)as New.
 unfold after in New;rewrite(ppr_signature _ _ _ _ _ _ _ _ preparation),(ppr_attributions _ _ _ _ _ _ _ _ preparation)in New.
 pose proof(attributed_invocation_replace_root _ _ _ _ _ _ _ _ _ _ _ _ Old New)as Pairs.
 fold kernel in Pairs;fold after in Pairs;rewrite prepared_prefix_source_body,prepared_prefix_candidate_body in Pairs.
 exact Pairs.
Qed.
Theorem prepared_prefix_source_entries:forall input original,
 owned_source_prepare _ _ _ _ before input=Returned original->
 Forall(initial_prefix_source_entry(baseline_settings target shape)old operation following(prepared_prefix_entry(input_values input)))
 (collective_threads(prepared_initial original)).
Proof.
 intros input original Original;apply Forall_forall;intros thread Member.
 pose proof(owned_prepared_initial_entry _ _ _ _ _ _ _ _ Original Member)as Entry.
 pose proof(owned_prepared_initial_write_frame _ _ _ _ _ _ _ Original)as Frames.
 apply Forall_forall with(x:=thread)in Frames;[|exact Member].
 destruct Frames as[Control Wait];rewrite Entry in Control.
 exists(thread_context(collective_thread thread)),(coalesced_entry_environment thread);split.
 - rewrite Entry;change(nonwaiting_thread(thread_context(collective_thread thread))0
   (initial_thread_control(decoded_body(decoded_function_region kernel))(coalesced_entry_environment thread))=
   nonwaiting_thread(thread_context(collective_thread thread))0
   (initial_thread_control(prepared_prefix_full old operation following)(coalesced_entry_environment thread))).
   rewrite prepared_prefix_source_body;reflexivity.
 - split.
   + eapply owned_prepared_initial_bound_contexts;[exact Original|exact Member].
   + split.
     * exact(proj1(proj2 Control)).
     * eapply owned_prepared_entry_environment_bounded;
       [exact Original|exact(ppf_parameters _ _ _ _ _ _ _ _(ppr_launch _ _ _ _ _ _ _ _ preparation))|
        exact(ppf_owned _ _ _ _ _ _ _ _(ppr_launch _ _ _ _ _ _ _ _ preparation))|exact Member].
Qed.
Definition prepared_prefix_local_law:Prop:=forall input original,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->forall state context env index fuel final,
 reachable_collective(prepared_initial original)state->collective_settings state=baseline_settings target shape->
 check_bound_launch_context(settings_limits(baseline_settings target shape))shape context=Returned tt->
 prepared_prefix_entry(input_values input)env->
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
Variable Local:prepared_prefix_local_law.
Theorem prepared_prefix_complete_launch_laws_with_entries:forall input original candidate(Q:launch_context->runtime_environment->Prop),
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 phase_source_certificate(prepared_initial original)->
 (forall context env,Q context env->inferred_write_environment parameters(input_values input)owned env)->
 Forall(contextual_prefix_source_entry(baseline_settings target shape)old operation following Q)(collective_threads(prepared_initial original))->
 (forall state context env index fuel final,
 reachable_collective(prepared_initial original)state->collective_settings state=baseline_settings target shape->
 check_bound_launch_context(settings_limits(baseline_settings target shape))shape context=Returned tt->Q context env->
 nth_error(collective_threads state)index=Some(source_prefix_thread old operation following context env)->
 eval_region_in_context fuel(source_contract_index target)(source_contract_memory target)
 (PhysicalContext(settings_limits(baseline_settings target shape))context)ReturnExit[]
 (fold_right RegionDo(RegionEnd ReturnExit[])old)env(collective_memory state)=Returned([],final)->
 exists local source_events candidate_events,write_trail candidate_events=write_trail source_events/\
 observed_thread_path(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits(baseline_settings target shape))context)
 (prefix_initial_control(local_prefix_plan(settings_limits(baseline_settings target shape))old context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits(baseline_settings target shape))old context env local))final source_events/\
 observed_thread_path(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits(baseline_settings target shape))context)
 (prefix_initial_control(local_prefix_plan(settings_limits(baseline_settings target shape))proposed context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits(baseline_settings target shape))proposed context env local))final candidate_events)->
 (exists evidence:phase_source_certificate(prepared_initial candidate),True)/\
 (forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events)/\
 collective_finished source_final/\byte_memory_equiv(collective_memory final)(collective_memory source_final)).
Proof.
 intros input original candidate Q Contract Original Candidate Certificate Frame Entries LocalLaw.
 pose proof(ppr_launch _ _ _ _ _ _ _ _ preparation)as Facts.
 destruct Facts as[PrefixFixed Direct PrefixSeparate PrefixWrites FullSeparate FullWrites ParameterBounds OwnedBounds Descriptors].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Original)as[OldSettings OldCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Candidate)as[NewSettings NewCapabilities].
 assert(Capabilities:collective_capabilities(prepared_initial original)=collective_capabilities(prepared_initial candidate))by congruence.
 assert(Publications:collective_publications(prepared_initial original)=collective_publications(prepared_initial candidate)).
 { rewrite(owned_prepared_initial_publications _ _ _ _ _ _ _ Original),(owned_prepared_initial_publications _ _ _ _ _ _ _ Candidate);reflexivity. }
 pose proof(prepared_prefix_initial_memory _ _ _ Original Candidate)as Memory.
 pose proof(prepared_prefix_initial_pools _ _ _ Original Candidate)as Pools.
 pose proof(owned_preparation_has_caller_allocations _ _ _ _ _ _ _ Original)as Caller.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Original)as Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 assert(Origin:parameter_environment parameters(input_values input)(argument_environment arguments)).
 { eapply attached_parameter_environment;[exact(proj1(owned_preparation_static_facts _ _ _ _ before))|exact Attached]. }
 destruct(owned_prepared_initial_positive_valid _ _ _ _ _ _ _ Candidate)as[Positive Valid].
 assert(Layouts:retained_collective_descriptor_frame descriptor_injective(prepared_initial candidate)).
 { eapply owned_prepared_initial_retained_layouts with(schema:=schema);[exact Candidate| | | |].
   - unfold after;rewrite(ppr_signature _ _ _ _ _ _ _ _ preparation);exact Contract.
   - unfold after;rewrite(ppr_signature _ _ _ _ _ _ _ _ preparation);exact(ppr_identity_parameters _ _ _ _ _ _ _ _ preparation).
   - unfold after;rewrite(ppr_attributions _ _ _ _ _ _ _ _ preparation);exact(ppr_identity_attributions _ _ _ _ _ _ _ _ preparation).
   - unfold after;rewrite(ppr_candidate_body _ _ _ _ _ _ _ _ preparation);exact Descriptors. }
 pose(fallback:={|context_launch:=shape;context_block_coordinates:={|dim_x:=0%Z;dim_y:=0%Z;dim_z:=0%Z|};
 context_thread_coordinates:={|dim_x:=0%Z;dim_y:=0%Z;dim_z:=0%Z|}|}).
 split.
 - eapply contextual_complete_prefix_rewrite_phase_evidence with(source_instructions:=old)(candidate_instructions:=proposed)(operation:=operation)
   (following:=following)(P:=Q)(parameters:=parameters)(schema:=schema)(values:=input_values input)
   (entries:=input_caller input)(owned:=owned)(origin:=argument_environment arguments)(initial:=prepared_initial original)
   (settings:=baseline_settings target shape);try eassumption.
 - intros schedule final events Run Finished.
   eapply contextual_complete_prefix_rewrite_finished_output with(source_instructions:=old)(candidate_instructions:=proposed)(operation:=operation)
   (following:=following)(P:=Q)(parameters:=parameters)(schema:=schema)(values:=input_values input)
   (entries:=input_caller input)(owned:=owned)(origin:=argument_environment arguments)(initial:=prepared_initial original)
   (settings:=baseline_settings target shape)(schedule:=schedule)(events:=events);try eassumption.
Qed.
Theorem prepared_prefix_complete_launch_laws:forall input original candidate,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 phase_source_certificate(prepared_initial original)->
 (exists evidence:phase_source_certificate(prepared_initial candidate),True)/\
 (forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events)/\
 collective_finished source_final/\byte_memory_equiv(collective_memory final)(collective_memory source_final)).
Proof.
 intros input original candidate Contract Original Candidate Certificate.
 exact(prepared_prefix_complete_launch_laws_with_entries input original candidate(fun _ env=>prepared_prefix_entry(input_values input)env)
 Contract Original Candidate Certificate(fun _ env Entry=>proj1 Entry)(prepared_prefix_source_entries _ _ Original)(Local input original Contract Original)).
Qed.
End Preparation.
