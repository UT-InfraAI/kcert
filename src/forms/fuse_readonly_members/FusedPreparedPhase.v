(** Actual prepared launches instantiate the complete shared fusion laws. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence LaunchContext ThreadStep KernelArguments StaticAttributions
 Interleaving Barrier Invocation AttributedInvocation LaunchCoverage NormalizedInvocation PhaseAdmission Trace CollectiveRank Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl base.ContractArguments memory.InferredWriteOrigins collective.CollectiveStructuredFrame collective.CollectiveRetainedDescriptorFrames fusion.FusedSourceDecode fusion.FusedPhaseProgram.
From Kcert.Forms.fuse_readonly_members Require Import FusedLaunchChecks.
From Kcert.Analyses Require Import fusion.FusedSetupLayout.
From Kcert.Forms.fuse_readonly_members Require Import FusedCompleteLaunch.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import FusedOwnedSourceDecode.
From Kcert.Forms.fuse_readonly_members Require Import FusedOwnedPreparation FusedOwnedLaunchPreparation.
From Kcert.Framework Require Import CoalescedPreparedSimulation CoarsenedPreparedSimulation OwnedReadonlyViewInference.
From Kcert.Framework Require Import FusedPreparedInitialization.
From Kcert.Forms.fuse_readonly_members Require Import FusedPreparedInitialFacts.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable schema:input_contract_schema.
Variable preparation:checked_fused_owned_launch_preparation target source selector shape before schema.
Let rewrite:=flp_preparation _ _ _ _ _ _ preparation.
Let after:=fop_prepared _ _ _ _ _ rewrite.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let bound:=fused_owned_launch_bound _ _ _ _ _ rewrite.
Let phase:=fused_owned_launch_phase _ _ _ _ _ rewrite.
Let parameters:=decoded_function_parameters kernel.
Let owned:=map attribution_identity(decoded_function_attributions kernel).
Theorem fused_prepared_complete_launch_laws:forall input original candidate,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 phase_source_certificate(prepared_initial original)->
 (exists evidence:phase_source_certificate(prepared_initial candidate),True)/\
 (forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events)/\
 collective_finished source_final/\byte_memory_equiv(collective_memory final)(collective_memory source_final)).
Proof.
 intros input original candidate Contract Original Candidate Certificate.
 pose proof(fusion_phase_program_checked _ _(fop_program _ _ _ _ _ rewrite))as Program.
 pose proof(flp_launch _ _ _ _ _ _ preparation)as Facts.
 destruct Facts as[Layout FirstScoped SecondScoped PrefixFixed Fixed Unchanged Direct SourceSeparate CandidateSeparate PrefixSeparate
 SourceWrites CandidateWrites PrefixWrites ParameterBounds OwnedBounds Descriptors].
 pose proof(checked_fusion_phase_first _ _(ofs_phase _ _ _ _ _(fop_source_plan _ _ _ _ _ rewrite)))as FirstCheck.
 pose proof(checked_fusion_phase_second _ _(ofs_phase _ _ _ _ _(fop_source_plan _ _ _ _ _ rewrite)))as SecondCheck.
 destruct(fused_prepared_source_member_bounds _ _ _ _ _ _ preparation)as[FirstBound SecondBound].
 pose proof(owned_prepared_initial_write_frame _ _ _ _ _ _ _ Original)as Frames.
 rewrite(fused_prepared_source_body _ _ _ _ _ _ preparation)in Frames.
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Original)as[OldSettings OldCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Candidate)as[NewSettings NewCapabilities].
 assert(Capabilities:collective_capabilities(prepared_initial original)=collective_capabilities(prepared_initial candidate))by congruence.
 assert(Publications:collective_publications(prepared_initial original)=collective_publications(prepared_initial candidate)).
 { rewrite(owned_prepared_initial_publications _ _ _ _ _ _ _ Original),(owned_prepared_initial_publications _ _ _ _ _ _ _ Candidate);reflexivity. }
 pose proof(fused_prepared_initial_memory _ _ _ _ _ _ preparation _ _ _ Original Candidate)as Memory.
 pose proof(fused_prepared_initial_pools _ _ _ _ _ _ preparation _ _ _ Original Candidate)as Pools.
 pose proof(fused_prepared_source_entries _ _ _ _ _ _ preparation _ _ Original)as Entries.
 pose proof(owned_preparation_has_caller_allocations _ _ _ _ _ _ _ Original)as Caller.
 pose proof(owned_prepared_initial_nonprivate _ _ _ _ _ _ _ Original)as Nonprivate.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Original)as Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 assert(Origin:parameter_environment parameters(input_values input)(argument_environment arguments)).
 { eapply attached_parameter_environment;[exact(proj1(owned_preparation_static_facts _ _ _ _ before))|exact Attached]. }
 destruct(owned_prepared_initial_positive_valid _ _ _ _ _ _ _ Candidate)as[Positive Valid].
 assert(Layouts:CollectiveRetainedDescriptorFrames.retained_collective_descriptor_frame descriptor_injective(prepared_initial candidate)).
 { eapply owned_prepared_initial_retained_layouts with(schema:=schema);[exact Candidate| | | |].
   - unfold after;rewrite(fop_signature _ _ _ _ _ rewrite);exact Contract.
   - unfold after;rewrite(fop_signature _ _ _ _ _ rewrite);exact(flp_identity_parameters _ _ _ _ _ _ preparation).
   - unfold after;rewrite(fop_attributions _ _ _ _ _ rewrite);exact(flp_identity_attributions _ _ _ _ _ _ preparation).
   - unfold after;rewrite(fop_body _ _ _ _ _ rewrite);exact Descriptors. }
 pose(fallback:={|context_launch:=shape;context_block_coordinates:={|dim_x:=0%Z;dim_y:=0%Z;dim_z:=0%Z|};
 context_thread_coordinates:={|dim_x:=0%Z;dim_y:=0%Z;dim_z:=0%Z|}|}).
 split.
 - eapply complete_fused_launch_phase_evidence with(bound:=bound)(phase:=phase)(parameters:=parameters)(schema:=schema)
   (values:=input_values input)(entries:=input_caller input)(owned:=owned)(origin:=argument_environment arguments)
   (initial:=prepared_initial original)(settings:=baseline_settings target shape);eassumption.
 - intros schedule final events Run Finished.
   eapply complete_fused_launch_finished_output with(bound:=bound)(phase:=phase)(parameters:=parameters)(schema:=schema)
   (values:=input_values input)(entries:=input_caller input)(owned:=owned)(origin:=argument_environment arguments)
   (initial:=prepared_initial original)(settings:=baseline_settings target shape)(schedule:=schedule)(final:=final)(events:=events);eassumption.
Qed.
End Preparation.
