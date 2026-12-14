(** Actual prepared launches instantiate the complete shared fusion laws. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence LaunchContext ThreadStep KernelArguments StaticAttributions
 Interleaving Barrier Invocation AttributedInvocation LaunchCoverage NormalizedInvocation PhaseAdmission Trace CollectiveRank Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl base.ContractArguments memory.InferredWriteOrigins collective.CollectiveStructuredFrame collective.CollectiveRetainedDescriptorFrames fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionLaunchChecks FlatFusionCompleteLaunch.

From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import FusedOwnedSourceDecode CoalescedPreparedSimulation CoarsenedPreparedSimulation OwnedReadonlyViewInference.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedOwnedPreparation FlatFusedOwnedLaunchPreparation.
From Kcert.Framework Require Import FusedPreparedInitialization.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusedPreparedInitialFacts.
From Kcert.Analyses Require Import fusion.FusedAdmittedPrefix.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionAdmittedPrefix.

From Kcert.Framework Require Import PreparedPrefixPreparation PreparedPrefixTransport.
From Kcert.Analyses Require Import prefix.PreparedPrefixChecks.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable schema:input_contract_schema.
Variable preparation:checked_flat_fused_owned_launch_preparation target source selector shape before schema.
Let rewrite:=fflp_preparation _ _ _ _ _ _ preparation.
Let after:=ffop_prepared _ _ _ _ _ rewrite.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let bound:=flat_fused_owned_launch_bound _ _ _ _ _ rewrite.
Let phase:=flat_fused_owned_launch_phase _ _ _ _ _ rewrite.
Let joint:=ffop_joint _ _ _ _ _ rewrite.
Let parameters:=decoded_function_parameters kernel.
Let owned:=map attribution_identity(decoded_function_attributions kernel).
Definition flat_fused_prepared_prefix:checked_prepared_prefix target source selector shape before schema
 (ffop_source _ _ _ _ _ rewrite)bound.
Proof.
 refine{|ppr_source:=fusion_source_prefix_instructions phase;
 ppr_candidate:=flat_fusion_candidate_prefix_instructions bound phase joint;
 ppr_operation:=fusion_phase_barrier phase;ppr_following:=fusion_phase_after phase;ppr_after:=after;
 ppr_signature:=ffop_signature _ _ _ _ _ rewrite;ppr_attributions:=ffop_attributions _ _ _ _ _ rewrite;
 ppr_source_body:=flat_fused_prepared_source_body _ _ _ _ _ _ preparation;
 ppr_candidate_body:=ffop_body _ _ _ _ _ rewrite;
 ppr_identity_parameters:=fflp_identity_parameters _ _ _ _ _ _ preparation;
 ppr_identity_attributions:=fflp_identity_attributions _ _ _ _ _ _ preparation|}.
 pose proof(fflp_launch _ _ _ _ _ _ preparation)as Facts.
 destruct Facts as[Layout FirstScoped SecondScoped PrefixFixed Fixed Unchanged Direct SourceSeparate CandidateSeparate PrefixSeparate
 SourceWrites CandidateWrites PrefixWrites ParameterBounds OwnedBounds Descriptors].
 constructor;assumption.
Defined.
Theorem flat_fused_prepared_local:prepared_prefix_local_law _ _ _ _ _ _ _ _ flat_fused_prepared_prefix.
Proof.
 intros input original Contract Original state context env index fuel final Reach StateSettings Context[Env Bounded]Selected Execute.
 pose proof(fusion_phase_program_checked _ _(ffop_program _ _ _ _ _ rewrite))as Program.
 pose proof(fflp_launch _ _ _ _ _ _ preparation)as Facts.
 destruct Facts as[Layout FirstScoped SecondScoped PrefixFixed Fixed Unchanged Direct SourceSeparate CandidateSeparate PrefixSeparate
 SourceWrites CandidateWrites PrefixWrites ParameterBounds OwnedBounds Descriptors].
 pose proof(checked_fusion_phase_first _ _(ofs_phase _ _ _ _ _(ffop_source_plan _ _ _ _ _ rewrite)))as FirstCheck.
 pose proof(checked_fusion_phase_second _ _(ofs_phase _ _ _ _ _(ffop_source_plan _ _ _ _ _ rewrite)))as SecondCheck.
 destruct(flat_fused_prepared_source_member_bounds _ _ _ _ _ _ preparation)as[FirstBound SecondBound].
 pose proof(owned_prepared_initial_write_frame _ _ _ _ _ _ _ Original)as Frames.
 rewrite(flat_fused_prepared_source_body _ _ _ _ _ _ preparation)in Frames.
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Original)as[OldSettings OldCapabilities].
 pose proof(owned_preparation_has_caller_allocations _ _ _ _ _ _ _ Original)as Caller.
 pose proof(owned_prepared_initial_nonprivate _ _ _ _ _ _ _ Original)as Nonprivate.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Original)as Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 assert(Origin:parameter_environment parameters(input_values input)(argument_environment arguments)).
 { eapply attached_parameter_environment;[exact(proj1(owned_preparation_static_facts _ _ _ _ before))|exact Attached]. }
 eapply admitted_flat_fusion_prefix_adapter with(plan:=joint)(parameters:=parameters)(schema:=schema)(values:=input_values input)
 (entries:=input_caller input)(owned:=owned)(origin:=argument_environment arguments)(initial:=prepared_initial original)
 (settings:=baseline_settings target shape)(views:=flat_fusion_launch_read_views bound phase joint)(index:=index)(fuel:=fuel);
 try eassumption;split;[exact(proj1 Env)|exact Bounded].
Qed.
Theorem flat_fused_prepared_complete_launch_laws:forall input original candidate,
 input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)schema(input_values input)(input_caller input)->
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 phase_source_certificate(prepared_initial original)->
 (exists evidence:phase_source_certificate(prepared_initial candidate),True)/\
 (forall schedule final events,run_trace schedule(prepared_initial candidate)=Returned(final,events)->collective_finished final->
 exists source_schedule source_final source_events,run_trace source_schedule(prepared_initial original)=Returned(source_final,source_events)/\
 collective_finished source_final/\byte_memory_equiv(collective_memory final)(collective_memory source_final)).
Proof.
 exact(prepared_prefix_complete_launch_laws _ _ _ _ _ _ _ _ flat_fused_prepared_prefix flat_fused_prepared_local).
Qed.
End Preparation.
