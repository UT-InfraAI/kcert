(** Bind the complete launch adapter to the actual source and candidate pools. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep KernelArguments StaticAttributions
 Interleaving Barrier Invocation AttributedInvocation LaunchCoverage CompactParticipants NormalizedInvocation PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl memory.InferredWriteOrigins execution.StructuredControlFrame collective.CollectiveStructuredFrame rewrite.AttributedRootReplacement base.BoundedEnvironment execution.BoundedStructured fusion.FusedSourceDecode fusion.FusedPhaseProgram.
From Kcert.Forms.fuse_readonly_members Require Import FusedLaunchChecks.
From Kcert.Analyses Require Import fusion.FusedSetupFrames prefix.MatchedPrefixInitialization collective.MatchedPrefixPool fusion.FusedAdmittedPrefix collective.CollectivePostReplay coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import FusedOwnedSourceDecode.
From Kcert.Forms.fuse_readonly_members Require Import FusedOwnedPreparation FusedOwnedLaunchPreparation.
From Kcert.Framework Require Import CoalescedInvocationInitialization CoarsenedPreparedMemory.
From Kcert.Framework Require Import FusedPreparedInitialization.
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
Theorem fused_prepared_source_body:decoded_body(decoded_function_region kernel)=fusion_phase_source_region phase.
Proof. exact(owned_fusion_decode_exact _ _ _ _ _(fop_source_plan _ _ _ _ _ rewrite)). Qed.
Theorem fused_prepared_source_member_bounds:
 bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))/\
 bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase)).
Proof.
 pose proof(checked_fusion_phase_bounded _ _(ofs_phase _ _ _ _ _(fop_source_plan _ _ _ _ _ rewrite)))as Bound.
 apply structured_identity_bound_check_spec in Bound.
 change(bounded_structured_region bound(decoded_body(decoded_function_region kernel)))in Bound.
 rewrite fused_prepared_source_body in Bound.
 cbn[fusion_phase_source_region fusion_phase_prefix fold_right]in Bound.
 apply bounded_structured_do in Bound as[Truth Rest];apply bounded_structured_do in Rest as[First Rest];apply bounded_structured_do in Rest as[Second Tail];auto.
Qed.
Theorem fused_prepared_initial_memory:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 collective_memory(prepared_initial candidate)=collective_memory(prepared_initial original).
Proof.
 intros input original candidate Original Candidate.
 rewrite(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Original),(coalesced_owned_prepared_memory _ _ _ _ _ _ _ Candidate).
 unfold after;rewrite(fop_attributions _ _ _ _ _ rewrite);reflexivity.
Qed.
Theorem fused_prepared_initial_pools:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original->owned_source_prepare _ _ _ _ after input=Returned candidate->
 Forall2(same_initial_prefix_threads(fusion_source_prefix_instructions phase)(fusion_candidate_prefix_instructions bound phase)
 (fusion_phase_barrier phase)(fusion_phase_after phase))(collective_threads(prepared_initial original))(collective_threads(prepared_initial candidate)).
Proof.
 intros input original candidate Original Candidate.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Original)as Old.
 pose proof(owned_prepared_attributed_initial _ _ _ _ _ _ _ Candidate)as New.
 unfold after in New;rewrite(fop_signature _ _ _ _ _ rewrite),(fop_attributions _ _ _ _ _ rewrite)in New.
 pose proof(attributed_invocation_replace_root _ _ _ _ _ _ _ _ _ _ _ _ Old New)as Pairs.
 fold kernel in Pairs;rewrite fused_prepared_source_body,(fop_body _ _ _ _ _ rewrite)in Pairs.
 exact Pairs.
Qed.
Theorem fused_prepared_source_entries:forall input original,
 owned_source_prepare _ _ _ _ before input=Returned original->
 Forall(initial_prefix_source_entry(baseline_settings target shape)(fusion_source_prefix_instructions phase)
 (fusion_phase_barrier phase)(fusion_phase_after phase)
 (fun env=>inferred_write_environment parameters(input_values input)owned env/\fusion_environment_bounded bound env))
 (collective_threads(prepared_initial original)).
Proof.
 intros input original Original;apply Forall_forall;intros thread Member.
 pose proof(owned_prepared_initial_entry _ _ _ _ _ _ _ _ Original Member)as Entry.
 pose proof(owned_prepared_initial_write_frame _ _ _ _ _ _ _ Original)as Frames.
 apply Forall_forall with(x:=thread)in Frames;[|exact Member].
 destruct Frames as[Control Wait];rewrite Entry in Control.
 exists(thread_context(collective_thread thread)),(coalesced_entry_environment thread);split.
 - rewrite Entry.
   change(nonwaiting_thread(thread_context(collective_thread thread))0
   (initial_thread_control(decoded_body(decoded_function_region kernel))(coalesced_entry_environment thread))=
   nonwaiting_thread(thread_context(collective_thread thread))0
   (initial_thread_control(fusion_phase_source_region phase)(coalesced_entry_environment thread))).
   rewrite fused_prepared_source_body;reflexivity.
 - split.
   + eapply owned_prepared_initial_bound_contexts;[exact Original|exact Member].
   + split.
     * exact(proj1(proj2 Control)).
     * eapply owned_prepared_entry_environment_bounded;
       [exact Original|exact(flf_parameters _ _ _ _ _(flp_launch _ _ _ _ _ _ preparation))|
        exact(flf_owned _ _ _ _ _(flp_launch _ _ _ _ _ _ preparation))|exact Member].
Qed.
End Preparation.
