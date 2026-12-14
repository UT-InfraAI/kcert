(** Actual preparations close the complete execution-prefix state simulation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier
 StaticAttributions AttributedInvocation NormalizedInvocation Invocation LaunchCoverage Progress OperationalConfluence.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.NormalizedSourceRewrite coalesce.CoalescedLaunch coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs coalesce.CoalescedMemoryRelation coalesce.CoalescedPoolInitialization memory.RootViewProvenance collective.RootViewCollective.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedPreparedPool CoalescedSourceProvenance CoalescedInvocationInitialization.
From Kcert.Analyses Require Import coalesce.CoalescedReachability.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPoolSafety.
From Kcert.Framework Require Import CoalescedPreparedAccess CoalescedPreparedStateAccess CoalescedPreparedSimulation.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedCandidateUniformity.
From Kcert.Spec.machine Require Import CollectiveRank Trace.
From Kcert.Analyses Require Import coalesce.CoalescedWholePool.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Let limits:=settings_limits(baseline_settings target shape).
Let cfg:=source_contract_memory target.
Let roots:=map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ before)).
Let setup:=normalized_rewrite_fresh_base(cwp_function _ _ _ _ _ _ preparation).
Theorem coalesced_prepared_local_safety:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment cfg Store32=4->operational_source_certificate(prepared_initial original_invocation)->
 forall state,reachable_collective(prepared_initial parent_invocation)state->collective_local_safety state.
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate state Reach.
 destruct(coalesced_prepared_reachable_simulation _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment Certificate)
 as[pairs[Collected[Layout Simulation]]].
 destruct(Simulation state Reach)as[old_state[OldReach[Related Memory]]].
 destruct(coalesced_reachable_static _ _ OldReach)as[OldSettings OldCapabilities].
 destruct(coalesced_reachable_static _ _ Reach)as[NewSettings NewCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Original)as[OldInitialSettings OldInitialCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Parent)as[NewInitialSettings NewInitialCapabilities].
 rewrite OldInitialSettings in OldSettings;rewrite NewInitialSettings in NewSettings;
 rewrite OldInitialCapabilities in OldCapabilities;rewrite NewInitialCapabilities in NewCapabilities.
 assert(Roots:identities_below setup roots).
 { apply Forall_forall;intros id Member;pose proof(cwp_entry_bound _ _ _ _ _ _ preparation)as Entry.
   apply forallb_forall with(x:=id)in Entry;[apply Nat.ltb_lt;exact Entry|apply in_or_app;now right]. }
 eapply coalesced_whole_local_safety with(source:=old_state);[exact(cwp_launch _ _ _ _ _ _ preparation)|exact Roots|exact Layout|
 exact OldSettings|exact NewSettings|exact OldCapabilities|exact NewCapabilities|exact Related|exact Memory|
 exact(source_local_safety _ Certificate _ OldReach)| |].
 - intros thread Member;pose proof(coalesced_source_reachable_view_origins _ _ _ _ _ _ preparation _ _ Original _ OldReach)as Views.
   apply Forall_forall with(x:=thread)in Views;[exact(proj1 Views)|exact Member].
 - eapply coalesced_prepared_current_accesses;[exact Original|exact Parent|exact Collected|exact Alignment|exact OldReach|exact Reach|exact Related].
Qed.
Definition coalesced_prepared_progress_certificate input original_invocation parent_invocation
 (Original:owned_source_prepare _ _ _ _ before input=Returned original_invocation)
 (Parent:owned_source_prepare _ _ _ _ after input=Returned parent_invocation)
 (Alignment:config_alignment cfg Store32=4)
 (Certificate:operational_source_certificate(prepared_initial original_invocation)):
 progress_certificate(prepared_initial parent_invocation).
Proof.
 destruct(coalesced_prepared_candidate_initial_facts _ _ _ _ _ _ preparation _ _ Parent)as[Positive Valid].
 exact(structural_progress_certificate _ Positive Valid
 (coalesced_prepared_local_safety _ _ _ Original Parent Alignment Certificate)
 (coalesced_prepared_candidate_uniform _ _ _ _ _ _ preparation _ _ Parent)).
Defined.
Theorem coalesced_prepared_complete_execution:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment cfg Store32=4->operational_source_certificate(prepared_initial original_invocation)->
 exists schedule final events,run_trace schedule(prepared_initial parent_invocation)=Returned(final,events) /\collective_finished final.
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate.
 destruct(progress_complete_run_exists _ (coalesced_prepared_progress_certificate _ _ _ Original Parent Alignment Certificate)_ (ReachInitial _))
 as[schedule[final[events[Run[Finished Bound]]]]];exists schedule,final,events;auto.
Qed.
End Preparation.
