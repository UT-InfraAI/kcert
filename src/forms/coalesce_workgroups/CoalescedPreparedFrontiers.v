(** Actual preparations discharge frontier independence and operational admission. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments LaunchContext Interleaving Barrier
 StaticAttributions AttributedInvocation NormalizedInvocation Invocation Progress Trace ReferenceVisibility OperationalFork OperationalConfluence.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.NormalizedSourceRewrite coalesce.CoalescedLaunch coalesce.CoalescedOwnedPairs coalesce.CoalescedPoolInitialization coalesce.CoalescedReachability memory.RootViewProvenance collective.RootViewCollective.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedPreparedPool CoalescedSourceProvenance CoalescedPreparedAccess CoalescedPreparedStateAccess CoalescedPreparedSimulation.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedCandidateUniformity CoalescedPreparedCompletion.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPoolFrontiers.
Import ListNotations.
Theorem coalesced_prepared_reachable_disjoint:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 forall state,reachable_collective(prepared_initial invocation)state->allocations_disjoint(collective_memory state).
Proof.
 intros target source selector shape preparation input invocation Prepared state Reach.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 pose proof(attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Actual)as[Complete[Settings[Memory[Cover Disjoint]]]].
 destruct(reachable_collective_has_trace _ _ Reach)as[schedule[events Run]].
 eapply reference_trace_preserves_disjoint;[eapply run_trace_reference_memory;exact Run|exact Disjoint].
Qed.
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
Theorem coalesced_prepared_frontier_independent:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment cfg Store32=4->operational_source_certificate(prepared_initial original_invocation)->
 forall state,reachable_collective(prepared_initial parent_invocation)state->frontier_nonconflicting state.
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate state Reach.
 destruct(coalesced_prepared_reachable_simulation _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment Certificate)
 as[pairs[Collected[Layout Simulation]]].
 destruct(Simulation state Reach)as[old_state[OldReach[Related Memory]]].
 destruct(coalesced_reachable_static _ _ OldReach)as[OldSettings OldCapabilities].
 destruct(coalesced_reachable_static _ _ Reach)as[NewSettings NewCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Original)as[OldInitialSettings OldInitialCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Parent)as[NewInitialSettings NewInitialCapabilities].
 rewrite OldInitialSettings in OldSettings;rewrite NewInitialSettings in NewSettings.
 assert(Roots:identities_below setup roots).
 { apply Forall_forall;intros id Member;pose proof(cwp_entry_bound _ _ _ _ _ _ preparation)as Entry.
   apply forallb_forall with(x:=id)in Entry;[apply Nat.ltb_lt;exact Entry|apply in_or_app;now right]. }
 eapply coalesced_whole_frontier_independent with(source:=old_state);[exact(cwp_launch _ _ _ _ _ _ preparation)|exact Roots|exact Layout|
 exact OldSettings|exact NewSettings|exact Related|exact Memory|exact(source_local_safety _ Certificate _ OldReach)|
 exact(source_independent_frontier _ Certificate _ OldReach)| | |].
 - eapply coalesced_prepared_reachable_disjoint;[exact Parent|exact Reach].
 - intros thread Member;pose proof(coalesced_source_reachable_view_origins _ _ _ _ _ _ preparation _ _ Original _ OldReach)as Views.
   apply Forall_forall with(x:=thread)in Views;[exact(proj1 Views)|exact Member].
 - eapply coalesced_prepared_current_accesses;[exact Original|exact Parent|exact Collected|exact Alignment|exact OldReach|exact Reach|exact Related].
Qed.
Theorem coalesced_prepared_operational_certificate:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment cfg Store32=4->operational_source_certificate(prepared_initial original_invocation)->
 operational_source_certificate(prepared_initial parent_invocation).
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate.
 destruct(coalesced_prepared_candidate_initial_facts _ _ _ _ _ _ preparation _ _ Parent)as[Positive Valid].
 refine{|source_positive:=Positive;source_valid:=Valid;source_local_safety:=_;source_uniform:=_;source_independent_frontier:=_|}.
 - exact(coalesced_prepared_local_safety _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment Certificate).
 - exact(coalesced_prepared_candidate_uniform _ _ _ _ _ _ preparation _ _ Parent).
 - exact(coalesced_prepared_frontier_independent _ _ _ Original Parent Alignment Certificate).
Qed.
End Preparation.
