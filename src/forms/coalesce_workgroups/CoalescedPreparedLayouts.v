(** Actual preparations derive valid layouts for every reachable candidate state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments LaunchContext Interleaving Barrier
 StaticAttributions AttributedInvocation NormalizedInvocation Invocation Progress PhaseAdmission.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite coalesce.CoalescedLaunch coalesce.CoalescedOwnedPairs coalesce.CoalescedPoolInitialization.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedPreparedPool CoalescedPreparedAccess CoalescedPreparedStateAccess CoalescedPreparedSimulation.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPoolLayouts.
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
Theorem coalesced_prepared_reachable_layouts:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment(source_contract_memory target)Store32=4->phase_source_certificate(prepared_initial original_invocation)->
 forall state,reachable_collective(prepared_initial parent_invocation)state->state_layouts_valid state.
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate state Reach.
 destruct(coalesced_prepared_reachable_simulation _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment
 (phase_operational _ Certificate))as[pairs[Collected[Layout Simulation]]].
 destruct(Simulation state Reach)as[old_state[OldReach[Related Memory]]].
 eapply coalesced_whole_pool_layouts with(source:=old_state);[exact(cwp_launch _ _ _ _ _ _ preparation)|exact Related| |].
 - eapply coalesced_prepared_current_accesses;[exact Original|exact Parent|exact Collected|exact Alignment|exact OldReach|exact Reach|exact Related].
 - exact(phase_source_layouts _ Certificate _ OldReach).
Qed.
End Preparation.
