(** Coalescing obtains source provenance from its existing preparation checks. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations StructuredIR.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import StaticAttributions NormalizedInvocation Interleaving Barrier Progress.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation.
From Kcert.Analyses Require Import memory.RootViewInitialization collective.RootViewCollective base.RootInvocationProvenance coalesce.CoalescedRootViewSafety.
Import ListNotations.
Theorem coalesced_source_reachable_view_origins:forall target source selector shape
 (before:owned_source_preparation target source selector shape)groups
 (preparation:checked_coalesced_owned_preparation target source selector shape before groups)input invocation,
 owned_source_prepare _ _ _ _ before input=Returned invocation->
 forall state,reachable_collective(prepared_initial invocation)state->
 root_collective_views(map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ before)))
 (caller_view_origin(input_caller input))state.
Proof.
 intros target source selector shape before groups preparation input invocation Initialized state Reachable.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Initialized)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 eapply attributed_invocation_reachable_view_origins;[exact Actual| |exact Reachable].
 eapply coalesced_single_barrier_root_view_safety.
 - exact(cwp_barrier_spine _ _ _ _ _ _ preparation).
 - exact(cwp_ir_rewrite _ _ _ _ _ _ preparation).
Qed.
