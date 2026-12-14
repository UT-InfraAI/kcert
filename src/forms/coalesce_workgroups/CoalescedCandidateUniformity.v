(** Checked coalescing preparation establishes uniform candidate barriers. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import Barrier Progress CollectiveRank FixedViews AttributedInvocation LaunchCoverage NormalizedInvocation.
From Kcert.Analyses Require Import coalesce.CoalescedSetup coalesce.CoalescedBarrierSpine collective.SingleBarrierControl collective.SingleBarrierInitialization.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:BinNums.Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Theorem coalesced_prepared_barrier_spine:exists operation following,
 single_barrier_prefix operation following(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))) /\
 fixed_views_region following=true.
Proof.
 destruct(coalesced_single_barrier_check_sound _(cwp_barrier_spine _ _ _ _ _ _ preparation))
 as[operation[following[Spine Fixed]]].
 destruct(coalesced_rewrite_single_barrier _ _ _ Spine Fixed _ _ _ _ _ _ _ (cwp_ir_rewrite _ _ _ _ _ _ preparation))
 as[changed[Changed ChangedFixed]].
 exists operation,changed;split;[|exact ChangedFixed].
 unfold after;rewrite(cwp_body _ _ _ _ _ _ preparation).
 apply coalesced_prepend_single_barrier;[reflexivity|exact Changed].
Qed.
Theorem coalesced_prepared_candidate_uniform:forall input invocation,
 owned_source_prepare _ _ _ _ after input=Returned invocation->
 forall state,reachable_collective(prepared_initial invocation)state->collective_uniform state.
Proof.
 intros input invocation Prepared state Reachable.
 destruct coalesced_prepared_barrier_spine as[operation[following[Spine Fixed]]].
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 eapply initialized_single_barrier_uniform;[exact Barriers|exact Spine|exact Fixed|exact Reachable].
Qed.
Theorem coalesced_prepared_candidate_initial_facts:forall input invocation,
 owned_source_prepare _ _ _ _ after input=Returned invocation->
 collective_positive(prepared_initial invocation) /\collective_valid(prepared_initial invocation).
Proof.
 intros input invocation Prepared.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 split;[eapply initialize_barriers_positive|eapply initialize_barriers_valid];exact Barriers.
Qed.
End Preparation.
