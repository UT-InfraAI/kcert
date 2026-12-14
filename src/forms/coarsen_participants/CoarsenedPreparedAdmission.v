(** Complete prefix simulation derives local safety and frontier independence.
    Finite phase syntax supplies uniform waiting for the actual initializer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants Interleaving Barrier Trace Progress CollectiveRank
 OperationalConfluence OperationalCommutation OperationalFork AttributedInvocation LaunchCoverage NormalizedInvocation.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseDecode coarsen.CoarsenedCellState coarsen.CoarsenedWholeCells coarsen.CoarsenedGroupedPool coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedInitialCell coarsen.CoarsenedAdvanceSimulation.
From Kcert.Forms.coarsen_participants Require Import CoarsenedFullFrontier.
From Kcert.Analyses Require Import coalesce.CoalescedReachability scheduling.WorkgroupMemoryContext.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation CoarsenedPreparedSimulation.
From Kcert.Forms.coarsen_participants Require Import CoarsenedPreparedControl.
From Kcert.Framework Require Import CoalescedPreparedSimulation.
Import ListNotations.

Theorem owned_prepared_initial_positive_valid:forall target source selector shape
 (preparation:owned_source_preparation target source selector shape)input invocation,
 owned_source_prepare _ _ _ _ preparation input=Returned invocation ->
 collective_positive(prepared_initial invocation) /\collective_valid(prepared_initial invocation).
Proof.
 intros target source selector shape preparation input invocation Prepared.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as[_[_[_[_[arguments[participants[Attached[Checked[Bindings Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 split;[eapply initialize_barriers_positive|eapply initialize_barriers_valid];exact Barriers.
Qed.

Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:Z.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before factor.
Let after:=cop_prepared _ _ _ _ _ _ preparation.
Let bound:=normalized_rewrite_fresh_base(cop_function _ _ _ _ _ _ preparation).
Let phase:=checked_source_phase _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation).
Let limits:=settings_limits(baseline_settings target shape).
Let cfg:=source_contract_memory target.
Let entries:=map fst(decoded_function_parameters(owned_preparation_kernel _ _ _ _ before))++
 map StaticAttributions.attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ before)).

Theorem coarsened_prepared_reachable_local_safety:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->
 forall state,reachable_collective(prepared_initial candidate)state ->collective_local_safety state.
Proof.
 intros input original candidate Old New Certificate state Reach index thread Selected Waiting Live.
 destruct(coarsened_prepared_reachable_simulated _ _ _ _ _ _ preparation _ _ _ Old New Certificate state Reach)
 as[staged[matched[Metadata[Ready[Cells[Memory Domains]]]]]].
 destruct(coalesced_reachable_static _ _ Ready)as[OldStatic OldCaps].
 destruct(coalesced_reachable_static _ _ Reach)as[NewStatic NewCaps].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Old)as[OldSettings OldCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ New)as[NewSettings NewCapabilities].
 assert(Setups:forall position selected,nth_error(collective_threads state)position=Some selected ->
 coarsened_cell_setup bound limits factor shape(launch_participant_context(coarsened_launch factor shape)(Z.of_nat position))phase
 (coarsened_preparation_parents _ _ _ _ _ _ preparation candidate position)
 (coarsened_preparation_roots factor original position)
 (coarsened_preparation_setups factor staged position)).
 { intros position selected Found;apply Metadata.
   rewrite<-(coalesced_pool_order_length _ _(cgp_target_order _ _ _ _ _ Cells));apply nth_error_Some;rewrite Found;discriminate. }
 destruct(coarsened_whole_enabled_advance bound limits cfg factor shape phase entries
 (coarsened_preparation_parents _ _ _ _ _ _ preparation candidate)
 (coarsened_preparation_roots factor original)(coarsened_preparation_setups factor staged)
 (prepared_initial original)Certificate matched state index thread
 (checked_source_phase_plan _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation))Ready
 ltac:(rewrite OldStatic;exact OldSettings)ltac:(rewrite NewStatic;exact NewSettings)
 ltac:(rewrite OldCaps,NewCaps,OldCapabilities,NewCapabilities;reflexivity)Memory Domains Cells Setups Selected Waiting Live)
 as[source_after[target_after[schedule[old_events[new_events[Run[Advance Rest]]]]]]].
 destruct(traced_advance_origin _ _ _ _ Advance)as[actual[next[stored[observation[Found[Step Other]]]]]].
 rewrite Selected in Found;injection Found as <-;eauto.
Qed.

Theorem coarsened_prepared_frontier_independent:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->
 forall state,reachable_collective(prepared_initial candidate)state ->frontier_nonconflicting state.
Proof.
 intros input original candidate Old New Certificate state Reach.
 destruct(coarsened_prepared_reachable_simulated _ _ _ _ _ _ preparation _ _ _ Old New Certificate state Reach)
 as[staged[matched[Metadata[Ready[Cells[Memory Domains]]]]]].
 destruct(coalesced_reachable_static _ _ Ready)as[OldStatic OldCaps].
 destruct(coalesced_reachable_static _ _ Reach)as[NewStatic NewCaps].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ Old)as[OldSettings OldCapabilities].
 destruct(coalesced_prepared_initial_static _ _ _ _ _ _ _ New)as[NewSettings NewCapabilities].
 eapply(coarsened_full_cells_nonconflicting bound limits cfg factor shape phase
 (coarsened_preparation_parents _ _ _ _ _ _ preparation candidate)(coarsened_preparation_setups factor staged)
 (prepared_initial original)Certificate matched state);
 [exact(cop_launch _ _ _ _ _ _ preparation)|exact Ready|rewrite OldStatic;exact OldSettings|rewrite NewStatic;exact NewSettings|
 rewrite OldCaps,NewCaps,OldCapabilities,NewCapabilities;reflexivity|exact Memory|exact Domains| |exact Cells].
 intros index;unfold coarsened_preparation_parents,coarsened_parent_entry,lookup_scalar;rewrite Nat.eqb_refl;reflexivity.
Qed.

Theorem coarsened_prepared_operational_certificate:forall input original candidate,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 operational_source_certificate(prepared_initial original) ->operational_source_certificate(prepared_initial candidate).
Proof.
 intros input original candidate Old New Certificate.
 destruct(owned_prepared_initial_positive_valid _ _ _ _ _ _ _ New)as[Positive Valid].
 refine{|source_positive:=Positive;source_valid:=Valid|}.
 - eapply coarsened_prepared_reachable_local_safety;[exact Old|exact New|exact Certificate].
 - eapply coarsened_prepared_reachable_uniform;exact New.
 - eapply coarsened_prepared_frontier_independent;[exact Old|exact New|exact Certificate].
Qed.
End Preparation.
