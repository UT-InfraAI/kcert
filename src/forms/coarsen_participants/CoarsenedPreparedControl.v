(** The finite owned coarsening preparation supplies uniform waiting for every
    actual candidate execution. This closes the uniformity field of collective
    admission; local safety, conflicts, and output transport remain separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier StaticAttributions AttributedInvocation
 NormalizedInvocation Invocation LaunchCoverage Progress CollectiveRank.
From Kcert.Analyses Require Import coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseDecode coarsen.CoarsenedPhaseControl collective.SingleBarrierInitialization.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:Z.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before factor.
Let after:=cop_prepared _ _ _ _ _ _ preparation.
Theorem coarsened_prepared_reachable_uniform : forall input invocation,
 owned_source_prepare _ _ _ _ after input=Returned invocation ->
 forall state,reachable_collective(prepared_initial invocation)state ->collective_uniform state.
Proof.
 intros input invocation Initialized state Reach.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Initialized)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)
 as(_ & _ & _ & _ & arguments & participants & Attached & Checked & Bindings & Launch).
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 pose proof(cop_body _ _ _ _ _ _ preparation)as Body.
 fold after in Body;unfold owned_preparation_kernel in Body.
 rewrite Body in Barriers.
 destruct(coarsened_phase_plan_control _ _ _ _ _ _
 (checked_source_phase_plan _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation)))as[Fixed[Prefix Views]].
 eapply initialized_single_barrier_uniform;[exact Barriers|exact Prefix|exact Fixed|exact Reach].
Qed.
End Preparation.
