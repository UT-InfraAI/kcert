(** * Phase certificate of a prepared owned invocation from a valid phase plan (#1639 part B, step 3b, stage side).
    Any owned preparation's initial state is valid, positive and barrier-capable ([attributed_invocation_sound],
    [owned_collective_initial_positive]); a valid phase plan for it then gives the certificate
    ([PhaseCertificate.plan_phase_certificate]). StageCore's [producer] is this with the plan agent's
    [Plan.gp_plan] / [gp_plan_valid]. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier CollectiveRank LaunchCoverage PhaseAdmission AttributedInvocation
  NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Analyses.collective Require Import SingleBarrierInitialization.
From Kcert.Analyses.phases Require Import PhasePlan PhaseCertificate.
From Kcert.Framework Require Import OwnedSourcePreparation.

Section Producer.
Variable target:baseline_target.
Variables (candidate:normalized_module) (selector:kernel_selector) (shape:launch_shape).
Variable prepared:owned_source_preparation target candidate selector shape.

Lemma prepared_initial_facts : forall input invocation,
  owned_source_prepare _ _ _ _ prepared input=Returned invocation ->
  collective_valid (prepared_initial invocation) /\
  barrier_capabilities_check (collective_capabilities (prepared_initial invocation))=true /\
  collective_positive (prepared_initial invocation).
Proof.
  intros input invocation Prepared.
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Init]].
  unfold initialize_owned_candidate in Init.
  pose proof (owned_collective_initial_positive _ _ _ _ _ _ _ _ _ Init) as Positive.
  unfold initialize_owned_invocation in Init.
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Init) as [[Valid _] _].
  split;[exact Valid|split;[exact (proj2 (proj2 Valid))|exact Positive]].
Qed.

Definition producer_of_plan input invocation (Prepared:owned_source_prepare _ _ _ _ prepared input=Returned invocation)
  (plan:phase_plan)
  (Valid:phase_plan_valid (collective_settings (prepared_initial invocation)) (collective_threads (prepared_initial invocation))
    (collective_memory (prepared_initial invocation)) plan) : phase_source_certificate (prepared_initial invocation) :=
  plan_phase_certificate (prepared_initial invocation) plan Valid
    (proj1 (proj2 (prepared_initial_facts input invocation Prepared)))
    (proj2 (proj2 (prepared_initial_facts input invocation Prepared)))
    (proj1 (prepared_initial_facts input invocation Prepared)).
End Producer.
