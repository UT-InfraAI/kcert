(** Numerical refinement for the words written by the native blockwise-scaled FP8 tile (#1549, Phase 2B). *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import MmaEnvelope MmaFp8Numerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaFp8Numerics.
From Kcert.Analyses.numerics Require Import Fp8BlockDot.
Open Scope Z_scope.

(** Under the GH200-measured E4M3 wgmma premise, every output cell of the
    native tile is within its checked caller budget of the source cell. *)
Theorem h100_fp8_block_wgmma_candidate_refines : forall native blocks partials budget,
  h100_wgmma_e4m3_numerical_conformance native ->
  fp8_block_cell_budget blocks = Some budget ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_budget_equiv Binary32 budget (fp8_block_source blocks) (fp8_block_native partials blocks).
Proof. exact fp8_block_cell_refines. Qed.

(** Generalized refinement for all 4 FP8 format pairs [(fa, fb) in {E4M3FN, E5M2}^2]. *)
Theorem h100_fp8_block_wgmma_candidate_refines_for : forall fa fb native blocks partials budget,
  fp8_is_fp8b fa = true ->
  fp8_is_fp8b fb = true ->
  fp8_mma_numerical_conformance (fp8_pair_spec fa fb) fp8_mma_k32_parameters (fp8_pair_cap_parameters fa fb) native ->
  fp8_block_cell_budget_for fa fb blocks = Some budget ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_budget_equiv Binary32 budget (fp8_block_source_for fa fb blocks) (fp8_block_native partials blocks).
Proof. exact fp8_block_cell_refines_for. Qed.

Theorem h100_fp8_e5m2_block_wgmma_candidate_refines : forall native blocks partials budget,
  h100_wgmma_e5m2_numerical_conformance native ->
  fp8_block_cell_budget_for Float8E5M2 Float8E5M2 blocks = Some budget ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_budget_equiv Binary32 budget (fp8_block_source_for Float8E5M2 Float8E5M2 blocks) (fp8_block_native partials blocks).
Proof.
  intros native blocks partials budget.
  exact (fp8_block_cell_refines_for Float8E5M2 Float8E5M2 native blocks partials budget eq_refl eq_refl).
Qed.

Theorem h100_fp8_e4m3_e5m2_block_wgmma_candidate_refines : forall native blocks partials budget,
  h100_wgmma_e4m3_e5m2_numerical_conformance native ->
  fp8_block_cell_budget_for Float8E4M3FN Float8E5M2 blocks = Some budget ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_budget_equiv Binary32 budget (fp8_block_source_for Float8E4M3FN Float8E5M2 blocks) (fp8_block_native partials blocks).
Proof.
  intros native blocks partials budget.
  exact (fp8_block_cell_refines_for Float8E4M3FN Float8E5M2 native blocks partials budget eq_refl eq_refl).
Qed.

Theorem h100_fp8_e5m2_e4m3_block_wgmma_candidate_refines : forall native blocks partials budget,
  h100_wgmma_e5m2_e4m3_numerical_conformance native ->
  fp8_block_cell_budget_for Float8E5M2 Float8E4M3FN blocks = Some budget ->
  Forall2 (fun block d => native (fp8_block_input block) d) blocks partials ->
  floating_budget_equiv Binary32 budget (fp8_block_source_for Float8E5M2 Float8E4M3FN blocks) (fp8_block_native partials blocks).
Proof.
  intros native blocks partials budget.
  exact (fp8_block_cell_refines_for Float8E5M2 Float8E4M3FN native blocks partials budget eq_refl eq_refl).
Qed.
