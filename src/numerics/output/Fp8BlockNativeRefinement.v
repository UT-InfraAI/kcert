(** Numerical refinement for the words written by the native blockwise-scaled E4M3 tile (#1549). *)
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
