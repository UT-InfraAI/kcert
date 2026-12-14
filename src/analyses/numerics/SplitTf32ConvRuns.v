From Kcert.Analyses.numerics Require Import SplitTf32ConvVirtual.
(** Publication and progress of three-component convolution tiles, at every TF32 m16n8k8 profile the split chains
    accept ([*_at], #577); the A100 theorems are their A100 instances. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction SplitTf32Gemm SplitTf32Conv ConvTilePublication.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput Tf32MmaRuns Tf32MmaChain.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge ConvTilePublication.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import SplitTf32ConvNumerics.
Import ListNotations.
Open Scope nat_scope.

Lemma t3_block_channels : forall g,t3_geometryb g=true -> tg_mblock g=64.
Proof.
  intros g Geometry;unfold t3_geometryb in Geometry;apply Bool.andb_true_iff in Geometry as [Block _].
  apply Nat.eqb_eq;exact Block.
Qed.
Theorem t3_values_exist_at : forall params,sg_profile_admissible params -> forall native s g rows w x,
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  tg_terms s<=sg_kact_limit ->
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  forall tile,exists V,t3_tile_values native s g rows w x tile V.
Proof.
  intros params Admissible native s g rows w x Geometry WV XV WS XS WN XN Limit Conforming Responds tile.
  destruct (tc_finite_choice (fun m n word=>t3_native_chain native s g w x tile m n word)
    (tg_mblock g) (tg_slots g)) as [V Values].
  - intros m n M N;apply (t3_native_output_exists_at params Admissible s g w x tile m n native Geometry WV XV WS XS WN XN);
      try assumption;rewrite (t3_block_channels g Geometry) in M;exact M.
  - exists V;intros m n M N Active Channel Row;apply Values;assumption.
Qed.
Theorem t3_values_exist : forall native s g rows w x,
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  tg_terms s<=sg_kact_limit ->
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  forall tile,exists V,t3_tile_values native s g rows w x tile V.
Proof. exact (t3_values_exist_at _ a100_sg_profile_admissible). Qed.

Theorem t3_finished_run_exists_at : forall params,sg_profile_admissible params -> forall native s g rows grid w x,
  tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  tg_terms s<=sg_kact_limit ->
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists actions final,t3_run native s g rows grid w x actions tg_initial final /\ tg_finished s g rows grid final.
Proof.
  intros params Admissible native s g rows grid w x Shape Geometry Grid Three WV XV WS XS WN XN Limit Conforming Responds.
  eapply cp_finished_run_exists;[exact Shape|exact Geometry|exact Grid| |].
  - exact (t3_values_exist_at params Admissible native s g rows w x Three WV XV WS XS WN XN Limit Conforming Responds).
  - apply cp_initial_inv;assumption.
Qed.
Theorem t3_finished_run_exists : forall native s g rows grid w x,
  tg_shape_validb s=true -> tg_geometry_validb s g=true -> 0<grid ->
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  tg_terms s<=sg_kact_limit ->
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  exists actions final,t3_run native s g rows grid w x actions tg_initial final /\ tg_finished s g rows grid final.
Proof. exact (t3_finished_run_exists_at _ a100_sg_profile_admissible). Qed.
