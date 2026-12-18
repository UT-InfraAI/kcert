(** * Proved Hopper (sm_90a) Compute, Epilogue & Multicast Emission Certificates

    Wraps [Kcert.Emit.HopperWgmmaPassesPrinter] for direct target-checked
    Hopper kernel emission ([hopper_wgmma_emit_config]), exposing three
    tightly-bound proved emission certificate families:
    - [HopperPingPongStMatrixProved]: 3-warpgroup ping-pong [wgmma] +
      [setmaxnreg] (40/232) + [stmatrix.m8n8.x4] + 2D FP16 TMA-store epilogue
      ([hopper_pingpong_stmatrix_emit_proved], backed by
       [PingPongEpilogueExt.pingpong_stmatrix_tma_epilogue_sound]);
    - [HopperFp16WgmmaProved]: Hopper FP16 [wgmma] SS, RS (f32 acc), and
      RS FP16-acc for FlashAttention-3 register handoff
      ([hopper_fp16_wgmma_emit_proved], backed by [WgmmaFp16Theory] for
       [f32]-acc and [WgmmaRsAndFp16AccTheory] for RS / [f16]-acc);
    - [HopperMulticastWgmmaProved]: Hopper 2D [2x2]/[4x2]/[4x4] TMA cluster
      multicast ([hopper_multicast_wgmma_emit_proved], backed by
       [TmaClusterMulticastTheory]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Capabilities Baseline PtxEpochSched PtxMbarPhases PtxEpochBridge PtxStMatrix
  MmaEnvelope WgmmaFp16Numerics WgmmaRsAndFp16Acc PtxClusterDsmem TmaClusterMulticast.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Analyses.staged Require Import PingPongWgmmaKernel PingPongEpilogueExt TmaClusterMulticastTheory.
From Kcert.Analyses.wgmma Require Import WgmmaFp16Theory WgmmaRsAndFp16AccTheory.
From Kcert.Emit Require Import HopperWgmmaPassesPrinter.
Import ListNotations.

Definition hopper_wgmma_emit_config (target : baseline_target) (cfg : hopper_gemm_config)
    : hopper_wgmma_label * option string :=
  hopper_wgmma_print_module_labelled target cfg.

Definition hopper_wgmma_config_tma_descriptors (target : baseline_target) (cfg : hopper_gemm_config)
    : list hopper_tma_descriptor :=
  hopper_wgmma_tma_descriptors target cfg.

Theorem hopper_wgmma_emit_legacy : forall target cfg out,
  hopper_wgmma_emit_config target cfg = (HopperWgmmaLegacy, out) ->
  out = None.
Proof.
  intros target cfg out H.
  exact (hopper_wgmma_print_module_labelled_legacy target cfg out H).
Qed.

Theorem hopper_wgmma_emit_rejects_a100 : forall device cfg,
  hopper_wgmma_emit_config (a100_floating_default_target device) cfg = (HopperWgmmaLegacy, None) /\
  hopper_wgmma_emit_config (a100_default_target device) cfg = (HopperWgmmaLegacy, None).
Proof.
  intros device [v m n k sym].
  destruct v; split; reflexivity.
Qed.

Theorem hopper_pingpong_stmatrix_emit_proved : forall target cfg out,
  hopper_wgmma_emit_config target cfg = (HopperPingPongStMatrixProved, out) ->
  hgc_variant cfg = HopperPingPongStMatrix /\
  exists text, out = Some text /\
  target_capableb capability_wgmma target = true /\
  target_capableb capability_tma_bulk_tensor target = true /\
  target_capableb capability_mbarrier target = true /\
  target_capableb capability_stmatrix target = true /\
  target_capableb capability_fp16_wgmma target = true /\
  (0 < hgc_m cfg)%nat /\ (0 < hgc_n cfg)%nat /\ (0 < hgc_k cfg)%nat /\
  (hgc_m cfg mod 128 = 0)%nat /\ (hgc_n cfg mod 16 = 0)%nat /\ (hgc_k cfg mod 16 = 0)%nat /\
  hopper_wgmma_variant_smem_bytes HopperPingPongStMatrix = 49152%Z /\
  hw_wgmma_desc_hi = 4611686293305360384%Z /\
  (Z.of_nat pp_prod_reg_count * 128 + Z.of_nat pp_cons_reg_count * 256 <= 65536)%Z /\
  bridge_safe (pp_epi_st0 hw_pp_ring_params) (pp_epi_progs hw_pp_ring_params (hw_pp_program (hgc_k cfg / 16)%nat)) /\
  thread_phased (pp_epi_st0 hw_pp_ring_params) (pp_epi_progs hw_pp_ring_params (hw_pp_program (hgc_k cfg / 16)%nat)) /\
  (pp_epi_slot hw_pp_ring_params 0%nat <> pp_epi_slot hw_pp_ring_params 1%nat /\
   forall c s, (c < 2)%nat -> (s < ppr_R hw_pp_ring_params)%nat ->
     ~ In (pp_epi_slot hw_pp_ring_params c) (ppr_stage_slots hw_pp_ring_params s)) /\
  (forall trans row_ptrs l1 r1 h1 l2 r2 h2,
     stmatrix_row_ptrs_valid StMatrixX4 row_ptrs ->
     (l1 < 32)%nat -> (r1 < 4)%nat -> (h1 < 2)%nat ->
     (l2 < 32)%nat -> (r2 < 4)%nat -> (h2 < 2)%nat ->
     (l1, r1, h1) <> (l2, r2, h2) ->
     (Z.abs (stmatrix_write_addr trans row_ptrs l1 r1 h1 -
             stmatrix_write_addr trans row_ptrs l2 r2 h2) >= 2)%Z).
Proof.
  intros target cfg out H.
  destruct (hopper_wgmma_print_module_labelled_pingpong target cfg out H) as [Hv [text [Hout Hem]]].
  split; [exact Hv|]. exists text. split; [exact Hout|].
  destruct (emit_hopper_pingpong_stmatrix_gemm_sound target cfg text Hem) as [_ Hrest].
  exact Hrest.
Qed.

Theorem hopper_fp16_wgmma_emit_proved : forall target cfg out,
  hopper_wgmma_emit_config target cfg = (HopperFp16WgmmaProved, out) ->
  exists text, out = Some text /\
  target_capableb capability_wgmma target = true /\
  target_capableb capability_fp16_wgmma target = true /\
  (0 < hgc_m cfg)%nat /\ (0 < hgc_n cfg)%nat /\ (0 < hgc_k cfg)%nat /\
  (hgc_m cfg mod 64 = 0)%nat /\ (hgc_n cfg mod 16 = 0)%nat /\ (hgc_k cfg mod 16 = 0)%nat /\
  hopper_wgmma_variant_smem_bytes (hgc_variant cfg) = 16384%Z /\
  hw_wgmma_desc_hi = 4611686293305360384%Z /\
  hopper_fp16_variant_soundness (hgc_variant cfg).
Proof.
  intros target cfg out H.
  destruct (hopper_wgmma_print_module_labelled_fp16 target cfg out H) as [text [Hout Hem]].
  exists text. split; [exact Hout|].
  exact (emit_hopper_fp16_wgmma_kernel_sound target cfg text Hem).
Qed.

Theorem hopper_multicast_wgmma_emit_proved : forall target cfg out,
  hopper_wgmma_emit_config target cfg = (HopperMulticastWgmmaProved, out) ->
  exists text, out = Some text /\
  let v := hgc_variant cfg in
  let '(cx, cy, cz) := hopper_wgmma_variant_cluster_dims v in
  let d := mk_cluster_dims cx cy cz in
  target_capableb capability_wgmma target = true /\
  target_capableb capability_tma_bulk_tensor target = true /\
  target_capableb capability_mbarrier target = true /\
  target_capableb capability_clusters target = true /\
  target_capableb capability_fp16_wgmma target = true /\
  (0 < hgc_m cfg)%nat /\ (0 < hgc_n cfg)%nat /\ (0 < hgc_k cfg)%nat /\
  (hgc_k cfg mod 16 = 0)%nat /\ (hgc_n cfg mod (cx * 16) = 0)%nat /\ (hgc_m cfg mod (cy * 64) = 0)%nat /\
  hopper_gemm_config_grid_dims cfg = ((hgc_n cfg / 16)%nat, (hgc_m cfg / 64)%nat, 1%nat) /\
  hopper_wgmma_variant_smem_bytes v = 24576%Z /\
  hw_wgmma_desc_hi = 4611686293305360384%Z /\
  valid_hopper_cluster_dims d /\
  (forall rx ry, (rx < cx)%nat -> (ry < cy)%nat ->
     Z.shiftl (hw_multicast_row_base cx cy) (Z.of_nat (ry * cx)) = tma_row_multicast_mask cx cy ry /\
     Z.shiftl (hw_multicast_col_base cx cy) (Z.of_nat rx) = tma_col_multicast_mask cx cy rx /\
     tma_multicast_mask_validb d (linear_cta_rank d rx ry 0%nat) (tma_row_multicast_mask cx cy ry) = true /\
     tma_multicast_mask_validb d (linear_cta_rank d rx ry 0%nat) (tma_col_multicast_mask cx cy rx) = true /\
     tma_mask_popcount (cx * cy) (tma_row_multicast_mask cx cy ry) = cx /\
     tma_mask_popcount (cx * cy) (tma_col_multicast_mask cx cy rx) = cy) /\
  (forall x' y' y, (y < cy)%nat -> (x' < cx)%nat -> (y' < cy)%nat ->
     tma_rank_in_maskb d (tma_row_multicast_mask cx cy y) (linear_cta_rank d x' y' 0%nat) = true <-> y' = y) /\
  (forall x' y' x, (x < cx)%nat -> (x' < cx)%nat -> (y' < cy)%nat ->
     tma_rank_in_maskb d (tma_col_multicast_mask cx cy x) (linear_cta_rank d x' y' 0%nat) = true <-> x' = x).
Proof.
  intros target cfg out H.
  destruct (hopper_wgmma_print_module_labelled_multicast target cfg out H) as [text [Hout Hem]].
  exists text. split; [exact Hout|].
  exact (emit_hopper_multicast_wgmma_kernel_sound target cfg text Hem).
Qed.
